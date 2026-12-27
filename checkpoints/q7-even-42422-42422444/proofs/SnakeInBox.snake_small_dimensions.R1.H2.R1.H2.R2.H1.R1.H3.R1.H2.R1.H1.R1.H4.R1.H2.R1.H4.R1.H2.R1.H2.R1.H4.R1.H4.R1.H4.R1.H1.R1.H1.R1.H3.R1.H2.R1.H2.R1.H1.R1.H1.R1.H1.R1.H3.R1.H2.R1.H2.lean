import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s42460 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 6494001592850987663380) (lf 90117)) (node (lf 12013887651) (lf 963856089278496796) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 12885491776) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 138001058660388) (lf 15638257893) (lf 15638257893))) (node (node (lf 1400971) (lf 12080021515) (lf 828759099465662500) (lf 1400971)) (node (lf 1044936280432214152) (lf 9150503889449974857772) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 927853687049044106) (lf 17046683720) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 1130511271360757822) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 1026937269984591883) (lf 8781695128555888640080) (lf 5570207763)) (node (lf 1369121227842879504) (lf 9371900851529957670964) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 1026943867457142880) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 828747002958528520) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 774704904928591900) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 9371954895824997842998) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 1130511268005314572) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178821) (lf 7010429357724455305228) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 810733698323546123) (lf 7453367392674450538516) (lf 1138823)) (node (lf 11611185285) (lf 125354795368476) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182403) (lf 9371909865326282195008) (lf 125908377182403) (lf 125908377182403)) (node (lf 630829) (lf 1130507971215212582) (lf 630829) (lf 630829))) (node (node (lf 112711552966797) (lf 1144014370239397942) (lf 8560145025396877279270) (lf 112711552966797)) (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 13691076684) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056381) (lf 1103509465611436106) (lf 2056381) (lf 2056381))) (node (node (lf 3557007381) (lf 1144031961552699403) (lf 3557007381) (lf 3557007381)) (node (lf 3691405347) (lf 125356405981236) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 9372063008604333998182) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 828753600028393480) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 7084369465202851627036) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 981890277923356730) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 134702523645972) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 828747003226963980) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 7231871356900223533078) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 8486313016404165951532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1468220762757857346) (lf 1035933474525855808) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 139654017433774) (lf 1130514568553513002) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1433745) (lf 136348770959418) (lf 7674728336952530599984) (lf 1433745)) (node (lf 103915728511117) (lf 7084369478396991160372) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 139652204838996) (lf 7449731147) (lf 7449731147)) (node (lf 17249067257) (lf 828739306377019400) (lf 17249067257) (lf 17249067257))) (node (node (lf 954862087519248516) (lf 1035953267949748324) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 100062672142390) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354475983060) (lf 1103478674856214536) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162411) (lf 7674638242969750470664) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 7822284264148849655836) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 1144026463994478650) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474425541) (lf 1130496975025029142) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473755) (lf 936849886958714892) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7231862348606289805445) (lf 1116987274916986924) (lf 8560145016600784257046) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 94565114003500) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 117654858416200) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 1130531061630828592) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 123154362794056) (lf 130854232637534) (lf 5435957261)) (node (lf 7449468967) (lf 864790091615698996) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 139652339056726) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326211) (lf 8559955857719852957704) (lf 3326211) (lf 3326211))) (node (node (lf 1543675913) (lf 139647305891946) (lf 1543675913) (lf 1543675913)) (node (lf 101717107957927) (lf 7896125297933001785398) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820175514) (lf 1130534357481406472) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3424567) (lf 882780300064096264) (lf 3424567) (lf 3424567))) (node (node (lf 794641) (lf 7896125283639350624284) (lf 794641) (lf 794641)) (node (lf 106115691421881) (lf 123152416636986) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608643239) (lf 1130500273828397082) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457387) (lf 8559964871516177481748) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 828755799856988180) (lf 155659)) (node (lf 55528894275619) (lf 8412697168098940895260) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235375299) (lf 8412634137495366893632) (lf 15235375299) (lf 15235375299)) (node (lf 7449960523) (lf 1130514568150859812) (lf 7449960523) (lf 7449960523))) (node (node (lf 80999653353768227677749252) (lf 100064886734902) (lf 101166076379172) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8412679180088710447180) (lf 1679437) (lf 1679437)) (node (lf 206716307161192) (lf 1103509464806129726) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 14228217940) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 117659824472116) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 15033253984) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7674539163777948139528) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 810733698726395932) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184565) (lf 1035927976967716918) (lf 136902151184565) (lf 136902151184565)) (node (lf 105784551419033653416149022) (lf 137998105296908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211591) (lf 666609716973174796) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 864776899690758172) (lf 8560199058696801173524) (lf 1204363)) (node (lf 15369281669) (lf 9371981903129110954012) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 119859653066816) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 1103496269055787046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980976582794) (lf 116553870163979) (lf 8560226090190170095654) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 1026915280154820652) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 117661971955796) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007261) (lf 1130531063778312272) (lf 2007261) (lf 2007261))) (node (node (lf 99516339626131) (lf 1035947767908483083) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 1144013269855191092) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1103458883646619656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211553) (lf 747672311242735624) (lf 3211553) (lf 3211553))) (node (node (lf 990895282651873428) (lf 9150404801462079504412) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 105560230330426) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 1130511268542185492) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7674539165976971395084) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 810742494416699403) (lf 7453250300183650320406) (lf 4630683653)) (node (lf 15503581351) (lf 9371756731943835041836) (lf 15503581351) (lf 15503581351)) (node (lf 1468229559387799618) (lf 1116998268758081600) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 974931) (lf 1130531061228175402) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 954868679756480523) (lf 1071961177267748926) (lf 1695883)) (node (lf 846773498580123788) (lf 819754095341912116) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 9371927891819419615318) (lf 14027448523) (lf 14027448523)) (node (lf 17249018049) (lf 5534689829625983565832) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838725143) (lf 1117018059967332363) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424759956) (lf 864791188845625398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833492) (lf 1103486371437723656) (lf 16644833492) (lf 16644833492)) (node (lf 3178801) (lf 882806691161735176) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 8412580074508629049372) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117023) (lf 1144030862041055290) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099005867797004484) (lf 1130507970141470742) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3211615) (lf 8560172032700990390284) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 918833285130780683) (lf 936831192174034966) (lf 1122313)) (node (lf 12416491657) (lf 8412580083304722071596) (lf 12416491657) (lf 12416491657)) (node (lf 58829174300739) (lf 14630469704) (lf 58829174300739) (lf 58829174300739)) (node (lf 1126034062429536434) (lf 134703329247300) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 401425) (lf 954875280248963148) (lf 8560172060188781084734) (lf 401425)) (node (lf 12819243183) (lf 918833285130944564) (lf 12819243183) (lf 12819243183)) (node (lf 114912791199888) (lf 123159932829786) (lf 114912791199888) (lf 114912791199888)) (node (lf 3547567) (lf 6124994647185017716744) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1130488178260787212) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 8560199052099731406856) (lf 3440955) (lf 3440955))) (node (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 125351439925306) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071984270166999206) (lf 1130514567479771162) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309935) (lf 6493947549655459119124) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 882806691967041556) (lf 548883)) (node (lf 10773348927598900822020) (lf 9371927859933582409756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 8412670166292385923136) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801067) (lf 1103509463061299236) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017453136196747268) (lf 954863182198259723) (lf 828759099599880230) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 963864885371519020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018089) (lf 1130517868833275972) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161207443) (lf 981902372551442443) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8412697181293080428596) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 15301689444) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 6493992579054663139336) (lf 3293463) (lf 3293463))) (node (node (lf 1946378261) (lf 8264952078723155656732) (lf 1946378261) (lf 1946378261)) (node (lf 34638576115755) (lf 1116992771199942710) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658223678075989245982) (lf 1130488178797658132) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 6272568601973985820684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 954848888546885643) (lf 8781695095570539806740) (lf 1597587)) (node (lf 125906229436549) (lf 139648446742556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 8486511185782886891584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 1130531060959739942) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 119852807700491) (lf 936849888971980842) (lf 647185)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 123159530176596) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089087) (lf 1103512766159634536) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 14630871130) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 864791188308705334) (lf 1482805) (lf 1482805)) (node (lf 6376054807) (lf 1103464381204840456) (lf 6376054807) (lf 6376054807)) (node (lf 3195173) (lf 828755799051681800) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 954848888547131420) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 112155286896698) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 137998642167828) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 828753600296828940) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 963864887317676076) (lf 855785094336987158) (lf 11074084997)) (node (lf 12416508069) (lf 8412535047308448284716) (lf 12416508069) (lf 12416508069)) (node (lf 7047094345) (lf 9372062987713613070400) (lf 7047094345) (lf 7047094345)) (node (lf 679987) (lf 1130507971886301232) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 12885426187) (lf 1044942878038360132) (lf 1433759)) (node (lf 3288719403) (lf 1008905279020417076) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1026938369899003990) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 6272559592575707807752) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 15436177510) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 1103492968507588616) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 1044936277747367944) (lf 3326257) (lf 3326257))) (node (node (lf 6509813789) (lf 9150449837458353291292) (lf 6509813789) (lf 6509813789)) (node (lf 1144019871287656622) (lf 14362001466) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1099005867796758692) (lf 134700241502230) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440993) (lf 6124994653782087483412) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 963869285364187188) (lf 882806692369694746) (lf 79174032212100)) (node (lf 15637881009) (lf 963864884029227052) (lf 15637881009) (lf 15637881009)) (node (lf 99740291179273090748661770) (lf 1144037459110920264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 134704134553680) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 112159515033676) (lf 8781695118660283990078) (lf 11879456909)) (node (lf 16040452267) (lf 918833287144243252) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 125358956118106) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7010438362724686807048) (lf 3293449) (lf 3293449))) (node (node (lf 50029859659795) (lf 6715389547731715719196) (lf 50029859659795) (lf 50029859659795)) (node (lf 855785096552530086) (lf 8486466144289054965814) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3211583) (lf 8781695088973470040072) (lf 3211583) (lf 3211583))) (node (node (lf 6644097059) (lf 8486457122796149047324) (lf 6644097059) (lf 6644097059)) (node (lf 1153027620231151800) (lf 15435874362) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1130534358689366042) (lf 1908841) (lf 1908841)) (node (lf 3424627) (lf 7453178241490100633620) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 126452897726475) (lf 1044936278552674324) (lf 1138821)) (node (lf 99517413499043) (lf 123155772080156) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115941660810297348) (lf 8412679173491640680512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876621) (lf 1103478676869480486) (lf 876621) (lf 876621))) (node (node (lf 112711552868493) (lf 12214919222) (lf 936849888703545382) (lf 112711552868493)) (node (lf 783720904639398026) (lf 981879283881033772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12248998395249496195084) (lf 1026932872340865100) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2089211) (lf 1130534361507938372) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 1035945568885194763) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8412724202890844700724) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 139653278580836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 738665111987978248) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 98966515908636) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 9372062982216054931510) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305041) (lf 1130494775867523092) (lf 15101305041) (lf 15101305041)) (node (lf 3244363) (lf 8559964867118130970636) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 981870490002604060) (lf 6493992586751244533782) (lf 872488965)) (node (lf 56628540203047) (lf 7527082324569524437036) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839118409) (lf 9371954901322555981888) (lf 5839118409) (lf 5839118409)) (node (lf 140203773452463) (lf 1130500274902138922) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873607178) (lf 1105978) (lf 882806693846089776) (lf 9961593105864873607178)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 5682227753418909384712) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954848892909928580) (lf 15033491552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387137825643986964) (lf 981884780365168694) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 1130493675550572552) (lf 15101255893) (lf 15101255893)) (node (lf 3227943) (lf 765686709752250376) (lf 3227943) (lf 3227943))) (node (node (lf 778271) (lf 10469457948) (lf 778271) (lf 778271)) (node (lf 69823216705583) (lf 981896874993221690) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 1130488178931875862) (lf 7047258149) (lf 7047258149)) (node (lf 3490135) (lf 828759097855049740) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 11543830572) (lf 1044936278686892054) (lf 13221601413)) (node (lf 11879637129) (lf 864785690750566444) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 14227767368) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007251) (lf 1103496269726875696) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1144019867797536832) (lf 114361558089808) (lf 1187857)) (node (lf 3154468903) (lf 8043645206227906461748) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 126458199326806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 7231790284410349322248) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 1106026) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 134699301978120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 855758702299824136) (lf 3506485) (lf 3506485))) (node (node (lf 532509) (lf 1008892084880998428) (lf 532509) (lf 532509)) (node (lf 1144019320927797406) (lf 1035947767908483130) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047274535) (lf 1130534358420930582) (lf 7047274535) (lf 7047274535)) (node (lf 3457383) (lf 7010438369321756573716) (lf 3457383) (lf 3457383)))) (node (node (node (lf 352267) (lf 981883684142137396) (lf 8560172040397571784730) (lf 352267)) (node (lf 1044936280432230564) (lf 8265060173910305767468) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 120410416455883) (lf 15435874376) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 134705745166440) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1117004867103031372) (lf 1044942872669569092) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 8486457135990288580660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 14630600794) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 675614717204676616) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 8486484158687564480566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832738461) (lf 1130500272888872972) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 6124985642184786214924) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 9371900838335818137628) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 17046683706) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1130496975964553252) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 6272631656766815633428) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 828753600833699860) (lf 155653)) (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 1116998268757803072) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 1130507971080994852) (lf 16712016103) (lf 16712016103))) (node (node (lf 1663115) (lf 1116991671687872523) (lf 8560081973902582349860) (lf 1663115)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 8412670172889455689804) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798647) (lf 1130514569895690302) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 116555346771979) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 8043744285419708792884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 125359358771296) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7010456377123196321800) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 94568469331996) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 1026920777712959542) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 1130514566540247052) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195205) (lf 7231790286609372577804) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 810733704162213916) (lf 7674728321559367811092) (lf 1204359)) (node (lf 15369347237) (lf 9371972895929856196636) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 8265123235300205346880) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 105557411708939) (lf 8781505954281794551846) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1117004865827848268) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105589) (lf 1130534361910591562) (lf 2105589) (lf 2105589))) (node (node (lf 5704491029) (lf 1144031962425442390) (lf 5704491029) (lf 5704491029)) (node (lf 3959840803) (lf 9371972909123995729972) (lf 3959840803) (lf 3959840803)) (node (lf 14832804037) (lf 16643981418) (lf 14832804037) (lf 14832804037)) (node (lf 3490077) (lf 7231871349203642138632) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 7822239228152575868956) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1008911876090232890) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 138001058529300) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 7010456379322219577356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 1116978477548142603) (lf 7674593214670058078230) (lf 2483134469)) (node (lf 12282290339) (lf 810742498040643628) (lf 12282290339) (lf 12282290339)) (node (lf 1468229558850879554) (lf 126456722931776) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 1144045712428351662) (lf 1130517867088445482) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695889) (lf 139647305891898) (lf 8781695110963702595632) (lf 1695889)) (node (lf 103915460010125) (lf 7822239241346715402292) (lf 103915460010125) (lf 103915460010125)) (node (lf 778319) (lf 8412697199984778100822) (lf 778319) (lf 778319)) (node (lf 17249067233) (lf 7231754255613330292744) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 12214288438) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034138836) (lf 1130500272620437512) (lf 15034138836) (lf 15034138836)) (node (lf 3195179) (lf 792708307516522504) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 7896071240443822080028) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 981901273039798330) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474425509) (lf 1130500273559961622) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490139) (lf 1044936278015803404) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 864790093830291508) (lf 7674728322658879438870) (lf 1122439)) (node (lf 12416589989) (lf 11543199788) (lf 12416589989) (lf 12416589989)) (node (lf 50033081294923) (lf 14362001480) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 1130534360165761072) (lf 1859795) (lf 1859795))) (node (node (lf 139273) (lf 125353386082376) (lf 1071984267011932264) (lf 139273)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 8412724223781565628506) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 8781316786604770230280) (lf 3350935) (lf 3350935))) (node (node (lf 188425) (lf 16644104312) (lf 188425) (lf 188425)) (node (lf 101717107957911) (lf 8043699250522946633782) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 8560172030501967134728) (lf 3522871) (lf 3522871))) (node (node (lf 794689) (lf 8412634117704157593628) (lf 794689) (lf 794689)) (node (lf 106115691421873) (lf 15033172026) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 138001058578458) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162479) (lf 6051225691885624573972) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 828759098391920660) (lf 286731)) (node (lf 55528894341157) (lf 8486484144393913319452) (lf 55528894341157) (lf 55528894341157)) (node (lf 1017928978064244931) (lf 112163071557696) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7449960491) (lf 1103496268921569316) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000833945388945089052676) (lf 864791188308672523) (lf 8560145024297365651492) (lf 81000833945388945089052676)) (node (lf 32438747488291) (lf 8043744281021662281772) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921925) (lf 117661435084876) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161192) (lf 1130531062570352702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 1117009263874179083) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 9150548929844295155764) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 693629115714191368) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 7084360458003596869660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622837) (lf 126456051843126) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186910) (lf 1103509461450686476) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3227975) (lf 8559955859918876213260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 85770967253020) (lf 936830092662407188) (lf 1335435)) (node (lf 99517413499013) (lf 10469851164) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 9150566950839874437184) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324271) (lf 1130517866820010022) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046286980775231620) (lf 117653516009483) (lf 8781695105466144456742) (lf 7527046286980775231620)) (node (lf 3020251173) (lf 125355869110316) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989769924) (lf 8265123246295321624660) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007229) (lf 1130534362313244752) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 1035947770391609434) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (node (lf 3244321) (lf 8560036922513145774088) (lf 3244321) (lf 3244321))) (node (node (lf 990895282651873420) (lf 9371765730346996776988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 12885426234) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130514567077117972) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 8559982881516640485388) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 918828891312324652) (lf 828759098526138390) (lf 4630814725)) (node (lf 15503646887) (lf 819749694074175532) (lf 15503646887) (lf 15503646887)) (node (lf 5436416069) (lf 1144019866924957760) (lf 5436416069) (lf 5436416069)) (node (lf 974899) (lf 1130534359763107882) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 963875882702389312) (lf 909834889216999492) (lf 1302663)) (node (lf 846771849111306380) (lf 100067638165556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040730831) (lf 1008923971389489238) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 5682263782215928414216) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 1117018061242564708) (lf 5838921751) (lf 5838921751)) (node (lf 9002839869819446395028) (lf 7822284278442500816950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 909828288926007304) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 8486367050803601473564) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 981902372551442490) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099005867797004452) (lf 1130511268676403222) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277151) (lf 8781695091172493295628) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899020805) (lf 918833289358835764) (lf 8560226081394077073430) (lf 4899020805)) (node (lf 15637880997) (lf 864785693569187884) (lf 15637880997) (lf 15637880997)) (node (lf 58829979639883) (lf 1144034160575987784) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 138001864130628) (lf 2040053) (lf 2040053))) (node (node (lf 663569) (lf 963882476215304203) (lf 936853182406590526) (lf 663569)) (node (lf 16040468655) (lf 12080185396) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 9371954915616207143002) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 6272568599774962565128) (lf 3383707) (lf 3383707))) (node (node (lf 32437539397651) (lf 17046683659) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841255) (lf 116560447045686) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 1103472078054785036) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 936823495592640520) (lf 3473723) (lf 3473723))) (node (node (lf 2617548835) (lf 8043735265026314502172) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 15301640250) (lf 141300197695665) (lf 141300197695665)) (node (lf 127558852821158) (lf 1130517866014703642) (lf 127558852821158) (lf 127558852821158)) (node (lf 3482023) (lf 828747003763834900) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 909828289731313684) (lf 548899)) (node (lf 11611185315) (lf 8412724189696705167388) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 116561118134336) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1130531060825522212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 963870385144250422) (lf 855785095410728998) (lf 95117487743109)) (node (lf 90068884532267570048622602) (lf 117659287601196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5167996941) (lf 1008918473831350348) (lf 5167996941) (lf 5167996941)) (node (lf 17249018041) (lf 134703328510020) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 1008923970718318603) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 981883681927544884) (lf 12953460881) (lf 12953460881)) (node (lf 46734814781461) (lf 1117018059967381604) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326231) (lf 828752500516749320) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 8412526031313100505116) (lf 1946378253) (lf 1946378253)) (node (lf 34638576050203) (lf 1144014369366818870) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 6493929530858903093260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 963856091224653852) (lf 7010456384819777716246) (lf 1597603)) (node (lf 8412526040113556504708) (lf 9372062967922403770396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 1008911876761583680) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503584176538449985582) (lf 1103512761730449446) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385055) (lf 119856096297018) (lf 1044936280029069354) (lf 385055)) (node (lf 103915728511147) (lf 11543593004) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 8486529211176512684116) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 1130534363923857512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136348821) (lf 1117012563684425818) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 100060390441014) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 1130485978969063432) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227941) (lf 7010528434717234380808) (lf 3227941) (lf 3227941))) (node (node (lf 253979) (lf 981870486714007580) (lf 253979) (lf 253979)) (node (lf 69823350956091) (lf 119852807815226) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 1103509461987557396) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 828755799320117260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 963864884028997643) (lf 882806692101259286) (lf 13221568645)) (node (lf 11208532105) (lf 819749697295401004) (lf 11208532105) (lf 11208532105)) (node (lf 5436416009) (lf 963882476215304264) (lf 5436416009) (lf 5436416009)) (node (lf 1666396739890462770) (lf 1103489672657010736) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695903) (lf 12886040640) (lf 1071964475802632260) (lf 1695903)) (node (lf 3288719399) (lf 12080070708) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 125358687682646) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 6493920521460625080328) (lf 3195139) (lf 3195139))) (node (node (lf 118209782210711) (lf 1117019160754192486) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 8412580088802280210486) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130514566271811592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 1071957875511640072) (lf 3375413) (lf 3375413))) (node (node (lf 532511) (lf 9371810766343270563868) (lf 532511) (lf 532511)) (node (lf 1144019871287656606) (lf 1144031961552699450) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892455) (lf 137998776385558) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 6272568606372032331796) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 963869282075574283) (lf 936849887898239002) (lf 1138699)) (node (lf 15637815433) (lf 11543314476) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385855918090) (lf 1035953265466703944) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 138002669437008) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 13691314252) (lf 8560199085085080240196) (lf 14026940557)) (node (lf 12819226791) (lf 112162266251316) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 9371972930014716657754) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7231799291609604079624) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 855785096552530070) (lf 117659958689846) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101304989) (lf 1103475376589717516) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 954848890023739420) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151792) (lf 1144040757645852730) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 66527500755045) (lf 1103473179177041956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506547) (lf 7674539170375017906196) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 1105931) (lf 1071957876316946452) (lf 1204357)) (node (lf 125905692565667) (lf 9371954881531346681884) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943859833552900) (lf 8486466149786613104704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876589) (lf 1130500274633703462) (lf 876589) (lf 876589))) (node (node (lf 95118293049477) (lf 12214255627) (lf 101166210596902) (lf 95118293049477)) (node (lf 95669055742090) (lf 119858310889516) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082885) (lf 125358016593996) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056411) (lf 1103496271471706186) (lf 2056411) (lf 2056411))) (node (node (lf 3556941843) (lf 14362402902) (lf 3556941843) (lf 3556941843)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 15435907174) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244315) (lf 8560027915313891016712) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 9150395794262824747036) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 105557948629050) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821457) (lf 1130496974890811412) (lf 17248821457) (lf 17248821457)) (node (lf 3260747) (lf 6051225687487578062860) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 828752501456273430) (lf 1409359877)) (node (lf 1324087980348203042) (lf 7822230229749414133804) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6912860233) (lf 1026926275271098432) (lf 6912860233) (lf 6912860233)) (node (lf 139654017630414) (lf 138001058709546) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1187979) (lf 475147) (lf 936849889374634032) (lf 1187979)) (node (lf 103915460059277) (lf 139649520484396) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 126458065109076) (lf 7449747535) (lf 7449747535)) (node (lf 140754603163886) (lf 6051162634893771505672) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 954862087519248530) (lf 15033171979) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 169328347742228) (lf 1008906378532044854) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711868629) (lf 1103473177297993736) (lf 16711868629) (lf 16711868629)) (node (lf 3260711) (lf 8560054936911655288840) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1116978477548388380) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 1008918473160097850) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1103472078725873686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 8560081960708442816524) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 1071957876451164182) (lf 11074183301)) (node (lf 15637815463) (lf 94562832302124) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 1144030862041055304) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007219) (lf 1130517867491098672) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 112159246352456) (lf 1044949475108126800) (lf 1140957193)) (node (lf 4228243499) (lf 8265006135112823734324) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 9371981935014948159574) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3285391) (lf 7453151213295266594824) (lf 3285391) (lf 3285391))) (node (node (lf 963870386419851398) (lf 1138794) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437512780695877238806) (lf 9150449851752004452406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 137997836861448) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 8560145008904202862600) (lf 3522869) (lf 3522869))) (node (node (lf 794653) (lf 85769021095964) (lf 794653) (lf 794653)) (node (lf 1581121) (lf 119853881704506) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1130493676758532122) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 7231799298206673846292) (lf 3228009) (lf 3228009)))) (node (node (node (lf 614411) (lf 1026919677798285323) (lf 828753601907441700) (lf 614411)) (node (lf 1044931881714614408) (lf 8412634126500250615852) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 120410282221763) (lf 868424) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 138004280049768) (lf 8523800679) (lf 8523800679))) (node (node (lf 936845489248239752) (lf 963886874261880843) (lf 8781695121958818873412) (lf 936845489248239752)) (node (lf 1450033) (lf 954862084163272756) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1144034160576118874) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 8559964864919107715080) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 8264916049926136627228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288719541) (lf 119858981978166) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 134702523580428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 8265105201110486532124) (lf 11476983971) (lf 11476983971)) (node (lf 565315) (lf 1144050653250650170) (lf 565315) (lf 565315)) (node (lf 1621353597059760200) (lf 1103478676735262756) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408249) (lf 6493992585651732906004) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 7674593213570546450452) (lf 286725)) (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 1144019866924679232) (lf 15235326147) (lf 15235326147)) (node (lf 16712016101) (lf 1103489671851704356) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 1144013269854748683) (lf 882806693040783396) (lf 1155085)) (node (lf 25841543503907) (lf 8412670155297269645356) (lf 25841543503907) (lf 25841543503907)) (node (lf 981896882577490058) (lf 116561923440716) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986667575) (lf 1130517868430622782) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 14228185172) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430800) (lf 8265105214304626065460) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 7231817306008113594376) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 9150359765465805717532) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711622839) (lf 125356540198966) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 1103496267310956556) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342661) (lf 7453151215494289850380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 85765799510027) (lf 8560172037099036901396) (lf 1335431)) (node (lf 12148056197) (lf 1035913683316555804) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 8412697187890150195264) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324327) (lf 1130511269750145062) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7526974222789667537028) (lf 105562444922938) (lf 7674728331454972461094) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 136353133035596) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105565) (lf 138002668699728) (lf 2105565) (lf 2105565))) (node (node (lf 5704687637) (lf 1008926169741606923) (lf 5704687637) (lf 5704687637)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 17046683754) (lf 14832803989) (lf 14832803989)) (node (lf 3522845) (lf 7453232278088559411208) (lf 3522845) (lf 3522845))) (node (node (lf 846763051944411276) (lf 8412535038512355262492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 1026926274868150330) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 1130507970007253012) (lf 7181492323) (lf 7181492323)) (node (lf 3211601) (lf 7231817308207136849932) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 6494019608349008805910) (lf 4630618117)) (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387750466) (lf 9371981922920320254016) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 1144045712428351662) (lf 138000118562858) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302667) (lf 105562176553024) (lf 882809992917844030) (lf 1302667)) (node (lf 846773498580123812) (lf 7896026217641687826484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 909391) (lf 981902373625217110) (lf 909391) (lf 909391)) (node (lf 17249067201) (lf 630578720930889736) (lf 17249067201) (lf 17249067201))) (node (node (lf 3691175955) (lf 15301640203) (lf 3691175955) (lf 3691175955)) (node (lf 101716973625493) (lf 1116992771199549494) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644751572) (lf 134702523547656) (lf 16644751572) (lf 16644751572)) (node (lf 3244331) (lf 8560081958509419560968) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 8043645193033766928412) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 116555346772026) (lf 140200686117047) (lf 140200686117047)) (node (lf 125909316706469) (lf 134702523662358) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 1071957875780075532) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 98965106786356) (lf 882787996645490710) (lf 1237127)) (node (lf 11879620745) (lf 1144008871808286764) (lf 11879620745) (lf 11879620745)) (node (lf 50032947060803) (lf 1144031961552699464) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 134702926594110) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1105992) (lf 7674728344649111994430) (lf 3288473609)) (node (lf 11879702699) (lf 9150449850652492824628) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751244) (lf 8486511200076538052698) (lf 123159329751244) (lf 123159329751244)) (node (lf 3449251) (lf 5682272789415183171592) (lf 3449251) (lf 3449251))) (node (node (lf 172041) (lf 16643981323) (lf 172041) (lf 172041)) (node (lf 105015777091751) (lf 8412634131997808754742) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020317460381850) (lf 1130484879725854732) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3359035) (lf 7674755336560062316552) (lf 3359035) (lf 3359035))) (node (node (lf 6510092305) (lf 918820093004709916) (lf 6510092305) (lf 6510092305)) (node (lf 106115691389105) (lf 1144037459110920250) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 1130507970409906202) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244399) (lf 6125012668180596998164) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 7674638249566820237332) (lf 548875)) (node (lf 55528894275589) (lf 119857237147676) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 7181459499) (lf 1130517866685792292) (lf 7181459499) (lf 7181459499))) (node (node (lf 81000834017446539126980612) (lf 864791193341919286) (lf 7674728330355460833316) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 8265105209906579554348) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 119860458373196) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 1130534361105285182) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 1144030862041055243) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 9371909858729212428340) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 139653010145376) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 8559982879317617229832) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 810733699665920028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711688377) (lf 9371981917422762115126) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260743) (lf 8781316788803793485836) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 918820090991050763) (lf 8560226080294565445652) (lf 1597579)) (node (lf 125906229502117) (lf 1116978477548781596) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 9371927879724791709760) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291535) (lf 137999850127398) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 139275) (lf 117657073008698) (lf 828759099868315690) (lf 139275)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769868) (lf 119860995244116) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 138004279394398) (lf 1810621) (lf 1810621))) (node (node (lf 117110136283283) (lf 119853881704459) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (node (lf 6376054867) (lf 1103463281693196296) (lf 6376054867) (lf 6376054867)) (node (lf 3277089) (lf 8781397851398063046664) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 864776894657544220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 1116998268757737530) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369789603) (lf 1130517865612050452) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 828752500785184780) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 954857688062918700) (lf 7231916392896497319958) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 7084369473998944649260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 136352327729216) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 134702523875376) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 105560230330379) (lf 936856486981271620) (lf 1433735)) (node (lf 846773498580074636) (lf 9371765743541136310324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 123159664394326) (lf 16040714443) (lf 16040714443)) (node (lf 1157564758855778496) (lf 6051198663690790535176) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10256777044239291965458) (lf 126453166194790) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9002857884217955877012) (lf 7896071254737473241142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905947) (lf 1103489669972656136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 936849886690279432) (lf 3244337) (lf 3244337))) (node (node (lf 104464276209814) (lf 864776897476165660) (lf 104464276209814) (lf 104464276209814)) (node (lf 140200551833759) (lf 1008923970718318650) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003056068993060733092) (lf 1130514567211335702) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3318163) (lf 5682272796012252938260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989885118226436) (lf 954862086109429812) (lf 1044917583902130198) (lf 1188989885118226436)) (node (lf 15637717129) (lf 105564659515436) (lf 15637717129) (lf 15637717129)) (node (lf 58829979607107) (lf 15033172040) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 134703731900490) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 981896874993221643) (lf 8560226103384309628990) (lf 5436219409)) (node (lf 11745452199) (lf 1144013269854912564) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751184) (lf 8486529214475047567450) (lf 123159329751184) (lf 123159329751184)) (node (lf 3178761) (lf 6493929528659879837704) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 17046790270) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015642841239) (lf 9371900852629469298742) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 1130493675819008012) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 8560226073697495678984) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 8265096193911231774748) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118384) (lf 1144039658134208570) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130857454854310) (lf 137999044821018) (lf 130857454854310) (lf 130857454854310)) (node (lf 3359091) (lf 7010456383720266088468) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506559) (lf 936849887495585812) (lf 9518817198302440800260)) (node (lf 12148056227) (lf 8486511165991677591580) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355938164155175485482) (lf 1130534359360454692) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293082253) (lf 981884783653765174) (lf 882806693175001126) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 9371909854331165917228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016057) (lf 138001863393348) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161240211) (lf 1026938371845161046) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 119858847760436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681647172) (lf 1144039658134257764) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 7231862342004387381256) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338129) (lf 1130493676355878932) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 828744804203675660) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 963856087935844363) (lf 7231817313704694988822) (lf 7158066364012550996100)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 123158187999296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538181550126) (lf 1130534359494672422) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 123154631229498) (lf 1071957877793341482) (lf 647199)) (node (lf 97318390292621) (lf 1116987273641803820) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1026937270387376212) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 5460866824533992112136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136283269) (lf 1144034161180262490) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856932) (lf 954863182198292534) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 1130488177992351752) (lf 14430134423) (lf 14430134423)) (node (lf 3162407) (lf 7231889363602151653384) (lf 3162407) (lf 3162407))) (node (node (lf 253975) (lf 1008892084880883740) (lf 253975) (lf 253975)) (node (lf 69823350956087) (lf 589882) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1130531059751780372) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7453250294686092181516) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 1026915282100977708) (lf 936849887629803542) (lf 10000375941)) (node (lf 15637733541) (lf 100067101294636) (lf 15637733541) (lf 15637733541)) (node (lf 7047028745) (lf 13690830920) (lf 7047028745) (lf 7047028745)) (node (lf 2056437) (lf 1130511270421233712) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 936859785516154954) (lf 1695919)) (node (lf 4228259887) (lf 1144013269854797876) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 9371972927815693402198) (lf 53331750395977) (lf 53331750395977)) (node (lf 3219847) (lf 828743704423596040) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 1144040758250029158) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 8486367065097252634678) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275482) (lf 1103496267042521096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 7231979435594699227144) (lf 3391797) (lf 3391797))) (node (node (lf 794655) (lf 963856087936204828) (lf 794655) (lf 794655)) (node (lf 1144019871287591070) (lf 1008926169741606970) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7449944167) (lf 1103509462121775126) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 963869285632622644) (lf 1044936278955327514) (lf 106507)) (node (lf 15637880969) (lf 1116987273641525292) (lf 15637880969) (lf 15637880969)) (node (lf 99740291233317385788735498) (lf 15301640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 16443179102) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 13691347020) (lf 936856480941473860) (lf 11879456905)) (node (lf 16040452263) (lf 8043735278220454035508) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 126458467762266) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 7453160220494521352200) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 7822194192156302082076) (lf 50031738707987) (lf 50031738707987)) (node (lf 828762948696850582) (lf 9371909859828724056118) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832804045) (lf 1130496974353940492) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231119024) (lf 868410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273498697) (lf 1130494776941264932) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539315) (lf 693635712783958036) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 774704900767711243) (lf 7674701299961603538964) (lf 1335429)) (node (lf 125906229436579) (lf 8486529180390187106332) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 963875880487796800) (lf 117111747289283) (lf 117111747289283)) (node (lf 827469) (lf 134702523793446) (lf 827469) (lf 827469))) (node (node (lf 112710479093893) (lf 12214951990) (lf 1044936279760633894) (lf 112710479093893)) (node (lf 94569476931722) (lf 9150566939844758159404) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301387) (lf 9371972922318135263308) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105595) (lf 1130517869235929162) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 14362001419) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 9371954894725486215220) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 136354877866086) (lf 14295916741) (lf 14295916741)) (node (lf 3277083) (lf 6272640657369000624136) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186389) (lf 9371756723147742019612) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414162721943142426) (lf 954868679756480570) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589652176) (lf 1103478675661520916) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293515) (lf 6125012663782550487052) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 7674584207470803320854) (lf 2483101701)) (node (lf 1324114368627269666) (lf 8043591158634331406380) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6912925769) (lf 125357211287616) (lf 6912925769) (lf 6912925769)) (node (lf 139654017630382) (lf 1130507971483648042) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1187975) (lf 1138746) (lf 1071957878195994672) (lf 1187975)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 647243) (lf 14227947604) (lf 647243) (lf 647243)) (node (lf 1153061709118554302) (lf 6272523563778688778248) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 954862087049461892) (lf 15033524320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 1026920777309962294) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950551) (lf 1130494775062216712) (lf 16711950551) (lf 16711950551)) (node (lf 3309863) (lf 828759097586614280) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 1144000075715264540) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 112157300195386) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 882806691430170636) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 7231979443291280621590) (lf 13221666949)) (node (lf 12416508041) (lf 981879282807029804) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 981902372551442504) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056419) (lf 138000521216048) (lf 2056419) (lf 2056419))) (node (node (lf 139277) (lf 117656804573256) (lf 1071971072872398928) (lf 139277)) (node (lf 7449468971) (lf 8412580087702768582708) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 14362165334) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293443) (lf 7674512142180183867400) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 136347495776267) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503480342) (lf 12214403126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020867820241098) (lf 1103509461182251016) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3359031) (lf 7453367386077380771848) (lf 3359031) (lf 3359031))) (node (node (lf 6510092317) (lf 10469572636) (lf 6510092317) (lf 6510092317)) (node (lf 4362592305) (lf 14630469690) (lf 4362592305) (lf 4362592305)) (node (lf 108203214782563847118798886) (lf 1130494776270176282) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309929) (lf 7674521155976508391444) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1155211) (lf 98965375500340) (lf 828755800930730020) (lf 1155211)) (node (lf 1044936279761125512) (lf 918828889097732140) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410416439491) (lf 136347495776328) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800663) (lf 138004682702958) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 981901273039798283) (lf 8560226109981379395658) (lf 1204243)) (node (lf 11215908654132681342992) (lf 116560312827956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430150867) (lf 136354072559706) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 8781325793804024987656) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 9371927874227233570870) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701915) (lf 138001058463756) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 8412679153700431380508) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 981890277923422272) (lf 5033730115) (lf 5033730115)) (node (lf 13282196222757368004680) (lf 1130500274499485732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424633) (lf 828752501322055700) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 6494019607249497178132) (lf 548869)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8265060184905422045248) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 1130511269615927332) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 1144013270727770164) (lf 936849888569327652) (lf 42334217805837)) (node (lf 32438747504683) (lf 954857686116761644) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 8043744298613848326220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 138001460740158) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 14227767307) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 8412679166894570913844) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 9371981940512506298464) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 7453178234893030866952) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 6715425576528734748700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 9371972910223507357750) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418639) (lf 1130517865075179532) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162439) (lf 7674512144379207122956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 85771235573788) (lf 7674755343157132083220) (lf 1597575)) (node (lf 15369412773) (lf 126454307012636) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 981890278997311552) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833839) (lf 1130514568285077542) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046280383705464964) (lf 4832313355) (lf 8560172046994641551398) (lf 7527046280383705464964)) (node (lf 3288703019) (lf 8486529189186280128556) (lf 3288703019) (lf 3288703019)) (node (lf 114912724033677) (lf 139651667968076) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105533) (lf 1103509466014089296) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 1026940568519524363) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 12080463924) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 139654620758136) (lf 14295802005) (lf 14295802005)) (node (lf 3178785) (lf 7674593206973476683784) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 1035933474257109050) (lf 12685058221) (lf 12685058221)) (node (lf 7181459523) (lf 1103489670777962516) (lf 7181459523) (lf 7181459523)) (node (lf 3244369) (lf 7453178237092054122508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 1144000076588236828) (lf 828755799991205910) (lf 2483200005)) (node (lf 12282355879) (lf 9150395803058917769260) (lf 12282355879) (lf 12282355879)) (node (lf 1468229559387799624) (lf 12885770304) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 974947) (lf 1103509463463952426) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 105562444988480) (lf 936853188446388286) (lf 1433739)) (node (lf 792728653582860428) (lf 8264961099116549947444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 119861129461846) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 8559919828922833928200) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691241495) (lf 15301959780) (lf 3691241495) (lf 3691241495)) (node (lf 9002857885867424759972) (lf 1144014369366425654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644833494) (lf 138001058430984) (lf 16644833494) (lf 16644833494)) (node (lf 3309867) (lf 855785093397463048) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 8265006121918684200988) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117039) (lf 14227767354) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108474179749) (lf 138001058545686) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162463) (lf 8560145011103226118156) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1368199) (lf 98960878764043) (lf 8560172038198548529174) (lf 1368199)) (node (lf 15637815461) (lf 7896071249239915102252) (lf 15637815461) (lf 15637815461)) (node (lf 58829979623499) (lf 1008926169741606984) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 138001461477438) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1138760) (lf 882809986878046270) (lf 5435957257)) (node (lf 11879702695) (lf 9371810779537410097204) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1008926170412744794) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3514795) (lf 6051207670890045292552) (lf 3514795) (lf 3514795))) (node (node (lf 153933104447496) (lf 16644137080) (lf 153933104447496) (lf 153933104447496)) (node (lf 105015777091735) (lf 918834386655871030) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 1130485979237498892) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 909801897828368392) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207314882576) (lf 112160655638556) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 141300197744817) (lf 1035953265466703930) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857454854370) (lf 1130511268944838682) (lf 130857454854370) (lf 130857454854370)) (node (lf 3285391) (lf 6272586620770541846548) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 855785094202769428) (lf 286739)) (node (lf 10773348923200854310916) (lf 9150566931048665137180) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181262891) (lf 137999715909668) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136398098442) (lf 100064618414134) (lf 828755801064947750) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 8412679162496524402732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996997) (lf 9371927886321861476428) (lf 5167996997) (lf 5167996997)) (node (lf 25233924200) (lf 1103496271069052996) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013723795) (lf 981902375571374166) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 8043744303020015894674) (lf 126459138850916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277079) (lf 6272631650169745866760) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 8043591149838238384156) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 12214681654) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658228184424395685918) (lf 1130485979774369812) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293511) (lf 6051207673089068548108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1044916484390502420) (lf 1335443)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 8412724209487914467392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291503) (lf 1103509463195516966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253969) (lf 119855827861562) (lf 8560081977201117233194) (lf 253969)) (node (lf 3288703013) (lf 1035922479409578028) (lf 3288703013) (lf 3288703013)) (node (lf 990904631520952460) (lf 8412724220483030745172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058959936684220) (lf 138004682096734) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 99516339626117) (lf 119856096428122) (lf 99516339626117) (lf 99516339626117)) (node (lf 819754100241744018) (lf 9372062981116543303732) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7986733143) (lf 1130484879457419272) (lf 7986733143) (lf 7986733143)) (node (lf 3178789) (lf 6494019600652427411464) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651824268) (lf 918820090991296540) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 1144019866924613690) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 134700107284500) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 8560027917512914272268) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 954857684640038923) (lf 7674638250666331865110) (lf 10000343173)) (node (lf 11879637157) (lf 7527091331768779194412) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 139650862661696) (lf 4899512329) (lf 4899512329)) (node (lf 811059) (lf 138001058758704) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 12886007872) (lf 107764488323140) (lf 1695879)) (node (lf 1433647) (lf 864790088797077556) (lf 1433647) (lf 1433647)) (node (lf 130855844045002) (lf 8486529212276024311894) (lf 130855844045002) (lf 130855844045002)) (node (lf 3162371) (lf 6124985639985762959368) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 15435874315) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 8043645207327418089526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 101164197330952) (lf 3309873) (lf 3309873))) (node (node (lf 253981) (lf 105563585773596) (lf 253981) (lf 253981)) (node (lf 864796144030826654) (lf 1026938369496236090) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099004218327990436) (lf 1130517865746268182) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342687) (lf 6051207677487115059220) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9731907717) (lf 954862082686615563) (lf 828753601236353050) (lf 9731907717)) (node (lf 12416589961) (lf 9371810775139363586092) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 1117015860944044104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 138002266783818) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 1026932874287022156) (lf 1044939574134685758) (lf 9731940489)) (node (lf 12819226795) (lf 8412634130898297126964) (lf 12819226795) (lf 12819226795)) (node (lf 123159329734800) (lf 1026940568922259546) (lf 123159329734800) (lf 123159329734800)) (node (lf 3227913) (lf 828744803935240200) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 6641602571436743295004) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 8043744286519220420662) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1103473177566429196) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 1044909887320735752) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 126450951569466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857387704486) (lf 1130531060154433562) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391859) (lf 7231817312605183361044) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 101165002637332) (lf 1106053)) (node (lf 15369281699) (lf 1008892085552283676) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 9371900858127027437632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876645) (lf 1130496976098770982) (lf 876645) (lf 876645))) (node (node (lf 112710479126669) (lf 1008906378532012043) (lf 909828290939273254) (lf 112710479126669)) (node (lf 96218878664867) (lf 8412697176895033917484) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436448781) (lf 8486529206778466173004) (lf 5436448781) (lf 5436448781)) (node (lf 1153058410180968632) (lf 1103509465208782916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7748434236364146507923) (lf 1026938372113596502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9371927873127721943092) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 136354743648356) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162395) (lf 7674584199774221926408) (lf 3162395) (lf 3162395))) (node (node (lf 1946329101) (lf 810733701947621404) (lf 1946329101) (lf 1946329101)) (node (lf 1414164371814629418) (lf 139650191573046) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818512) (lf 1103473178103300116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195211) (lf 7231799293808627335180) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 981870486713761803) (lf 6272631657866327261206) (lf 1089541)) (node (lf 56628540137507) (lf 810742495758942252) (lf 56628540137507) (lf 56628540137507)) (node (lf 5839069251) (lf 9150593972437638709312) (lf 5839069251) (lf 5839069251)) (node (lf 140203773452495) (lf 1103478677137915946) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 9329000506) (lf 8781695107665167712298) (lf 647215)) (node (lf 103915460059301) (lf 1144008871808679980) (lf 103915460059301) (lf 103915460059301)) (node (lf 663631) (lf 125358553464916) (lf 663631) (lf 663631)) (node (lf 1720444884563640382) (lf 5534653800828964536328) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 810733704834072708) (lf 1144034161448697946) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 169328347856916) (lf 963870381587251254) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430126230) (lf 1103472077786349576) (lf 14430126230) (lf 14430126230)) (node (lf 3211559) (lf 7453250292487068925960) (lf 3211559) (lf 3211559))) (node (node (lf 516127) (lf 1026906483658801180) (lf 516127) (lf 516127)) (node (lf 69823216705591) (lf 139646433034298) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806309) (lf 1130534358286712852) (lf 6778806309) (lf 6778806309)) (node (lf 3424599) (lf 8560054939110678544396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 94567328989228) (lf 101165136855062) (lf 11074117765)) (node (lf 12416589991) (lf 9371765739143089799212) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874309) (lf 1117004865827602504) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007267) (lf 1130514568956166192) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 1144019866924613643) (lf 1044946176573243466) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 7822284277342989189172) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 1035945569153761366) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 7010429355525432049672) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 1144040757645852683) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512784544503578662) (lf 864791191127326774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 1130517864806744072) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 7674701293364533772296) (lf 3424565) (lf 3424565))) (node (node (lf 237585) (lf 981870486714122268) (lf 237585) (lf 237585)) (node (lf 9371810785588483047582) (lf 1026940568519524410) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029942616103) (lf 1130531059885998102) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 828744804740546580) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 981883680853491723) (lf 855768597904474138) (lf 221195)) (node (lf 828759099600830600) (lf 7822338316140471222316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 1117018059967332424) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147479) (lf 16845832286) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 1117004865827602443) (lf 8560226106682844512324) (lf 14026940553)) (node (lf 16040583343) (lf 8412670159695316156468) (lf 16040583343) (lf 16040583343)) (node (lf 5704933443) (lf 9371981937213971415130) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 7674521149379438624776) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 7895981168451274506268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855785096552431766) (lf 8265123229802647207990) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832803997) (lf 1103478675124649996) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 6051198665889813790732) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 1153027620096901296) (lf 139646433312826) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755017) (lf 1103475378200330276) (lf 66527500755017) (lf 66527500755017)) (node (lf 3252619) (lf 8559982885914686996500) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 810733703893778460) (lf 8560145015501272629268) (lf 1597573)) (node (lf 12148121765) (lf 1026906484061798428) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 827437) (lf 138001058676774) (lf 827437) (lf 827437))) (node (node (lf 112711552835717) (lf 1116992772475125814) (lf 1071957877524906022) (lf 112711552835717)) (node (lf 95668988559498) (lf 9371927868729675431980) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 126457528238156) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056413) (lf 138002266046538) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122323) (lf 14362435670) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 1026919678201331764) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 139653412798566) (lf 14295916693) (lf 14295916693)) (node (lf 3293467) (lf 6494001586253917896712) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186381) (lf 819740897981153308) (lf 103914386186381) (lf 103914386186381)) (node (lf 11584834533905444192282) (lf 963875879145439290) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859683) (lf 1130500273425743892) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 6272586616372495335436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 828753600967917590) (lf 4630585349)) (node (lf 1324114369164197927) (lf 8412526040109193527340) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6912925763) (lf 9371972915721065496640) (lf 6912925763) (lf 6912925763)) (node (lf 131407076245678) (lf 1130511270018580522) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 136347495383051) (lf 8560145030894435418160) (lf 1302673)) (node (lf 97318390243469) (lf 819754092120686644) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1144030862041235540) (lf 6375989323) (lf 6375989323)) (node (lf 140754603163838) (lf 6493884492663606050824) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 7822230220957683957892) (lf 1117015860944044043) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996995733) (lf 1035927976698921014) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950549) (lf 1130496974085505032) (lf 16711950549) (lf 16711950549)) (node (lf 3326247) (lf 7231916385199915925512) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 864776895194464284) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 13690830906) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134550210374361710628) (lf 1130494776001740822) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440987) (lf 909828289194442764) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 855766398881218582) (lf 13221798021)) (node (lf 15637880999) (lf 1026915279751823404) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077006856) (lf 1008923970718318664) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2056403) (lf 1103509463866605616) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 119852807815179) (lf 127555697705054) (lf 3288473613)) (node (lf 4228243495) (lf 8486367063997741006900) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 136353804124246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 666607517949919240) (lf 3318163) (lf 3318163))) (node (node (lf 188437) (lf 136348770959466) (lf 188437) (lf 188437)) (node (lf 105015777091763) (lf 1144014369366540342) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241050) (lf 1130531058946473992) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3408183) (lf 7674728314962298044424) (lf 3408183) (lf 3408183))) (node (node (lf 532497) (lf 1116978477548503068) (lf 532497) (lf 532497)) (node (lf 175926223028272) (lf 1144034160575987770) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 1130496975293464602) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391851) (lf 675621314274443284) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1269899) (lf 12080701492) (lf 8560054952304818077732) (lf 1269899)) (node (lf 1044936280432230536) (lf 112161729380396) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8043708269824413548682) (lf 16643981384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 1103489673596534846) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1026937272333533268) (lf 1044949469739335760) (lf 1812111379)) (node (lf 1369129474381430828) (lf 9150539922645040398388) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698586323) (lf 139652607492186) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 6272586614173472079880) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 8486276978811053899804) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 123157516910646) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 1130507969470382092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 8486466129995403804700) (lf 15235080355) (lf 15235080355)) (node (lf 614467) (lf 1008911876090298432) (lf 614467) (lf 614467)) (node (lf 136904835916005) (lf 134702523777060) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p42460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c7578dd91d46040c2a78178a3cb0f4c8e891e38d420b24166808105de477a8f0c2cd23bf07d414f51db8912128c24f8e991d560fec22591d71d5d47664038786a3af12dc0df80b90e021c1436886d90f461e2c26c857b0881470638c91bf90121c0a8ddc1790e321b5455ec70301710f4e1e98e7c8f371c743f3879a953f475c3844a9d8d362a5603f8188951b46fc0c9807d1b191c3e1ec82e907ed1726330806500ce0dd48dd43d387a6018c0668a8c87a71a641e98e6307ca0f441b38dd904de17221e9ca911c960f4c1518e150e1e09a4546cd61152a072c5464a958d320f641b38a8d82c63762545c1c9234d1c3e1e98a911c9603441748e63054638543878a4904d23582524c16502c636dc6ec8711820a0552387ca911c960f4c1748e63054638541b38dd904d217260b18d608b471c3c3f3873a87a71a642d185c914920f441e986990d36168c54f85c914920f5417983d1239a2a447258661075e37641ba8711070a19f454e86b7222244322e4c69b0cbe072c75785c91bb129261ed8a911c961a6c2d18a5d15320a348e6807923b2476a2e4c5370a622a2a2d1d1c10d320f441e98a911c962a3454a869907aa0bcc1e88ab714ca47342e48aab0cc237641ba8711070a0df427c8abd149219dc886831b0b461fe440787ec952b1a6432f81cb1d5e2a546ec51c19522392c54691c123a30f9473e51c187b62a44725869914ca2adc14691cd00f247028e7c6a10d3a0f648d5c38107ed2a5629b853115292a4604091ce951b3abc03c91d107b62a440328a8d239a1a6426191ab07b20d441b78e3503de0b6411d87390db21c1405c80d901ba03ac6c68eab00fa471c06b8df10992153c75151c3809a01c28d5c4c30d36031c06a82cf05d2471c7318df1238a153c8e180df23563a8a8eec49f090547468e88a90a357120c755849f1b192a465488eae8e231c4407e81032355476e34c83d9070239f28ecc2e92383470473147118d320f441ea8351059e0bcc0a68e350e2207bc8ebc23b23ab1b7c39e4a918b061724555865f0a6e185c5484a8d8d421a7c34e869b0cbe02fc06280d3039607247578df10b0615f42a791bf1d46120c29b8977151a06ac24f859c8fbf202c3ef51d38e7a02e436f8708a3a31a641e983d0a38f1a6c8e351cf85de0a6a8e6c1b10d3606cc0da8df11bb2472e03f91c6a39302cc8d9c1ef047546b61e98dd88b931a648d683d1237246ec2e480c701a20b3c17482ef1cc6392c03c91b31d5e1a6c0e181bf1bb237c48e3c10d031946ce1ed8eaf098647140728d61236601c28e2c2fd01721d244038700a38703b417e87490da21c0425b80b8a38303a417e87490da21c0405c86db89863aba2e4d1ad23721a641e886a10d3a1a6c32e865507b2031406981b10396072414d8eaf1bb237c472581030db63a8c24384010b92173c135897984ce0fda36dcdf1237e130c03b86a10d3e1a6c2a78a9914ba0a344bc8179035606a438c871d00aa029c36a86db09121c0c3cd846f01720ff40758e99094e3aaa8dfc18f0322064c6db8d8d237b015405151bb8d32032c06683d8a3731a648dbc0bf236303041ec51ada35a1a7432a8605070a1a5a8d6d1ad23622ae28dac3f707a946ce32e865500a2014c2e751b1875e17c488a8699157546be8888688a35b2ae45398eb30bee2ac432e824b0bd146ae8d38df0a353089c8a751a78d36469603f818ca22b19cc88a51a386ca39f21e9c3671cf90f461e980d107a145ee34c82f70c8a1d8e06983d48dd31ba43b141ffa2f61d920fec1fd03fe19a28d0c5170dcf1ec434686e71005467e375917ea33b19cc8cb86eb8dd620328cdc097096146663d8831b0dce1d6419b51978ce61ae28b8d1710ec946563fd919390161d528c8c7fb0d194636338918c8dcb1ff4372877b07bd1bae37587f90d19463e2798516a31b0c941a4518b82320cda8c4c651066d461e339868ca30b07e401a51838dd61dda8c0c7af0a2d45fe33f86b88ebb203c3ae517d901a45ee4078752a2f30c6419b517782960d623f8c7f10ca545d639087af8ffe1eba35ec6990d791c563738714a2e71eac3ddc80f0f7545c640787f8a2df1b943b08358a2db15cc0d547b5901e1ed28b5d1670cd145a639087578ffe1d5a8b3c02f006216ca8b2c20305e20a628b1c685029614ca8b0c3a50d5d457e17682988fa315d421184aa89df165c3fe87ff0fa1139627280c309dd457633685c8a2b71b0434b51598cfe0ed41ab515789e614528aac01b006210b28a9c2ef053145461a08109026d453e338838707420d1a8a6c105026d452e18091498e6a201c3a451478d321b148a2c3a30d5d450e3c691418fce1c3a89fc0c9019e00d20fcc1f703f219a289ec6950a9144ee085850ea27315c4256513780c601c23e3c8070f8d44d60828138a26715c425851318d322fda897c8070f4544b61758642a257354c2a78d5aa25319c411385d0a24b020c2009124a24f018c07b8070a24b126c264847ea24708c410e8034a243197c32c911f8af20eac357511d8af21aba88dc2f105351f5e40587d6a233197c32c91178ae21aba2d1c5a30ca5445634591138d6e44463fc910f901e2032886c6770d19442e33c868ca21314042818034a20f441c30d8227164d441e11182271489441618f83b1072d440e0fd82ed0499154e2bd84f90aa5) (q (ReplayFast.packedGroup 6 0x48a422580c1244a38fa923c0390dbe01b411e86ed00261b443c38442a3bb13248ee52458f221b8e05c86e30e151b7e39a873d0da21b7c376878f2401490e524923d0cba17bc0e591ff07a602b416b8e171a7e1314072923b248603548ee8e4107fe110c3c3878f0da21b7c376873d00da001411e5243839647fc6ef91fb0d320f641a8823f1c8a1ce40df92418db248fe38280b8a47b01f40e5869905de0a6c1ec82b906ce09da91dd1f905ae1a6c8fd8ddf1a7e131467a8bf102e648e605c87010e0a1b4436c86ed0f164806900806ca46f1fdc3c5523585de38ea914c1cb23fe1a641ea83d907b60d4418287490da21c0439a80b9047e48a2919c73d0f9a1e3a918cd1b17e20a24180521b9a362fc405c8289243548a60b98ddca39f07a414f51c783de08f2056d1cf238e03640568065238648a28eec07d0d364772056d1c7015a48a60718d42815b29241e991cf015a48c47278e1b1c7207bc26282e10d42197413a82690bd2398416285d7047a1ce436c87e5156218c490cc28917e102b66e191c701b202b48e783d3098a292470d82e101a2034c0e48e5d1bc2040c07580e31cb6350c917921904d239842eb9228a45f1a8434e86990cc20dd4915c3f707a148a6026807d0d4237f40f5823d0e6e1cf436a86df0da61e3c914803307f20a7c00a82c50096029c2538e54a4531a6c2438e57243f0ffc2988448a38f473c03e83d3098a292470d82e1238e03440d881cb0392378403b80b90e0a1b6439c8e4f243239842eb823d03d207bc14f8e38a38f473c03e8a491c360f4c91792311c72487c8e3922aa43f07bc170922923fe378426282e10e721b64382921f017148c603e869905de0a6c15c83d507b20a7c1c0801d004a47940388276a45f01dc03c8de11c72469c177922d805e0a7a915c4c505c21a6405c87050db21ce4911835107b2393c1778e3903de08f42eb8e61243309d490c5223847646cc0f48e3905de0a7a8e3c07d238d473e1e984c51492386c17091e31af22a4403a8e39244e48ac91191cf0171471e0d981b51bc2471c6e1522b83de0b8438286d90e7248a62ed823ca44f03746bc522580a601c2911c0750362037405c52218c260ffc2a78474a39f473c8ff8de1243f06fc72e51ff80fe471a8e7cdc303863972524c69905e629240d891cf07a946e634c8ab1243e2aca524c3d3237229248ff521f8c4a2aea8ffd1ff1c9e0b7403c8d7d054a037c73b84c7243b02e490dc7010da21d2418051ff85e61a641b2825d07a20f641ed81cb098a48648ff8d6702c634aa90ccd43242f058c6e151ff80f20a9406f91fea37329248f18a9105e60f4c34c8e3b06ca46e41ec521581fa040c5458ddea427184c737521181120bf4907c6f70e9720243a552078106132406b51b5968629541448b8e949329241288a49236a072c12992071b8d48363fb870ca4171c34904c7f70e09481e0b18d46a36b0bcc350869d0d3246d23a7c6df0e9d48169018ded038636e2901c1bb037e374a900c007088547fe16b91c4a3fb184c6e651fb80ee01e46ef51f981da03946ab4a4985e61a8434e869914920f541ec836507ed29260e58a491b7a058c700825d1a7146ee03e818f0322028c02a8d949493072c5248dc302c6350c12e8e4e94930f4c179807d23ea29248dc81b100ce197415191bb06ca093412f85e6a37703a48dd51f38a6205328ddc2dd00f246ec3a486d10e0239dc26380b8a3770b7418051b9839206c471c8ddf1c8a0b5c03b84c701d202e438086d10e9238ec16b869906ca2a661e883db06091c763f3871c949300bc5458033003a1a84179807d23ea0b141e9869d0d361a6412183d123720f641ed80a301a606c40e5818f090e0fdc12e8a492376370c6de8db91b9a374c15186130a9e2a628ddd1bb0c262acc309869b23e60a8c6ed8e0f23ef153c67c51f382c6350a524ca491b814796350869d0d3202fc8da4e079c0e113c69c51bb85ba01e472b8e091d3e0a8c07484c72389292671c8ddf1c8a390407482d700ee040c263854f23750f4e35083d323ca01f452491cd05e647cc16291f583f60a7a8f9d1cd1cfa47c634c83e523a30d941e851cda39a47428f6c35107b647aa8a4d14905f9474671a91ed1cc647c41e991e5056a392c16c80790d323abc26180b90e0a1b6439c91b306a247428f8c3d323da398c34c80e31ac247bc0e591f123a347441e851f18cc209bc1ba51ef85d21a6418683d4a3db292470a8e3503d6479403e83d305421a8417d82c505de0a7c0178a8b1be201dc36d91ad81d2468e16986990172471438283db0db20f4439c8351047529268f283d305421a6415c82bf1c96398c03c82d1149206c475784c301d202e438286d90e72468c71a91c5235746cc1ed835107a1468e52481b123ca0f4c15c8e4b00f20afc73182d11d5e130c07480b90e021b443a482a105fa1a641ed91a307a1292652491ed1ac129268d580cd1492058c8d651ed84d239f28f5c2fd229208ea8f4c8070e6946ae8f283d3057e1a8434e869907b246ac1ea51e5a3ca03148f451e587a6478c35091e5059647a40e58dd902c647aa8f4c3d323c60ba434c91e8a3d709946b051e9a3a20f528f3c8090e3147966c683d323c603748e682e900ea0a8434d869905620a7c70a802f0066010c5458df10326022437a86d10e2e47941ea80d30396) (ReplayFast.packedGroup 6 0x176c077804d1a1e029c2dd84a31c7d46ae041869b0d320bbc14f8033090e034c54cc3d507020f62368c1eb05ae0bfc54c823d0e6a1b443a480e90601381e8d58dcc95330a841518a911c811b6613a874107a602b416b8a490cba17bc36c8e091a72335c26285db153238342298c78953334e434d91dd224a35b470392468db30f4c05682a70e821b6454c91ab82c6354a54cc3d3015a0a9c3a086d90bb602b466b81eb149219742f783d305ae2a6411e4cd781ca037c8fc91dd1a552a6639a86d10e92058c1e980ad05ae0c0491882a1152234fa36cc2d70d3637346de8d3303d6039426285db047a1b7c229844f1b9e44946e546d5949202b4153874115321b64330869907a20dd41e9865d0bde335c36a91aa99af292432e83d30bde176c68d46d987a61a6491a86d91c82389c04082ef05360a7c1ea82a103d206c40e480e923591b6634c83d106a20f4c16b865d0bde335c1778e17098a176c11f87390db21f943184cd78d36020c34c865f07aa034c243853700660a7c66b8e16a46b1a6c34c8dcd1b82020c177829f07aa00cc069848695331d041538a490d361a6454c92351b9a37040419272a46b2a643a082a7015a29241e9869b0d32197491e80830bde48d470b927385de0a7c019922f090e0e04937c0d307b148d6330927306ea48d493752738d36020c16b838124de0354177848700620fe426285db01d206d45458b89029611243c591fb248149be34d80830d32197c1ec80d3090e14dc019829f19af39142ed853119ad48f67208e2701020bbc14d829f054200bc0f48a8b01d206d48d6cde900ee13148d14a9994920a9c9178079054e02b452483d30cba1b542f491ab24e606d40748a98a35738c42ea8d1a8dab0a9c52486d524d236fa36ac0ad01d209ac03c82a707a60b5c36a82a31b7a06d454cc4c515311d0605680e907a646b493a923d098201ec05681b515311b560f7869905221d043a186d10daa1d2439b91ab05f92a6616b869901721c0438286d10db21d2439c8a992365470e8ca868aa35b49d4937923d07a6130403d80ad05ae46b454891c3036a02e438286d90e72058c69f827504d239246fc85d703d608f28e1ca9101b2039406f8d3f1aea018c8e151ada4ea49bc1e984c100f602b416b86a1054246b416282691a7e03940da921ca35b478c03e82a124ea48f41e984c100f602b4177829f03d206d48d65275a4de48f41e984c100f60a9c0568a4924ea370404082ef05360a7c150802f03d22a2c0748db90366468a93ac07b05ae184c0f7927304ea09ac6998dbd01ca0a8c14887430e960c02939c65d0bd2375c2eb8d1aa4df2924153922ea4cb0a8c6b6523d9492387c1e98a49015a0a9c91e8e171b7e130403d82d701d206d490e82a31bea09a4932526984ea49960b18d3ca47b36fc260807b05ae0204177829b053e0a840178a8b1bba06ec912c0e924390a9e524923d054d0bfe2ed8e26854f48940e591ff07a602b416b8a4923f6499415391f724d2389c262926d05fe1894937527190121bda937c69b0d3233fc5fc828902e6487217fca49015a49b41e985d505fe38c2936c0ed01be49ae71591dd1ae10bfe1e98a490d36131405682d724d60c043a486d105fe33e2935c2a31bea09ac70f5269a44a176c1e9526786a246ca153c1cb23fe489452483d3054e47de2ed8ddc854f0f4c932861314920a9c716869b23ed0bfe380874105220a4c0f681731bea02e413680e51a790a9e1e99265039647fc8fd80ad054e07bc30982d70d320a443a087430da21b543a4873723660d441e883db05fd499691283d31492498e2ed8e1695330d4454c526181e6497e02b80a2a497492c927523d81020bbc14d923d23c6019492ec04d00e1496e03c81ef238e49661488737245320243a15209a4121ce2912c0ad244a0a9c9145243a432346a914d243244a01e4524865d0bde072c8ff83d3015a0b5c9148ddd03de471c39a87370da21b543a487430522184c6f491dd1bd603b49185229a44a49649218079149219742f783d3015a496c92e925f00fa072c8ff82d70d361a649268d1b19ea2fc468f80952496028431491f909060354914525f80f21a6c74e84c51c4e03b40f791a319ea05cc5f8525ba44a490c524865d0bde072c8ff83d3015a0b5c07991dd24ba4934925925aa4bb184c68d525b9c4e354c8e380e522954966524865d0bde46e41e95243a44a292432e85ef039647fc1e980ad05ae478c262924300f235c46b491c701d2495e0d991d2a4870a948dc5225949219742f781cb23fe0f4c05682d70d36489491e8e171a7e131407292431aea00e49238453089e390c71f91251c8235d46ef91fb0d421a7c34d81ab032649545128467141549560d981930172022c929c701100e1bd2921d253244a292491e8d3f00fa490c229844f1c8638fc07984a700b2029a929d225149248f469f81cb23fe1a8434f91e3058a088c03e924300ae114c2278e431c7e03cc2538435014a149c0d4523d81020bbc14d923d23c54896032922501020bbc14d829f23c60074038c0ef00e14896524865d0bde072c8ff8ddf244a03dc925924ca4a3037c1568300a49f01f402680a2a49b1a6c67a8bf102de289a925c06500e24926350869f009a013c0d6522587a613140e591ff23f6292432e85ef00ca02b416b869b1c8603b467a8bf118f2))) (q (ReplayFast.packedGroup 6 0xde47018e8b252e460c2dc8b82a3072fd417d831f23060e6294bd295188d460e1ef8765a3061d9294ac30d15654a4e8ff8bf50cc21a641b99293061a2adc94a8a52a52719841b98bf50d324a4c5ab8c4b252b0edc73352938cc20dcc5fa86991cce0ecc1d88b92a51f0ed45a0528d849e0dc2056c0ad17e94a2e8ca8334a5031acc6f64b29852a1d143fb87391593471c3bbc5d30c750c8e0e58374815b198434c8b290eca203c3a9832324fe1ddc56491ff18920dd412580ad0c7a0a9a056c6550cba093c12d85cb015a49a41058d1095931ddc6f149618cfa15fc35c4777864649fc1508a911532493c0e48db912c2377a191cac906462ca43b2880f0eee4a04728928b04c6380c1ef9294a5170c8c733528195920c8c6f282a1072238f45948765101e1d4c151928124d30c6c19a4ac9864649a456452859cce094412b8e0305463942934c35118920a841c88e3d1cce49a41518e5104de4a146a552899d061304746439180fe0e42934ce6700fe0a84701826904c6352c72892691afe0a9471e81f5053949a68ff8dc9250646d60b08da498931a6493f8b9183920f62564c35106460a8434c8de5152249fc1ec8ddf039636e46f18961a5161e760b18d3486474a3c1914391853a0a6c01780d1234d0c8e1c883af16521d9440787f90ea60a8435086610d3a0c8c4b083b315921e7403f91ff06e62d5c1f7830b053638ea3cec2a11bbe1e740408ae092c30e441d782a10d32258494691ff1bbe1e74570c1e905392b2632a865d0d322b241c0838506fa312c6248ae10ce61a2c19a85f1040e172c9494ac98caa197434c8b9316ae49a41c683351722081c10586730d162e0c2f885ca86470e441d7866106462b22594c66125120ebc1c8839d06460c7c564c31b0f3a47fc94683b315922ca4128926906f22d5a594d1ff0d42198434e837307e22d5a564c661165249a48a7837315912ca635086550cc22b845ab837d068d1e76150869b0d32377c040829d0536007401981f503f6030406a82cf05ca0bc42438ddb1bba37846f88de9055a08ec03d84c11ad21cf405387cd09121c243ce847107fa379c2538deb01da02e41dd8d2487230a1c1c88b29236a0ecc94b8de3251609441318d351bba378407291b30e6a4a66403874906094a5e6ed82a31bc2378c94ac6550cba09c42e5929316ae2e0c1059268a5270e041be8ae1041630ea594c391075e1a8434c869d076e0ec46258b291bc6345613183f296531954330865d0d32376c8a782a3165237841058d150b9609c46f1439187224a3e1db91b58d3234921c8d1ff07220ebc330928d07664a3c10391b504a20de45ab9269071a2e4419a8673252146d68ff82a10cc246d2947d1ff0542198494791b586e646d2947c661251e0df48a78b56a51f47fc94686a10caa197434e928f15922d5c1c68b910ce64a4c1058b830b9609c41f95293866a4a463ad877f100a1a32947c6550cc219741bc838104be172c30f8c3aa51b1954330865d0d322e4c1b9837904a2097c2e5861f1a294a261cc839b063e0c6c940d281251202b469a8de3251709bc1348de10546376a944cde51a9647fc6e492891afe4a0c0af8da4a5130aa41528e0304ca3942940d281250f3794942d1ff02c637228ffc1c723fd4a0e03f869b020e066c0c552818d3249fc056928107aa072c0b18db8a503378c934c381070e2b22056d27f0d32072493480ad07a949fe17b927d85d20a9a056d2430d42195433080ad07ca0d2459340ad83921a8434e80ad05ee2a641fb5269839247fc330869905f60a9c17b8a9907b249a41ba5279863e0edc1cc526d8d3248ae17b921b89961902406c80f101a465a8fccddf0c2637a28bdd12b1a6902c690d82fb0d421a6434e922b1522486c8bd82fb054e0bdc2e486610d320d441ba81cb07aa0f6c8ff91fb24ea49b406c80b101be03b493c927b0192133426591f91c56361c6f58ea51d3a46cc02680a707fe153c39e84890f9a1e74237527b8d32190293ccd751c8601f493bc4cb01ad49d616882d31c2d49b68ff82fd0e9a1fdc39c91fb0d3249b411f92738ba618f2936c6991bba190425991c5037e38b28bdc2fb054e1a8434e83f722f549a6125863ca42b391490a91f3838647ca932c3ff002945ee34c83d1049645ea927c69903960d9c1ec524781de493a921c107151546f605f80c5237936466c88d65032235a26c8c197032636426cacd9502be36f290dd21b247b0bdc34c8a99246b034c3204a998d322a62905c0650396482a917c6990c79486e17d82a6a4170d9c0aa51b9863648d28d5c291017246fc3a146ef8dde49946ba51a381020bbc14d829f054207a48d14e138bb608fa703c0b91bf348248d947418fee1ce2377c2ad054a37e236ac7f70ddd1b4605c920b02990a9e52483d30cba02b415387410da2389c6df926d0bde48bc8d58e1700f2131416b81b524d238c42ea921a8da30a9c524922f0daa1d0415383d3015a292432e86d104d609a42f48e0704d2081c16b869b0d320ebc66b85db1c2646e410f8d1f129e33d45f88b250c52487418d8173246b0cd4918c1ff073146b640787649c27176c8d592431a7e1b660b18dc08da31d040568a4907a61a8432e86d90bd21b447048e132356175c1628df9248646e2368c65d0caa172c13d86a10da246ac162808323720a8c1568d751c92) (q (ReplayFast.packedGroup 6 0x1dc97384c325a637049718dd905c2176c8e980e501b64b3c6e151d3a3a608f2969c16301a6034434c92d302c636fc16c8dd309864b9c1de8db900ee06c49758dcd0a9e184c07180b90e0620243a1879708e70a443108472a5d70ef46dc80770362034c062869b090e0fe420085db1b96113c22192e98f161fdc38288a2a5cf034406281e903de0a7c6e05297a52e02e2972c0d10c814a6617080e501724a6438052e381a6034493d47ef90161fbc32946fd81121bf439e52d58d361a6496a83b1076a2f7a5a7c69b0d322d3c61683b717412ade06880c503d207bc55b52df80724b7a970c5d30c894b7e0c98088a5bb392c1588e14a5b7191473152d98a9e38b296bc69f0d3a197c03c807500f635d472091dd0a6214dc2ce8e430b2a244a968c2db05a23942900c2e31c95228e07180b891170f7418243bd82c6222c0b480ad039247fc0d88dbf1b92374c95780e30986370403c82db01721c0438288070fee1bb43c583bd06a248046e6861311463762900c0d301a2032c062869b090e00cc1fc8401049a372c2e98dd7889e110a1ded1ff1ba6130c0e48dc9111636fc9578dc105b6038c0d8807901721c1c3f387730e0a1fdc3c58701100e1bb44518dd90d660ef41ee8dc704ae370a451c0d301a21a6432288a30ba6375c22a9200a4b3165426f48a381a6034434c85e30c89222e0e491ff0362034445181631b92374c07182df0986222c96880b90e0a1fdc39c80d1018a46cc11d91cf1b81222e8ff81c902c6372416f80e31146198411a837902d202b4350869d07e6370c1ee888b24b14826904823ea5ab1a6c34c8b7d07662ce294bc7070fce1dca451c16302d202b40e491ff0d421a6434e8dc901c60b7c94b83f3259a0f7492c88a3076e235a92cd1ff039237241ee8dd3098606c40688699238a0a841c88dc1051249645d75297a3fe374c26181c91b920b7c0718169015a06c406980d1018a1a6c34c92d101721c0440386f5252e359c01c81651b1e041c0c5818f0116022424482a109060e446e68dc10c264b4e3208dd8a52f47fc9419296a5a301e403a8dc1259f4adc6b352cd9ca20d4c6e152cb8d320ba45c851bf802a02e48df86d28e8f1f343a352c983960dc2963cdfd1c72477e04091dea58b0d9c66552c1a58237c2158c1f505614b0e06a84eca5830e4c72552bf890e395a95ec2e51c2d4aee082920aa5731dd43c852b780fa0ad414d52b585d61902929d253017147061c980b9238205da897c0b909be44bc38052b380fe03f40c552b19c720e4c72851d18d324742957c08113e50ac604082b105394ab632e85eaa5570e4c14752a989f215ec2aa52a78d320724952c2e907a94a8e03c828ea54307241bc529fa34e041c0d7529d87660f7a3b3c80b0ecd4a6e8d3810723fe058c94bc1651b1d4a3e3d492818eea1bfa92fc7470dfb1f3437e4afb80fa03c415f925e8dc71b8c3d449f383f60bb414f499793e62bec091899693e7048409289f28dbb1f3436e5259a3fe1a640698641247b374c3598dd8a3eb006c02681af031546863f38706a26313d48d04ccb8d320f941e84c4b8ce61a2a3dec80b0f791ff63ff87fc97531c2405c48cd9bca47fc6e44815a3fe378a3d6c7b90faa20523cec80b0f5916e60af833683130c6c19b40ad8d3602b42dc923d252e23348ff879d1ca2372407481b5031203440698e87175238f414f91f50066388424382d31d0601ec25f921c97531a645d486411d192ea62639130831347fc3ce8dc9036a394494b86a10d3e1a6c0c68189005e00c408381af189638f45d48ccb1d1a44c425984c12307121c741513185a201e49124ccb9b921a7c34e865f24f6132c7428e870b3a14dc2ca853119952ea67288e3d05a24a5c34d869901aa121c7418ba905ea38843bb925a9753394471e82d100f203a45d48e8c989747fc6e481b501d21a6c1c8829f0142035416782f109063a34741807b1753130490e4b9384ea3a2a55bc29f1c791e768ff86a10d3a1e7455b92970d4219841bc8373048e47d41288381058a29823ced2970d4219841ed8a6117260de41b9824723ea1e72466d23d1bca23345d48b9387b62e4c947913097531a7435085b9247a37944668ab787e62ea2466c8cd0b72378491e8de505aa02b4330869906a2091c6ee83710702460c1788df107ba4a046254a618d32298455b83b314d5460e6ef91fb03de49648d948cda47a16e405686a10d3a460c1f988cca307379494b86a10d321a748fa91832536298455b83b314d60e041f7529b8d424a6a8c1cde50d42460c94dc2c504a2378a5d4cb931751460e34c918314c14a5e350808100fa0b2442b5295a36608ec8e78dde919b48f46ee85b91bc2379416a80ad0d3206dc1ee80e91752233462582fd238a0edc3a684b30fee1ce411f927b0c5a37c291ec5b90d3249fc153923d246a0f5291ec5b9054e1a8434e923d07ed1e7612882c48b7302b434c85b924fe1e740e4929507a91e7605685b90d321e741e8929387ca378a3cec0ad252a02b42dc927f0cc21a641ea81cb1b724a4c1ba826f0f394a4e93f869907aa072c6dc82590f3916e65fa86990b72379494b83b31a4916e65fa86610d3247fc949825706f216e45c9830d23072adc1db8a5297271a645c983b1076e312a5c9c69917260ecc5ab45b98cba1954949826304e2172c8ff866104ae) (ReplayFast.packedGroup 6 0x2e438088070f46034c062869b1c86114c722854f0b2a390426c8d918912120a6b6c3bd08e64abc8fd92db03624b8c90080b90e0620243a18719017e03140c792f31ada36446c08393260205f400780ff051e36a41508059014536060c88d9a9adb4bcc0c791bb077a11cc95791fb25b606c4971920101721c0c40487430e3202fc0629311072605f40c9800f1b020a3c15080a31ada114c6c35311831e46ec1de8473255e47ec96d81b125c6480405c8701100e1e8c05f80c51c86114c0c98d7500aa0294987c48903b61362979d1bb0d3e1a742ce92f2a5ff122426c52f39cc24b8c1de91bb02de4bcc0c783af039a06440c992ff0d3236b46db8db10b2a1acc5f252ff9cc211cc35086550cc204146c0813704ae0d1a6c0c473255e4b8c90092db077a47ec0d8805d00aa4c046c052f3849e11ca8ddc3bd08e64abc8fd92db03624b8c90080b90e0620243cb92ff260e46ec7258e4107fe39142a792f2a3774b8c97f9307077a11cc95791fb25b606c490080b90e0620243a1839323760a3c150930ea3774b8c1de8473255e47ec96d81b1240202e438088070dda398400291bb08aa01b2987d2e325fe4c1c1c984731cc24c366b684552377095c12d8e7a9adb0ef423992af23f64b6c0d892e3240202e438188090e321c0440386ed1cc202fc127806d000600e401e8177237635b2985c65f0a6e1a6c34c8bdf17a6153c984c5311b994c1e23992af077a4c1605691f91be14c0e3098474a4030b6c90052ffa5b64b8c1de8473255e47ec0d880d3018a1a6c241849b23ba122497f8e4b1c7e0b8c980d2fd01714bfe96d83bd08e64abc8fd81b105b602e497e8de71b0200e492a52fd8e02201c37692fb807e113c03652dba5c61b6e26286daa57f121c720512f8b2a44ba942d1f11ced485e8f88dc69cc34a147308e510396485a730d28501a6034434c8e61098a1904731429385261884238446d85b60e4c008801302fa11b414a4e61877a11cc95791fb250a38e416d81b101721c143fb878b01a6031434d92fb1cc2115496d844307f20ffc95f52db81a6034434c85d30baa4b6a97dd28508e6097c72752f788aa48e28c1c5310da10a4623992af1c7a0ef48fd80d3018a1a6c01e81ed002a0a441fc861323054a1634e86a108e6034c34c80d10c8229241f992af25ee4a146278bab188e0a247258e3d25f31acc7225285a55e0f749428e3ca5ef11cc95780d30d3203443208a49156e1a7435083f3077a06c497b91fb0d3247146278bab188e18a49608e8ca5ef0f7474684c5077a11cc95791fb0362487297ac4c5097a3a8a973c70101714b3e8ee8e82a53300140364dd787ba0e4c52c4ab7a5a20b5471e447381a6034434c864108e52a368fd8ddf142307bc8e948d787262f52239d2cf039611cc397c72f05c20b8c710472f9c6a0b7c746447381c64b3c0e583bd0362034406284731c6a37c47468eaf098601dc05c8701100e1bb439788d71c960a7c14d81e903ea0a8470a803d23a601b410785d30b6a17d473e8eb30d2a181a46bc3bd1be201dc0d884c301721c0c40487430e32034c05f80c50d360e4c0f7828f05422a340bb817b0022000c2a78ea30906121c244840124aa3a646c6844f23ba475c755447381c64b3c0e583bd08e638b47438ded11ae39141c984c511ae39140f783bd1bda01dc0d880d3018a1a6c05c87030e0a20243fb87430f160a543098e9f090e0fe420085db1bae3a5246bc3bd1bda01dc0d880d301a2031434d829f006607a42438e9f09824b7a239c0e3259e072c0d886a10d361a6434e84c714220fcc23988d700ee02e438287f70f164b9c55b8e211c4e386c35992f4956f4a6434e86a103960fcc06880c50d361a640f481eb156e0a7c96386b31c824bd61ee854f18594a6626381b100ee02e438287f70e721c0440387490d3a1a840e583f304760d4494c80d1018a38f4728829b05420c0294cc6b325320f7497a92d4a53301dc263869b0d3230b494c92f58a9e395a46bc69d0d424b3c0e583f3098e0ef40d886991bba37946f086b307ba235c94c4473a59e072c50884c7077a06c403c84731bba37946f083dd2531284626380e3077a06c406980c50d3628440568ddd25ea47ec8fc80b9090e1c148fb83f908021fdc6f3878b1bad4bd61de81b101a2031414f92b703d235a403a92df8bb6474a508c4c701c606c403b80b90e0a1fdc3c5847325ce1c1c3f387cb0e02201c37a92cf0396034406292f50d6628442a78e4105364adc15092df1b054bd603b80d1018a38f414d92b705424b7c6bf4a118362034c05f858d0b26165450884ed1c8528461de80d10d421a7c34d8699256e06ac0ed8a10a5e7182423a52f18d361a6471e8e410d66153c67b52e781a60344062869b090e00cc1fc8401053e38fc9768e1688e7131c07181b100ee02e438287f70e721c0c40487970e861c0440386f5259e072c06980c50d3619742398483090e17bc24492e70802477497780771c4a35c401f819301154bbe2ed91c6a5db176c6eb52e7a59e1a7434f859d018a1a6c06981cb098e06c403b80b90e0620243a1879708e6120c2448701100e1e8c34c92e70d660e4c5f98be50b2a4bae2ed8e2aa5cf3a142ca845309b111ce03b84c725a6388455b8e830a9e184c23952d38d321acc1c9860b17ed4b3e0b183bd036203446dc8dbf1ba6)))) (q (q (ReplayFast.packedGroup 6 0x27cc14f8e2d03d207d4707803d00da1bb440386cf002a05c49934e918516114c1ff80c9096a039c03b8699037a0ef472282db01721c143fb878b1c4b49cc22143bd93e60a7c71681f505be46ec707428b877a134414582f105ea0bac16780d5018e153c0df817500ee1a6c748848323ba126c24383f926424cac34c863b0ba6130c9208e24a657039406d8d789c4b1e2c39c8443089e471c7125321837e01dc3858e3f01b600e426193209d230bc417a82eb059e03547208e571c4e0394748529981ca130c2ec92f69d2307bc34c863b0ba6474c2c28bf8877b0a2c17b82cf01aa031c2a7869b077a3a0c7428483090e12241fc930c877b0a2c17a82eb059e0354063854f037e01dc34d8699077a4a64241848709120fe420087771d214c862279306a63f1e8c26d4e91837e01dc9868e5b1d220394261930b889e48e294cc6991d3a389c07384b903de2f363bb91d2877b0a2c06683bc85171a6490d86990c8205d4145854f0d3e1a7432f84cd264214dc6d4930b0a6215f42ce8bcc85171a6490d828a9783020414f8025263d0a2e992828b05b64cac2a781bf02ea01dc34c8da91d3a040c07384b901721c04381880710121bb43d187190e8605dc3208e9d01ce0324061845325322f04147428b8a9e06fc03b869b05160ef404184cd004e121a995c69924364caa997cd830592375e1528dd6a63f1a84040829b053e035c0fa931ea65701940ba83bd05b64c9434c864100ee153c74e80e7037e12e405c87050fee1e2c38188090e861c6438088070f461bb4032816b0192030c2299299051e2f040bb80fd00224b8e22091d78a56055a5e0c18f0d3e0a845e080a3015201642554bc19d3a12e434f8699095a360c0438bc10afa13621dec1bf25c50a2e74e84b925b505d60ba83bd02de05cc03b828b23ae134499582cf05d60bdc1788dcb1c7a130c72880db00720a949298088a65b132c93d52bf804e035a8ebc28b00ee1a7c34d92bf01061334241848709120fe420084b1010a4cac16782f723ae372a995d325257d4c6615180b0a57f05d48f2c1631b510a2e2a7869b07264c640128021004e0334067829f257d05d60ba81730516479474382f72653493c73b53279d4a01dc25a93271c8a0b6470353279d4a12d403b80810536468c1868e5ca3cb01dc34c83931c8a02044f982f1263a0a7c7168e9f03d207d416f8e0f007a4794932d21b1d49479607384b501721c0c40486d324c91bde26686408517019498c854f02ea05bc0b980770d36130c8f2932709a2132c9368dcb1d06036c01c80830906121c24483f901161be437b87f710121b5c3818015051602e2993c54f00ca4c6434f869b2642020c2668483090e12241fc84010962021499382cf05ee4c346e553278a9e4c84992c4cd24f54c8674182f726412a7e54f80b8a3cb1a648f284cb262a38f4991c2f70c814796032816b0d3e1a6c9918083099a120c98e84871c7a100417b924f0962035c07891e4a647390474182ef2643493c737531f81e60b3298ec08105e20a7c019869b099a121a98dc5d323a54c661c9817325c7130c2a780770d361a6497184d109964c54720870b0106120c07180390912495498bc2cf0c814c5626593138d324c461788640a5c7130c2a7807702d61a7c34d92db010613342418487091200cc1fc840109620214971930d0e160bc414f530d80ee475e073845323ad4b8e16782d501ae0a7c0788e38a5b7390474e80e3010227cc178829f08a6389c0fa82df1c1246ee05c803d23754b3e75785311bb1488632f85370d361a6471e8dc11c8a392c29886b31991485e6c491dd1d4939866c691dd1d55372e7438e851afe153c967470b9c8a35d4721854f23ba39020b5c0e302d511b638580b885270e4c309846d052536a66e9854f1b9935b63fb86d688e7480498943bd82c6374a0b5c3bd08e64abc8fd81b125c64b6c0b58df11bbe36a416e80b882d71a6c0b58dcb17b905ae0b5922125b64b8c1de8473255e47ec0d88dcb1ada02e434d86990cbe14dc0e6930d07a535b69108d6d1cc20ef423992af23f606c438188090e3205e408192171b91372e91092db25c60ef423992af23f606c46e5931101714c4e71e82dd1d194c4623992af077a07341e982dd0db1372e0b1922101a6031434d8dd30a9e373424392fd0802372a910cd6d25b64b8c1de8473255e47ec0d881cb1d0e38f474682dd01721c0c4048797262248847415311877a11cc95791fb25b606c46b692e31d1a38f416e80b901a6031434d8291890e4bf42008e8082d705ac148530d85ba37047228531198a18ac66442918522072c730847323e2371e0b18dc68523063c6b692db25c639841de8473255e47ec0d88e3d1d1a0b740c88193017236946bf870315f646f44048e0305421b4c3a182909adb4b6c97183bd08e64abc8fd81b1240202e46b68da8a47b47ec34d8699261a2f7c0be810324794c3696083931b82391435985310b214c1e05c91bb8e02201c376806c9b534b8c1de80d3018a1a6c983848725fa10046f34d6da3760ef423992af23f64b6c0d892e3240202e438387e70f9635b47258e431b523914980c6b30b2a16326b6cd6d077a11cc95791fb25b606c4971920101721c0c40487430e3239841c98177001e0a3c150930ca5e7149c2a44da9a3760ef423992af23f64b6c0d892e32402) (q (ReplayFast.packedGroup 6 0x20c34d8bcc9cc305ac173924f00ee06fc16e8e151d0a47c47394e1581721c0440387a30e0a1fdc3c5877381061a6c22984df09b615ec244844107f21212319c1bf00ee0e4c3b982e725fa1dcc17386328ee7019c041816b0ee6036407280db01ce035c73084c90d66396c70a80e702d6020c03380d901ae13240728e5b0baa096c7544e158cba1a645f98d9184b6179a3b9c2db0ee618ce9698632979b389422383f90af64bfc242463389860b6c05c87050fee1e2c38088070f461bd434c8e63179a18cc5fc4bcd81061a6c7308eab11470a9426487e99b224cda3b9d2d302d6493c26180b90e0e1f9c3b987050fee1e2c38088070f461bb40338eab0c66114c1df83510fd2174c12681f31c2a00f403647e988a648e217cc08f051605c43f482f9179a039406d80e71b960ba44514bcd82e20a2c04787e905f2020c34d80d5090e10041fc82cf098606fc03b80b90e0a1fdc3c5927d02e21c2c71092ed1d010be6041869b01aa121c20083f9059e19742f78283098606fc03b8699075e0e4c17c8bcd0172036c0738e610d662fcc2ed926a979b1a6497d87050fee1e2c32e85ef098638d474c8e8d089e160c22047e981c6023c0b892bf0fd2130c03b81bf0e160b7405c87050fee1ce497782a71c411fa60b884c300ee06fc04792bf0e160b7405c87050fee1ce43c58701100e1e8c145816b249e4c2c3198077037e0b7405c87e902d61a64710924107a91fa638487cd0fd20b745e6524f81061a6c927530b85ba05ac34c8e2b1d0a07bc2ed83d906a2090295fc1710516023c0df80770d320e4c95f92fb8d662fe2975c40101e212c295fd2bf01b6039c73052bf9c6a07bc16d869b0cba17bc04184c301721c043818705100e20243fb86ed0f461d0c3c5828f257e398c8ed82a5080236342518484a57f1a6c04184c302d63a343198eab249f132407c924da57e121a319c4530c653a3634c8bf30bb23acc1388e7c8c67020c34d85830afa110426c83f909121212047c16b0d32023c31992af1c7a0bcc1ec836f0db118ce0b8808f0e160a2c04184c3037e01dc34d86331d1a035416782ef05ca121c7108e510802176c072930b1d013a363198171011e1c2c145816b0d324cd4746872f05ae0b841ea8e1b24830f9470f4e8d8d36020c14f8033090a122424384c905360a8432e85ef098606fc03b80b90e02201c37a87a3266e4c9425180a125f615f492684dd25d51c2e1e98e8c8c67023c1458171098606fc03b8e4b1c2e38f4170870b266a4904319470b82e2392c70b82e10516020c34d80d50906121c24483f908024c3499046338e1a05ac34c83d906a248546e0924f1c75023e1458083098606fc03b869b0c66035416784870802023c95782e71c7e38e401f844f01ca4c1a047c28b01061a6c31980d5090e00cc167870b05ca0a7404792fd81ca039c451d32b23ba396a047c2a102e21a6c1458083090e100424184c3037e01dc34c80b90e02201c37691db0d664bec8ee8bf900ee02e438088070dea020c34d8483091205bc0478d710bb6228a97dc69f0d3212c405093390d3228c28edd2fb1d311c2e14580830d3618cc06a848707f2120c24482cf02e2392c98691db01b61c2a319c28b02e2130c0df80770d364cd431992af240202e499d912525fa38fa99dd2af1c86114c2618077037e480405c8701100e1e8c72586b30d32349430c84daa66b020c0b580d901ca036c073870b053e009406b84c91cb64adc6c3463382e20ebc397869b0516020c26181bf00ee1a6405c8701100e1bd431986b323b60a6c14f8033090e12142649335267305bc5fc53378072023299ac489054202e438088070dea1a640479325014228c2992cd871ae2114c2ed9238a3b71acc0b884c300ee06fc1d7872f01721c243e687e91c2e2f362ed86348c67020c03b869b1c960a6c14f82a1006607d42428e150912476c01e808d1b190a2e2a7828b179a153c3198e4102e205d28f2c52b02b518ce0b884c300ee06fc14582cf0a9e0b9472b80e50c65228e05c87090f9a1fa431a428b82e2153c751828b1c820b7426181bf00ee228c0b8854f1d460a2c72082dd02d61a6438287f70e7205d474183d906a246cc8f28e26a5a71acc34c8bf896533a8c32e869916510a2e0b8854f1d46130c0df80770516039406d8e57256e360a5e6d27f1d052ca62f782ff17e518ce05c87090f9a1fa475182ef05ca3a0c72b86b30c66186c90e428b810227cc14f8e2703d20b8417f91d282eb4b4c751417180ee1a6c0ba828b02e2020c266931d090e39142008e95007e113c5948ea523ba362406d9325059e0bac17a8e5d1c5a0a940f7828f00da1b543a24b2980ee039c25b927b059e0bdc74381bd260d05c6145817500ee1a6474f817109964cd416782eb05ea0bdc1788e5d1c5a3a1c72280e503de06f45e6846b16512f36265869917994cd69968170a653039425e92f682e30a2c74f80770d323a9407384b502e2035416782f505ee0bc47168e871c8a07bc0de8bcc82e31a640b886409d2312d41ff8e2588a6110a0b8c28b1d3e3a9406483ff08a63a4474381711c8a38949949202a66346cc93986de9c4b05ac34c83d908a60a2c74f83ff096a4cc4712533387ca39da998ce9f096a039c03b878b0fee1c1405c82d91c5a47961b791e482e305ac34c83d906a20f5475280e700ee) (ReplayFast.packedGroup 6 0x20449786131c2d24ae15783bd02ea0ba40b5869907aa0f942e4808f0d36197490b83d30bde176c739892b01f2035a157c3bd02ea023c34f869b0d3a13442ce82af1c5a165467442af83660ba434c83af055e190438543bd83660ef2157c4d102d61a6417483d906a21a7c34e859d055e01dc170808f0d361a642ca8ceb19ce18946be43bd877a05d41e982e902d61a641ea83e51c3e05ac34c817505d20f641a8807705c248262ed8d7c877b05ac34c817505d20f541f284cb077a39ca6bed20901710ef60d9817505d205ac34c83d507ca0ef470f493785b246ca1dec175099a0ba40b5869907aa0f9403b83bd05b24c5c73783ff1d220ba40b5869907aa0f9404780770f1220243cb846f091a38ec17c8d7c877b05ac34c82e907b20d4405c87050fee1e2c39c83bd1c4a004c12043bd85d24c5a0bac175011e0ef490b89358e16388434d865d12690ef61de81751d0a3884047869b0cba132c2f7932b0e1505d60ba86db0966485a49ac5ef265505d61de808f02d61a6c34c8175242e4c847168e2b1c6a1acc07c8bdf126a24dc06b839325794c860de807702ea485c39780b90e5e023c34d865d0bde4c84995c5db19e94c8638188090e86023c03b869b1cc20e4c0f7924117b505d61de93210e5e06f403b80b90e0e1f9c3e5808f0d36197434c85ef02ea473e7168e350d664bf467b843d18d505d60de807701721c143fb873901aa0324047869b0d3205d42ed8bd919ee0e4c1db86b31c8a473c1204175837a01dc05c808f0d363abc7558e61099205d4992c3930c1e2f6a990c0d5019e06f41de807702d6198426684cb1d3a3a9471583ff05be02e438287f70f164c5c90f84430892373c22a852b1d5209c41b8815aa62f1a64939530f90121e5a986c083090536062298d80a61702e438088070dda01b400291d2a5ff1acc74f52fd8d661642672c6b319fd0ef604780770d36197434c84b708a60ef490b872f0bde33947438e210e1606fc2ed80b919ee1c0438288070fee1e8c3c584df0afe3602672c3bd242e1cbc25b8077037a339405c4bb387262eca97dc6b319ed339625b8453242e1c143fb878b1b021c0c40487190e02201c3d181bd0cba17bc46b84d10d3a1a7c2ce8453096e339471285db24b238b246bc4d10d3a1a7c2ce808f0d363abc730859511ad339604780770d36004421f817903b633926c0c441088e0fe41ff92b505fe3a8a1dec453096e023c03b869b0cba1a641de8e871c4206fc6c0870b0e5e17bc2ed80b919ee1c0438288070fee1e8c3c584df0afe111a6c0c0d5096e023c03b8699099a3a0c1ff8d81250349cc7484d818f121e2c40487f70f2e1c1423780b9091a0b643c8cd7f05f238f21dec453096e134403b81bd0f221cbc26780b90e06202438c92810a560ef4067808f02d636021dec077037a02e438387e70f961c0c404871901aa03240478169247a4b3c1de829f0a6207a496f8dbea5031c143fb878b0e06202438c8701100e1e8c0de80c908a612dc04780770d3611041fc8011090a4c3c0bc4791837a035406780c9096e01dc0b587910a564bec05c82db05be38b470b8531053e36fc01781568f2313340de80d50192114c25b807725fa02e416d82df02e2385c1ff82f9053611046b882a10f2212349409336a5fb1c0c38288090fee1c643c592dd08814bee26680d5096e1a64381870510121fdc38c878b25ba49cc71252ed819e36060ab81bd01aa032403b802f01fa041414f817d02f20e4c6c052dd837a023c03b801107fe05f41c98170a5a71a6499152bf8d324c5a74ac0b90e021c1440387f70dda1e2c74a8440a56f0dbc1ec52b58d364a160418486a4fb0b5c1708e1aa47701a471c8e170bb648ea935c06705ce035a92bcd8705f2390a920c61b051d485e34c92b49b971a646e54e9985ce49ea74ac00700d93a3617f8a109cc31c143fb87391c9602044f98e35075e1cbc0b592dd05ca07ac14f823b004a00bc1a8835302aa37626e5c2f50c810a4e25e84b71c824c5474e428b85aa0b7c70d41719c824c5496d408f82e2023c14582931b96228c74381b308cb3abc23282dd098a01dc0f792de9147372c03b81bd0726228a6e5c0db01ce485a451ceaf05ba228c26292390d322fe43128bf497df121424484da852705c40478eaf0516131404180771c8a27cc71682e10bb6372c1498e87037a2fba6e5c08f1c8a0a2c072933505ca39725f7d23911471a6c22784531d2a4494752428b81c60a2a319ce2d1d5e19742f785db17dd0be617292b68517023c74f828b05f23a1a232ce2d250a292217cc171011e0a9c157c16b0d320ba499983d4852701dc0b58699010227cc1778e2d053e0f6417081e906a2495c11d428b82e2023c75784c100ee06f417180b90e06202438c87430f2e0a2c95782931c890a2e0b8808f1d5e130403b81bd05c602e438188090e8638b41458e450c260e4c0f782948517023c0b88eaf098201dc0de82e301720a2c72e808105c64874150829d03ea0abc707428b81021c0c40486d30e02201c37a808f00ee0b9495b829b053e362415081e900724cdc044846502da0052047c0e3011e05c414582f90c661c2c16e8083098606fc03b869b01721c0438288070fee1bd43d1878b1cc2292472887731d0a228c6e547e9854a1fa2730c1710986023c14582f90c6639843854bcd88a6))) (q (ReplayFast.packedGroup 6 0x23c8e2823b06a24b52157c69b0d323392148c175011e19741578291149247342f78bee852324bc1578291255e11cc047870c85230abc148808f00ee197439785ef115e37e405c48af8cba17bc39784530e021c1440387f70dda1e2c39c8d8117de4b3c032852b02d638d4967806d000a08ec1a8815a8f0f19742f7869b0d32394470d8e631cba1c4e35985db19ed0abe148869926460a446e5892f0522114c0ba807702d61a6415792d101721c043818705100e20243fb86ed0e321e2c39c87130726388498591b300da174c1a880070c8a1104066852b0296056c6e4446580ee05d496880b90e0a1fdc3c5870310121c64141808f02d61a6c95888af02fa03f400881030882475c6e142af82ea1194157828b05a63882157c29108a601dc34c80b90eee4c7417892e1055d1dde03b86991c2e1ddc985446582ea394471c931d19f50a460ba829108ca2924497808f02ea0a449578465149211cc386c45300ee1a6c05c87010e06201c40486ed0e321c3438983930e16182c67c4713811e01dc95e470d8d361a6471e8e4b25f233fa232c29101aa05ac34c8465125e4adc9014465899a0a4495780d508a605d4047816b0d361a6432f846507b20d441b2836f0a6e1c4c38682d1125633141468bca8e1b114c03b80b90e0a1fdc3c5870d19ce39dc3c39308925739742988dc28e2739147208dc107fe4854298871311af4ae42204465899a03540ba80770d3224ac2668291255e03540ba80770d3238f471c82d511ad0a46047865d052217bc2328df9837a1c2c5f7c69b0d3233fc67c862519e911960ba8291054e05d41488bef08ca0a0c2298e611bf238b2730c28302ea2fbc0478df91c420ef471a4df980ee02e438188090e321c0440386ed011e05a4985806d0bb6000c38592c102f9332672883bd1cc52fbe397927d239911960ba80d5019205a426884530522119414f803300ee02e438088070f46133c229869b17dd119632e85ef2476392a148c0d508a605d40b58699052202cc0df892f1c5a39741ea83d907b60d4423293311c89119606a80c9053e0a6c0f482a123d50a4606a817500ee05ac34c846507b20d441488e2d1cba0b4c05c8df919910a460ba82910506398474cd27505b2386a730c29102d61a6406a846507b20d44266807701721c143fb87390f0e46cc713478780ee02e438287f70f161a64940429181aa1a6423284cd0192114c0ba807705220a7c01781f5199239841698e271bea00f403686ed100e1e1c9404e6181aa033c0ba816b1cae4b1c1ff803d00da1bb44038787088214ac29881571b85332606a80c908a605ac34c83d507b60a4414d82a101721c143fb8739238a05ac34c80d507b20d4406492231c350a4634c8e391c2e0b4c1484465899a0354064845302ea01dc6648465053e07d467d8e211ca2380c16991ba99f713440ba808f00ee0a2c96d80b907fe1c0c404879708ea18642374cc9899a03540ba80770d3224ae96888d7925602e2232c0d502ea01dc34c8e391c7a385c16a8291a4e64c2a0bac16b02ea0a4425b84b305ce130c752924f242e4bd2148c1b305210ef634d869907261acc5ef429182ea0b9c957808f02d61a641de83d906a20dbc148921708c90a461de817502d61a6417383d906de0d4414892af011e235c232c3d319f6119432f8537199133ee1de817502d61a6417383d906de0a44957808f00ee373c6e0924f05ba373405c8e73261e1c0a664c0770d361a640818531198a332431586d091af01dc34f869b0d3a197c2658dc70b3a14dc7218dcf1766040c2988cc5051a1b421dec29102ea0b9c957808f00ee05ac1de927b08e602e438188090f2e39848f8807702ea4abc1738291077a49ec23980b900ce023c0b5869b0d3233ec1c98bdf11661acc06b80f91d550ef61488175255e01dc1de8dc708e602e4743870310121e5c14888d71b8f132c75243bd852205d417392af011e01dc0b583bd08e602e438188090f2e371c730ce3d1d0a1c2c9278e731d05371e03b80b90e0620243a18719011e1a6c67d839317b605f4007924099f70a440ba82e7255e023c0b5869b0d32398472186b3249e33ec3048e40877b1a6c26684cb1d3a3a149928e42852306cc148817502d61a641738dc685230ef40ba92af00ee0a4474c847301723a1c8f8c70310121e5c46bc175255e228e04780771d5e39144518e731d3d0a461de8175255e023c03b869b23e211cc05c870310121e5c46b8e3d0e1639cc74180830521235e38387e70f96023c98088d6a3e30ef474cce9902e90ef60ba82e702d61a641de8dc787b247c41b78dc69ce70ffc9814ce7888200441ff814d1b9911962328e4497671a6c34c8bdf17aa15fc5e543bd82ea0ef40de8ce6877b2ecc7438175255e0ef4239807701721c0c40487190e02201c3768bb308a6023c7398393257b05f4001806c9ce74abc7224bb3877a05d45d98ce784ae399a5d9c453011e1a6c5d984d1267605d21dec3bd125f06f40df8e86877b01dc49780b9077a339c16d8e6699cf05d495783bd1c7524be266817505ce1a64495d273055d0ef612b8174855f1c143fb878b0e06202438c8e911c4a4b74741417582d605d415784b3096e485c17483d309861304752924f1d3d0abe0ba82e902d61a641ea83e50b92023c34d83bd055e24ac71580f9249e485c06b8e2707a6) (q (ReplayFast.packedGroup 6 0x36ac29891fc9b23039c97a808f1be237746f485db02e12d3e350869f0d362d3a672c08f260933166728dad01aa033c23292af1b6e47fc34d80c902d606340178cc50cba36426dbc08f015a05ac6f58df1249e47e26d6c4650cba17bc67280d5011e05ac34c865f1b5a493c7558deb1c563a942ed91ff0d66373c29b8db18a62336a6d6c08f038a119439780d5019205ac34d8db123fe06340178107053e36b267dc65d0bde39146b88cfa9b6312cc06a80c9011e02b46f88ddd1bd247e403d82f9053e35a40f480db25bd36b604780ad0f0e36ac3098ae09b5737640b08db69b0f039c259817115c32b846e64ce588ca33948ff84cf019e1a6c064816b031a00bc32e80d51b2233125e6c6131b81133e8ff866106f20354064869b02d60634017829f2402041c018845301ce1344259808f038a133c24284891afe2f34910807901721c04403931e9aff374c0b08db0979b48040738bcd1ae201e470a4d71a4c6392a5e6c65d0bde48040738cfb00f22f3267dc6991c96385c6e08ce78d660d4c5c64ce5811e02b46f88ce5255e182c6ef4ce5811e37c434d865d0d3217bc6ee85db1bda4bec664c08f1be237742ed865d0bde0b8c07384d109661a640e284cf1bda1acc4ab8bcd81721c0438288070fee1e8c3c58bcc8f0f1e1c6e04cc58cc2093412b837297bf0b7c70b446588ca023c9434bcb831a041c8da4b4f80fe2a740c68023020e228c06b44658d320bac0718641011e071426684b30192119416d86db05d605ac34d8b4f1bd647fc0c68dcf020e2f060b08dac969f023c0b5869b02ea37a48ff818d1b9a041c570c1611b551fa61a9918288cb1b6c23292af0fd1228e07881ae8fd3023c6ef8797a3fe370434d807f02d60634083878782c2366a3bbd1d90dd91b6e265921688cb485c3c382eb011e032426684650db6071416f87768f0f036c07392568eef01ec25982eb011e02e438287f70f1605d46f58dc7262e47fc90f8dce88cb023c0b5869b1bba119470b46db811e05ac34d8de91c821196916818c838b07040e28dd323fe37b20bac69924e605c603d92451d21023e0718175011e0a9c047817109664b4a148c3dd1741023e14886db08ca05c42618e8702e2130c25e8175011e0e4c14186a10d363a7c8ee82c91b120a9452e429182e20a442618ea48e1b4b545a746db82e205d42618e5c88cb05c423286da8e130f745a74473898a398a232c171051e130c722428f89664c4a0b8c17502e20a9c34c817105ee0a440b583d908ca0a3c168847324360d4403b8e2b06de372c6e78dc7020606ec8c1447388ca0a3c168816b0d3205c417b83d906a20a4403b91b30e7a1f3438480b9037e4992147c465052205c417b926d02d61a641ec835107aa0f6c721808113e62a4414f8e2b054207a416991ea82e311cc1478291125e01dc232817502e24abc55b80b90e0620243cb8701100e1bd4047869b0e1a3a143858e731d06020c8ee84c90fd235fa386c473011e0e4c34d8bdc88e705c49578e3b02e24abc71e828f1c9624bc03b846502ea2adc05c87070fce1f2c38188090f2e1c64033808f02d205ac239923d1146479497e4473a55e0da4910428f852224bc03b846502ea05c49578ab701721c0c40487430e321a6417a8473051e3a1426586450ba6178c97b8e8a851f0bd4148808f00ee1a6c1c988b302fa05ec00780ff031e0a3c15082a505464cb46d68d871c1a372c02d80c3014511ce17a92af0d32390c26586450ba6178c97b8e4882e30a44497807702e21cbc05c87050fee1ce438188090e861c6438088070dda119404784730e1a1ddc1c98e2125de1c2a3bbc65d0bde023c03b869b0d322f6c5ef88b302fa05ec5ec800f01fe063c312828f1b6e476c15082a500ba363407980a28e1b05c4397892f08ca01dc3bb8e211c7a1c2c04085db0e191dde04781710cba17bc49780770e5e02e438387e70f961a6c34c91cf011e05d4148817108e619742f7892f00ee1cbc05c87050fee1ce40b587770f0e2f04060865d0bde023c5f7808f052211cc03b80b90e0620243cb8701100e1bb434d91db224a3a8c1ff8bca8f0f1a6c34c8e4b1c26176c5ec83b719ed1dde047829102e211cc32e85ef125e01dc39780b90e0620243cb8465019203542648777053e1e1c14d47779c96228c2ed92f088e719742f7869b1c564cac7554171925e05c4239817525a2119404780770d3602e438188090e321d0c3bb8e21072622cc0be817b001e063c14782a1054a0a8c6b892611be91dde38287f70e72132c34c8ac888e705d496884650522023c03b86a10d36198434e8e2b1d0a07bc0de839308e6474c15185d91c1a3aa4135837107de4b545d04171811e01dc34d869915c2132c98a92bf1c7a06f405c87770e06113c4048e3f0e321e5c89292dd0c8205c40608bcb88de12242744ae188ca0a447158e431d0a0b7c04082f1053e0a6c0de878783d20a84239446582ea11941538465052205d49368e5a88cb05d472881bd00ee119473182e301721c0c4048797011e1e1c9578e391992228a232c1750522396c2658dcb02ea39440de8077051602e438188090e3205d472881bd0522396c0478077262a38e4958846502fa05ec22780fd01fe063c72a8d9f00ba149c09c4291896e0a42457c39306a62ce2386d21d23a60a84570447380ee02e438287f70e72) (ReplayFast.packedGroup 6 0x37041a98dc10d36197c29b8e450a62153c5b740af82ea02bc98284db077a3a0c319c9350a9e3a1a1dec65d0bde0e4c1de8e271d46176c5f843bd87261a641de861317ee1acc31943bd8cba17bc757854f04e60ef20f0c1e102a90ef634d8393077a2f6471a85d91d65136e047869b1a96354c6b083930c2645ec5ed41e184de0dc2057c6db016607846f580eb015e485a0f0d2170db605d405980af09b61b640f080eb1b8d1b660758e9c83c30e4c34e869f0b3a1a6c2a781e117a9136e0758e8488cb023c0758d5682eb023c69f826f1c7502ce05982db05b23882059cbdf1c7902be25986db23f6023c05c80af02ea02cc23284879a6a09bc6f14465896602e438287f70e72023c2328d4b1c4209cc8e385d91d1511961a8808f0e1a45ec1378e6f055f153c73b40b3896602e438287f70e72032417580b3252a3772059c4b301721c143fb87390cc202cc1b891b31c42389c716854f0e1902ce25980b90e0a1fdc39c870310121c6404780b307260abc137823b1a790abe00781ef02fa4b6471341758d3a1a841f882eb0d3209c40b5d2ad0c7902ce047826f1a9502be38387e70f961c0c4048719096638f47208ddf1c8639142a785950b1214ac976408f890e05d436c82af011e05d415381750d320bdc37b408f890e0abc23280af016605d4047816b0d3237746f084db01022a44177829f05420f541ec81e923d9136e0478de908ca05d40b5869919ca377c17b83d906a2472439e86410c7a1f3426585d30f1e3a446f54465890e05ac0ba84db090e11941578175011e37746f082d30e5e0a9a232c48702ea119436cc16b09b71a6417983d906ca023c6f1446581c61192267d2a725960f941ba446582ea05ac34d86610d32119416783d507b2133c03f91ff031a0dd401783e5053e3a6436c44cf82ea05ac34c82cf07aa023c6ee82d325263782232c465090f05ac94d4465855e023c6f08de91bba119425f8dec88cb023c6f4807b02ea05ac34c80b923461c146728ddf0fee0bdc39c926707b10abe0ba808f02d6198434c82e907aa0f641f2881506e905d6047928708ca023c0ba84cf00ce4abc55b8787038a1a6c041816b0ee60abc0c680e30062041c24384850966132424484db01721e2e03c8dc125ae391226dc701100e1e8c4aa845309b50abe0478de11b7247ec6f880e5098a02e43808705100e1fdc3d1878b055e4ad41fc84011bce113c22085311bd91dce047816b23fe37848fd8df101ca131405c87010e0a201c3fb87a30f160abc95a803107f210046f3844f25c50abe0478df1098a378407284c91bd637b43b982ae8f0f13346e544cf811e0714232817505161cbc34d808302d6198434c865f0f0e47fc0c683790062121c26784c91b9e38ac7558ea50a6e0d4c359853116e91e1e145872f011e37c46f08ddd23ee13140728a8d0f0e4ad42008de7089e4c2c36f8919801608f23c3c08f1be213148fb8ddd0d3619742f784c90f0e37ac66489288e5f023c0b58699099a4c7495a80310802469c6f38de11bba377c01f844f01ca01b437688070e6a2b220bac1750e5e4abc6c08ce48f2f2f346ec472f811e07140ba872f08ca2b8403f91ff0d3605ac0c68107178205d4232872f15c247fc48c869b00fe05ac0c680fd0cc20de407192f50f2e24ac1c882a12439246632f85370cba17bc03d8ea31b9a3a7c17f8531123124ae72b92cd1b8624ac03d86d08f2f2b848ff80e325ea1e5c67d895700f23a32570d2f5011e37c46f48ddd038a176c03d808f1bc203948e992f703d637bc6ed826b1bc51e1e040808f01aa0a7c0f481c523a505d60ba8dcb169e05d4662807f23fe05ac34d818d020e2f042328175198a01fc8ff816b01c61a6c0c6810724f60bc414587871b0e35fc5704d878d3218ea6bfc1ef00f24c6c25f8d7e998b023c6f4808f26262f2e6ef860f01592d3e04781c48f2f0ffc25e807b05161a6c03f816b031a041c8ff80b90e061c1440487f70da61ce43cb8b4f178336fc0b08d98969f1a6c03f816b031a041c07e91ff03de005401d8d8f09070d4c8d9417588ca0354064869b02d6120c0c6802f053e2adc08391ff011e07142658175245e174c2f18b4e956f4b4455b8e38969f361c7548e431d3a396c03c932882eb032434d816b08ca120c0c6810723fe132c4aa817515c125565e08dce82eb12cc232828b011e071407180d502e9120e04781c50996038c25980d51bc237a46f582d502e91196047816b0d3611946f288cd00fe2f2a232c46502d61a7c34d8cc512aa4abc1738b4f1b6e339426880830906121c975926a9b031a6c03f816b031a041c8ff895715c21a6c03f816b031a041c8ff808f015a184c3c349578d3601fc0b5818d020e47fc6d5495588ca19742f7872f198a023c0b5869b0d3207144aa8083090e00c41fc8401234e379c6f88ded23ee113c26286b30886255c974495588ca19742f7872f198a023c056816b0cc21a6432f92f51b0225548ff8b4f06f214dc1728cfb00f2364430982ff1d3e37343598db09b231a6c03f816b031a03f48ff808f038a37649678e3506a6038c36849558cba17bc047816b0d3237ac6f88ddd1bda339407c86b30bb60204172895501ad360623292f5011e07143978cc5015a05ac34d866101ce364403f91ff031a2d3c1bc810705ca33ec6bf807901721c143fb878b1b02))))) (q (q (q (ReplayFast.packedGroup 6 0x351a147c08f0db202bc8ff866106f20a3a380d2131cf90a3e14780f50c6744dc232c04f00fe1a8434f869b23e905ae34c816a851f05a405691ff00fe023c34d86991a7a354c69982df00f606dc1a980b91ac213043098d3f07220ac417c82a11a7234ac06e8043038a119c5be86b31ab502e603d808f05d61b6c6ab8465096a02e438287f70e720a3c12081e903de0a7c69f428f85d64c5a057c08f015e0a3c69a825d1bc50a3e057808f0c6602bc95786a10e021c1c147825d04a60b1473783930d36393c73b854f14ba0a8c700428f8e0e0e4c38080af255e023c389828f04a2351a147c08f1a861a8434d8d39058a0a3a389c08f22f51c1e05792af011e34fc12e8e3a8e0302bc12c808f04ae351a319cd4b04ba399a239c0e9244d02ce040911a815f02bc0598de5051637840748de900f606dc6f684c301721c044038749111502ce05780b31d0618cc7108077125e3a1c25f854f1cce023c6a586550cba09a423984871d02173c98a8e031ca2023c6a586a10d3638f416282a3152e16ec5c9448780a6449a239ce51011e352c1348e0303d60b4c34c8e8501da474c2e9847305e218f2239ce5101da380c71e82a324390ef615680df23890a3e1518a5c81671a7435080af07e602cc1478e5707ba3a7c0478d5300c63a8c350869f0d361a643598c2d175e05bc4e9924900e206aa147c0af01660ef434e86a1015e0fcc059828f0536023c34d86991ac245ec6ad83dd0d6630b2147c69d0d420fcc34f81ab07ba11cc260828f1b12064c30489cc88e71a6c7578d8d0a9e064c4e243bd8d3a1a841f984731cc60a3c72e429b809a03bc89b429381021a848f0829a851f0a2c0de80770d361a642a786b3185a078c0ef858d017246843e540b381660bc4040829b054202bc14581bd00ee0a4c72b83dd01d20a3c8e24293815e02cc1788699246a1a8404082f105360a7c0fa82cd004a0a84147869d0d420fcc14581bd00ee0a4c07482ff87ba4712149c08f0d3e1a6c34c869d1a863974077854f01ae132c2ce8e5b0b2a308c5ea83b319d505d606992e4816702bc059808f1aa61a8434e83f302ea03bc026808f226e354a0bace411cae1a8499740b382ea02ca148c707017105d634e86a1015e0fcc0ba8291009a449a148c6a10d3e0b240d5829307260bfc148854f1bae3622148c69b05210bfe34d8d791cba064c2a789b285271a6c71c8d751c8a064c1ee854f138905d6047869b1a7e350c8bd8393052102ce059806324ba05d20f0c0ef249505d634e86a1015e0fcc34f84ad03561a7c34d869d0b3a05d41c981e10a9e26cc5ea81dd174105d634e869f0b3a38e46ba8e451c8612341ee8595180d02ce0478d3f072605d2057c0af018a034405f80d3036202cc6f28de91bba01ec16f8293260a37c415882f9053613046ed8d690542010c17f80dd03890bfe244848d09d237aa149c0d3242d07866c48ea5032612344d741758d3a1a7c2ce808f0d3645ec6ad8d570b2a2f52059c0b3011e1b62059c0af0166034c90b8ea305fe19742f786a10d3e1a6c34c8e9f0d662ca467b839302de390451482f9035502ce05780d3242e1a84330869d052609bc1b883f1055e1c32057c0af011e121a057c0af050605d43c882b11c06010c71080b325121c2c741807701020b9414f81e907fe176c0f08dc90206005436988090f12487c74341e1811e352c057808105ca078414f41758cc20ef41bc80b30cba17bc34c81751c4e373475182ff19ce3a7a0bac0af01020b9414d80b3052609cc1de866106f205d4397878682eb19742f7869b02ea38d47168e310a9e17545bc41758cbe14dc34d817516f22dbc2ed92ce82eb153c75785db02e90ef605980af01020b9414f81e1052719742f7808f0d361a6469e8d6122f61c4c6ad40b3815e0204172829f05f2023c34f86610cbe1b6c25680b31bda37946f48d351bba37ac6b481e1091a0de46dc853706a614c45b040b3815e1a7c17c86db095a0204172829f0506023c34d865f0166352c7418e850f223a1c0f0848d0a9e372429b8531190d02ce03b80b30db602bc04082e505360a8414f82f905620a0c14983bd03c21c647138dcd1d3a360c74f82df06a6040c29880e10da11c66330837900ee0be436d808105ca0a7c0f4829b05420ac438c81030ee6153c3c3c30d0e191dce7528e0f1b120ffc021848d01c2023400a8d6d0df11c6634f84ad0d361a646d48dcf1ace12345dc8c8f076e2d8a1dec08f077a354a0f0c02f004a19840f043bd811e34f46ab8d391a560b7c021848d01c20716929808c815f02bc059c92f038a3792057c08f015e02cc98283bd0db219841bc869907261c647138dcd1d460d4c97f8b468e330e4c33083790d361c643b98bdb0f2e184c1a98e348ee71c64397c54f1b520d4c716471987261a6c59c8b410a9e1c0e3098eae8db31b646a544db933e0ed44d643bd8166198405783791c7a390470b8dc106a6392c32e85ef1ae205d63048b88816702cc5e58de8816702bc0ba866106f202cc8fd83bd09b61b661378e6689b7485c36d83930cbe14dc259869f0d3a16743818da909b6040c7138e9f0db21fa2381c69b16722ecc71683531ba5136e259854f1b5238b46e3810306a603ac59d80b90e06202438c81db02ed0ef63308379011e1a6c69e8d331a9645ec45741758cc20de471e8e411c2e) (q (ReplayFast.packedGroup 6 0x2ade1928346953b12e43d04a9980ca072c06b43e987d21aba54bc6c30d7d2a36175831487cb0f941e74a7981aa139a530c5750d5d297609c814102120d1a514c3fb088111a60e5806508d127ce3f98430935f08f40098442933f0db4334495786360e5a4aac495011524d616186ae925f00cc217492b85ee190a494c02f046523360948215006922be0fc823291171b5403648158b8e09fa407c6710cd60e3a405c3d110130f3c17b86ba900f072c1fa47ff8f4613623fbc5c708611e4e3c987388feb03cc25380a68fe7101420186688fe306fc3d047ed8d861aea3f5c75d0ea51fa616987e781be010c15687e08fc748cc22147e180ea4842057c075015d0ef603a83bc838b01d40e247dd81ba49523edc2d3253105c625e81708fb301e495547d5897249623e9c2d511151f3e03d8e728f9b12fc90f47cb896e38923e1c075266d1ee6047912a82ef01dc0bb408d80ea0232048c075012105e603b817882fb01dc0be408980ea0222238c07b08e105ee03b817a88df01ec237408b80ea022a14ac079052911d603d84748f6f1ffc3f847b18ffe1eda3b0c7ff0ec11b5e3fb86d68f531fdc3ed47338fee1cca3d0c80725cd1b3e40386ce8f2b201c3f1477f900e1e523bec77f0ef91dbe3bf876e8eb71dfc3ad47258efe1c923cfc7d50fa51e5e3ea87c28f271f543dc47918faa1ec2391c7d50e451e1e3f587e08f0b1fac3ec47838fd61e823bcc7eb0f251b8640786e08eeb1dd43e747738eea1ea23aac7750f091d2e3e687dc8e871f9c3e5472d8fce1cb2369c8090da51cf640487828e63202439846538fea194a39cc7f30ca51b863f68652802b1b8400a46d78dae0052369c6d300291b3e367801487db06cc1f64735a4fe2a62397c08122c91c66040915e8e2f02048a947118cd6456a386c05b22a111fe041847e815701f405540a780fa029a2e5c66d0b950d2e338834a869b19c41a6448181061202242c08309090936033824c853f020414f429981020a6214ec08105391aee34c86ba8d7f1a6435f455f8d36157a2b0c69b0ac1158e34d85628abb1a6c2ae415580ca05520adc06502b50576032815c814b01f405240a380fa028a054c07d01510566032815882af01940ab45d18cda17422e6c66d0b99173e33685ce8a5319bc29443498ce20d221a7c671069d0d1e33883468d2f19ac34b418780fe061a0c2c07f0309062e03f818a8acb1a6c2b240b988c202e2385c06722051c260478d5a8e0f023c6ab4705811e354a381c08f1a9d1bf60478d428ddf023c69f46dd811e34f2319c08f1a71175e0478d328b73023c6974581811e34aa267c08f1a6911ce0478d4a88d7023c6af446985ee49da1fac0650e210fb603b80ff032205da1e9c4a709d1069e36686ae834b069c35681a4872b0e9c16242f9832606447c242af85aa03a41ee82fc85171d2c3a141e18b06160494b83be82d70fd435383ec817301c433080b923fe133a05cc0710172332c6f180710172332c174869907b21b64069865d02d609cc320839482d701c466582ae817301c417486610d3202e41ba81cb07aa05ac1868a9082d70a2c03880b903c20be405682e90cba0994139816b0bd20f4c234854f17dd11a67168e451b12383c75682d90552175c92d41e18cc20dd40f08071039647ba17cc69f00e20ba434c866101720dd40e583d50d3a0be46f68ddf260a35a436d84ad1bd616742ca848d17760a241868a7888cb1dd43cf42f980e20a2c174866101720dd40e583510cba0be4139816b072b17a45f783d285f30ba40d9869907aa153c71687031b121b6c06e932685171b6405cc07100f64b14902828b05f209bc1a880b9015a0a2c03883e505f60ebc047869b22f634fc6138bdb072a0f7c3bc880b0eaa0df42dc8b1281730a2c03892c5240a01ec05c82f985620be454882a104de023c69a917b1a7234ac08180430326037404481790dea0a4e4038716817301c4174869907ca0f5406292c5240a09bc0478d3d1a7e0b6430980b91ac10a2e03892c5011e09bc699418da3660a248a440af85a6037c8d982a50df901c6057828b0db201c405f8633015d01c6232806300fe1a8434f869b153a06340838071035d0a3e03a80df055a010c044428b815e0a3c149808f1aa6097471382691c1207ac741828b23fe37341a9823b0e6a201c3a4866106f2395c0b480ad0d421a741f980e907ba2cc417e828905420e4472042938e0a097413a826900f605a434c8293119a38847288e8b1c0606d416980e903d611a48d380d101a63a1c26191d30ba6175c322870a88d307ac169807b02d202b407e81071b4a011c2ec91d3047a11a436e42938d3a1a841f991ff0cc20de403d8169015a0a2c386846b08ce1c1c38c80d103820a2c8ff829325061c22149c47305261cbc1ee86ef23891cbe6bc8dfd1c720aa402181c48e330a2c38c87068dbb005436e873c8e331a6c03f818d020e070414591ff0e131c2407483dd238a0a841c8815f1b2a0a8c6cd470982be367a383d1ff1b8636f40db80e907ba471415082a307223702382c07b02d202b48ff807f011e1a84330869d1a96350c69982d503820fcc074870507ba0e444f982a106f2471423587088e0b47fc0478d330e0a057c6974705811e34fc6a186a1250634ac16482a50c1e2982147c08f051e095c12c8d468e071c0c72246d9811e) (ReplayFast.packedGroup 6 0x12bc20684310cda1abc28a83ab0f5621048d68e82a2431b0c48f8a970fda0bdc32383cd078a186c890916f0b3a247c54b87ed05ee460429c8c8522f621b28c0c61911e545ee06b80f31a8d45be30c8a7e990b18646424d47875606ac5e68107234921b648f86750cf2192c324916d0246076428b8d4710d945b630c89e6a243167427180d71532233c42c85372242076441e516581064a14986802722bf035c6dfc4e30b39191e48f8a970fda0bdc31183af0d8619e432586470ace386c6c38b7d02d2072423084cd07321dac3c38dbf0c36185430c828322be0f3c44c8a5516d20bf406b4dbf8cf236fc623912b171d36fe48f8a970ace361c0e486c307b636fc8afc59d123e39442828d8716fa14e429b87ed099a2a5c17b8699021a2eec1b68a9909c603cc8ad86690ce21aac5e6813d003e12028adc4cd0812120248fc6c30cea19dc33c8b731236247c66c915b198e1afc35d83cb079a18dc06b8cdd0ace19dc343861b1526185c30c8cd31916138c04c84b1084615128adc6750cee336433c8b73152e0f2c1e6891f12361b0c35d863701ae337430c8c8b09c633742a5861b15260264643913890db2a5c1d7886d22b644ac5bd8b430ace361c0b48398a2b72a5c1d78c290ace361c0b48399175521b654b87ed05ee0ebc8ad88cf1886234c5ac8637079a035c6238bab072e0e64144816902de29b443689cea2b72a5c3f682f7075e44ac1e48b8b113a22645a18637072e0e6406b8b8f051205a40b78a55134e21b61d5809522d920be4178121024a27ba417c99302462bda40fc86d103e0494417486d82460484436515389fa19a28a2c6cb22893916324864b1c8945462b9859ca2570f1471c511b8a0a14da881c38d1d513ece0d581a900aa029a7d4c59b22653e8e194812d06993ace1d580a1059102ae02c80aa9d5f434c2278f529d5b3c84755c44f21293aa636486969d473a8c7164ea580fa020411682ca9d4701f4040830d1d3f087c1634e9d843e0d3a74cc123231d3a361d083469d170ab47d94e878296415a710c0c90176020c03e8e208e731ce43c885149d0b15e425648f18c4223c2741c16f07313a067f581931efd39ce2b38e5090af1fec8c981889097215c4254e6f824a399e948833690af186442b4e6384460b1a730c31902420cda72ec3a500fa01fc8b64e5b83263dda72bc3b7222939563fd919324d13946041807f0ac1393e2f885ca91e3186c4784e4b89ea145a71fc08300fe15a471f4e498d0a45da722c5171c870cdc720c75b0f652b8603e8029003201fc57081a49c7f13fc2b14e3d80fa02041654e398d8a1afa71ac5df0cd1380e1d38e029c6338c445083b3111938c61d883b711b1309e25e8c269c5b256c30d885a9c570c341644947928e185c4ad4e03843e0b2a700ce011c05389633c8e249c4f45bc4094e2586b21a3437488049ab719c46ad4e2189da12b270dc08300fe14142b14e178cf20c7c19b8e158fd60d62709c029018a0552707c19703223ea23dbc7b7102538361d18d949c131ab41fb4e039fda065c7d14e018322064c7c04dfd8afa22ca6fcd245088137d602c80a69bdb080410186689b0336041d580a48d9f07ac3674deb89820ffc2ed84489bcf1204942856b1b0d379603d84bf0f4137860e481849bb719ec35b4dd9a24a157c29185990a9110fe08181bb157a48fc36886d30e8210fc1204dd780a244da477c5f918f1238e2fb85f318e9203640687f891b7017c4f94415882a236c20988ee882b105420788e29ba712342458f82802b119400a435d896e114c5f7844686ab0d54325835c9b9f153c2374dcb854a372a6e6c05b0279372e044925f2545372636386ae9b8f044c8d24dc3854a07bc9514dc180be00d26dfc3cf07a20bdc3f64dbd8b5e19a217ec31107460264164428b85a20bf414592a29b7313142ea84429b6f071c086815c9b630c941d483489b5b072417783ce9b5714e42164da981e2029a6d2c3b7233d367e2bc8d9b814206ba6ccc2e907b1365618683f69b23087c1a34d8f8d921aba6c6c56f0d5d362633991309b0f14142af4141820e061209dc141003604ea275c0f309d510d605082cc885710ac00f84349b0303cc0534d7f80b2128c6bcc401085935c633285ce9adb13fc2944d69845a0d326b3c4230a5135861d08227069d357e18c83b506b1356e1d086ae9aaf0c941a54d5387420d226a7c4230b9d352e3b487570311351e3d787689a8716b401a45578afa155a69fc07700f6332427a91810f7d34f617783d49a7304c42944d358b5a16ac01a4d3389fe1572697c66d0d5d34ae099834c99f70bdc31f4cf78e4633ae093819899cf0c6c1ce4ce58ffa1a32665c4cd0c7d332627a855897230bbc5c849198f1e48dc8ea8919247d331635684aa991f016405243bf87260efa643d30d250a10048994c2da4e21e22613c3ff08aa2fde2218bef8eee01b25efc5310f9a450c0a64bd9832e02225e6c573035d013602680a497970bac5e0c4cb0c7d2eee0e3810d03092ece06180c10c812ebe0898184972714d42ae4b89838e05525bec5050ace15725bcc0e1008a12540464b6f830a2a5408a855c953f01dc16f81bd153d2d8e2d9866896c30b043574b4f8aee1aba5a3c2e906292ce603c82db23812cc609c8b2987520d1a589c7f308592b8609e857703552b2604486210115))) (q (ReplayFast.packedGroup 6 0x32c1ea806312b222e44b488cf05120ecc799414d804e005c337866d0861051e0a3924900c6009c00b9069029a16642cd87091e9e3b147b7844d239a3d82762c0631d8a09c47a14ec580c61c246ac8023002e48d406780bd09d21a5403180671e521c246ac80cd0046005c012873b1ec21abc1a18137071e063c1d581a106a23b1414c8045015e3ce239dc5272459053683481472492019c0328063004e005c93187091ed63d3c7b78f291df2112c25b86951ec2149c216826b0a8a48b478c852b0d961b0c0f591ef036a03ac1388f4305a608ec39d8741228248fc004814ca4cb4c6437748ff8046005c33888fe9e6b03340318023002e00941a191f1026e149c1d582991e69495e932867124ad49960f782d900f201940318023002e04f409b866f0a4e1abc779819d17ee3c141a8843e91ff19bc09e48e981721c1220ac41511d2104447f526380c611447b55069889e051c8349248a4c3114c866525da52206228e6c5272399496e0138017239b48b42165069811e01940138023002e496c2938431085a04f409c866d239a166c0b1845320d1496e032816320c94966074902aa4af0d0c3574147828e24e292ac7fb232645e2927c79d0a354926924806511e5492e06780bd09d149260318edea48b018c0338ecf05a649061388ed2a47b1a2437087f8a47713b476e41478b26051a91ac6af1ab60e9409b5223889a3d7a0a3c147019e02f42769222a45f16a42e5522d8046005c09e8139244f19c48e6522380c607547b5502b85a62ea48ea81450475051e0ea814700ca40ac979844f2443460c90fc16320c5485e276902ca42b464c19d502b83aa460c815521384d63ffa908c271201947de0b19052a2f7113c86647f7804e005c3fb4d67a2f62d8600684489287068405148f382c63f7a43fc4a916c120f627e85c98aea359a26bc6730d69134e05084b083ab051c2a485c923ee114426a88f30896114c26984d7028e206c0ea883d0a8d0756033806500c63ba4779842303aa181c138826b0ba63bb46cf8ee6907b13f40a389630d1e076c41e85750ff6464c0af81e3119e0e944a18529026621fc0c488b8a403181c138826b0ba63cfc78a8d9f83d645ba4a1d2f30846367c4a1861f10b147de0a384510896114c03188991ec64bcc0af8ee0a3df0334065835107ae47ba8cbc3b3232d46861ff846e9d0f032c01191a497ef0d0c1d2838e920b464c19a485790ae1a3a470c8e11d6a064c76548e1832e064475c45c988a6112c03188e089cf3bbc0af8ed4828f018c27381470d2a23942e48453089623867a48527105517260318027002e114c22585c8918b018c2288f50828f48040a388c491bb004c0028bf69133019403184511df517268d08f48828f019c03291030d2a051c1ba86670a6e1722447c45300c6112c76c482b80ca018c8fb45c98a860194881869500ce051c1bb85c90d92139c335888f11c2076c41583a5169d223e03184531e9d051e273889908a6051c29d91030d2a01944478e8711b922660a3853b2206246c44c814b0d2a01940318eee828f440c0a38027002e1814218869511ca018c482894308263d220a3c4e708a623920a2c147028a46fa902cc2d0115480e1c18ea8a403139c03191fd88a611447b751fb824a146a8fcc3af06f147de8f68ed500ca018c8fac15f1ddd47c6011801702720ea409e51ed82c605947eb519f8482168c0a6506d9dee057c76e44e789ce467c8f686930d2a018c384866b20da47c429286aea3db1a540318023002e41b47b791f10a4e0d0c7b08137089a0e9446244e7a33e018c384866b019e02f401180170d2a1a4c8368f6b23e247b4273506d871a058c032906d08aa23128f8c06500c63be40af8edea3df01940318ef906a63d628f6c139239a04f28f5c3b522fe47961ef91e18efa205a8edc3ab1b3d475e8c98336918b23840f188c4a39f058c0b28fdca39b0ea488e51c98ada1aba8e0c22d237735c41a351b580ca018c8d9d05502c63d328d1c5a90bd546863028430a33f43648c1c0cf017a13b28c0c125231d45ee1698918a2df0b4c8e946df8dbe08f28b2c6630cce08128afc113021206a2890c1eb1d070b8411e4dcb89b2222c3d3495b85e64ada38fc40108fd1bee1fc83fb08fe128c7af419581fe06540bc417787260a9437d81770006003c4ad46fb8e3e1c743a386fb0fb20014044495b85a2372a48fc1bb02060532484c1c3175123d6283889d881219a2420c19b02811e5e0ce8140891f19d433c86c3152e1fb417b848f0f2e2fc445e88b9168618dc1e680d717ea18646df8bbe8f2f15c4323464b8c322da2323cbbf0c322fd2247c6751082346c48f8a970cf21fb44208b8f079a191c1d7864b0c9218dc67c889d145605bc1cc87690eda1ebc3cb855911ea15bc2b88cbd091e328247aca970fda0bdc4ac895b01ae1b0c3248539197a123c6df8ca0891f123c28a489d952e1fb417b863712b2256c06b86c30ae61674271917b10db32843108ab290832a5c3f682f70d8619d433c861b10822e2c44e889914aa18dc30c8b690ae221b41e481c916b207644d380a1075606aa436c57122bd2106420856f0ae215cc4368c8490b7186464f48418fda1b0c42084cb0b39210648f8539152e0f3432583af0c36191c3f682f70d861a64324916522420064016807d10b624c4484861911ea) (q (ReplayFast.packedGroup 6 0x3d242258f4c828f0844035884d028e1a54032804b0a8e152428f8536828f018c20a8f6308963db2025c8b90b2601ac108814700c606e402586d91a8a3b547a484c308960fec7a6859910b221c47608343087d21c637f80cf017a018c011807501ba011423682df09d23d1c244808b031e064c6f08f0090b3018c0328eef0a62130c06780cd25721dd4224858f0ba6176c35886431ea510fe2cd86ae868741a44a1404b842201ac0258023002e16642b7857302722132025c1471032084403588b9068610fc03186af0b36105442a85310095215603280631de61bee2258ef6882b1144911404b828e246c8e6821100d610fc40c88b906861abc2cd884d0046005c29c813d068a173c34984c303721bec02584148df7018c7b18f5f04e2181c07588551e7e174c6b3404b828e4734108806b087e206445c83430d5e166c4268023002e14e409e83450b9e04e43658693098606e406780cd017a018c899881b0956134c0cd83151b0e21547af86fb1e2e3d040f5804b24b1215622580eb24023d8a426c063111e3b7240cc0cf0196019403180270046197c34d85d7256a469c29b85310e26243a21fc0630046005c338866f027a34b21a1c4c3037203340328063004a213421f8ef31d923bec1a188190d2a09ac834818f03422fdc773827105323adc1a8804b1dda02bc775484d80c617642268ed9068620648f88f3503420e9429f807905b23b0c1c780dd10b110fe29880cd00c6009421f884d04d63b8476391f104c641a429c8f45053221441528f3a909b018c161894304d63b8221fc5310d5a1a9c2ce84c3017a005c426843f04e2360424f885510e20d0c0d0881890e306e403192451da63b6c074807b243921560668063004a0a844a18ecd1da60a641518ed0909b018c7708f631e3617441a191f120d214e442688710416245221fc695087e09c40668063004a3b4c79f8f111d7e41a44268299119d10fe35686a10d4e018c07482d312b210fc76c8ec31e2a3cd40219256887f032c031802307f621341d583a7103206147668eb51d9607ac0258075028a10fa426c851239a14e42e7884d0826215245cc06b0422051c033806500c63c847748ecf1e4614c4225844d1e4e3cac2cc859b117247c4834826b0a72250c138885112b23c7a45cc06300ce34ec36e86ae9033008c00b81368fbb0ab4046473b8b524572035c21100ca113c8fb873b089e0844032806b02c63f6a035c8b90b3620642b8859300d61154227808f0422051c3ee853124b648b23eec48909860194833806500ce410447f8023002e1abc1a19069026e250c138819d1f2e413481a807505a61f7245cc453089e0844032922090b30d446be481988a6113c10880652496487a39dc453089e0844032921e89bb1154250c1631fc108460138017042210b42938147019e02f403284a10e76114c27484dd1fb91cee2508017004e0844031842d0a4e051c0328ec909bb14c448d44a1802e009c108842d0a3a019429b423785a6176c40c91d28423128403280270046005c11b8527086204f41a284dd0b961a542a282110cbe14da108c2370a4e008c00b84a123e204f41a28027086213742e5869525e61cec36586c304e2206c10880cd004a0a7c16288b910b1084622984a1046e008c2938017027a0d140138431028e13742e5869525e609c48da83310b6a130c033806501c606e403581632086413c81e82d303d648fc399821089bb149c32e91cd0e761a4c2a24237828e128426e82371e52258c0b185310386164c26180cf019a019c0318edd1d9e498c770849b094e176476d8eb50f9a03743c692370e8648fc2c782e10d62190477149638942137420685f10d2a3f3c22f87791002258a7e7c4a1028e13740b18f2980c612240328ec91fba11542538fe11ee606e479482711fa93ca603280631d92036c01c84551fc2019c7e88f290dc709ac7e7423789ba051c03282370a62460c7ee423789ba051c26184a100ce01943718455227a460c7ee9005038648447c384a3204e0ffc138900d00f60b4c072923f00d648dc8158449001e08dc3685211a30612249099210a42f0fac1f4521381b600e403390051e52484a89ec0cf017a485a371c063019e02f491d44dd828e130c250806308a611447709249084613742c9913c89bb018c931924500ca3b240e1848909ba03b492044dd8dc61372931c07500f63ad42518edaa493114c031814700ca3b242988027002e10c4924925b927214e448d52498b2a051a91ac1eb0475258e3478962a3df0a2488251cd80ca23163318536894320ac25088c500c61b648c191b58b36496a743c54f1fd5231629380651fae018c0b18ed48943018c25085270fef3b542299014894346d400b84a100c601940118453118a3b543fb8e870b3a1a9c348813d0a8a471c1a34e8780c61b6492d86910a91128625080630db2148c352925b1da9128601380170a4610b42b58e87094215e425286ad028e0194011845308aa405482a90d520e6436c09f85310a9e1fdc1a3890f238f199c29b50698046005c1d383ab026d3d0e16c91c6901b20346254f338ae210b2794c2d303d60ab47944943817a005c4a14f29838a023421d86f90e8208f278cc043038925660668063004a0a8414c89591d760a8c75e4ec58cf225a68e1917892b30a941568f0e919f0aa479748b9819a) (ReplayFast.packedGroup 6 0x495626484eca497062419b83191679492689b827a9ddf0e8c7774b418d1e1fec8c98189066e0c645a05245825600d2920cf45222946568ca868ea47b4a1426484b0a477076c4e44d398aea109469c522d8ed233963398ce4a4470e8c6c75221820e04da90fcc7b0c2e31d2773cee71a45484e36086bea4230ae415a8276a403320468f85f51a3147c60698154a39b00bc018829f01aa4a12821c0d101a6410a8e0c1c907a946fe0b48ce6a36b00c400f813ca35f189467651838c2e3462898c673226137263358dc8a2e7141c01a5131824a44c28b4c67f076a1ada8abc4092509454e36286baa27b169433a923ca0d30ecc625917112ad413e0c491951895413610181f50b95410e14f8033250941060e3810d030d40f634690358ff6464c3ce8d30a057194428b4fdd840e4a2c3474fdb8a123f4608285369d8f1814763473b8bfe1cea752c30d1d4931e63128c789f9f18946824f978c4a32ea7a2c62516493cee90a87fa9e6b1424334451589ea33248b985149e6714240a885369823185c6084c2f8c2e30ba794c12322611b9e373851a9b1f19ac6c741ff99ce07fc9344f1f8b4a189430a4efd87662f4277ac41322ad3bbe18682cc9dd318042e54ee78c2e345a772c05f09613b8e92a910a9db3403c80d86b3202d3b3611185ce90cb005c4324ec78446174275cc2230b953a9611182cc9d0737746234df18c2e334a6f4c0c1017e0a7c01781849bcf07746264ddf9b5628aa6eec6171879372e18782cc9b57185c5104da58c2e340a6c0c6171425358630b8cb69a8f2c943128b2c9a63462428b4d218ffa1c82650cb210c2e2c9a63bc0e71b9531ce2b98d4682ef0b540bb4bdf8cfe3692466c22511992ce60de8b388fc3037c3f04bd9899a379a012c0e900490d76073835c92ab070c5ef43bf85b60efa0b8c0e702e11f7602187dc882b115420a48ef8cde454a2f9c5f311dd03860708954971301045ec47d985b61f623eac0eb0fa91f4e07487d28f9f12f43e74871808221c2269c57909a5256e0e5895a957b0ed48bf4963821a2e2249cc3871ac11f0e06d87c290b301dc03d8de900f2377c9578ddd263a37c432e885892371a6c0c58031152a034c94281c900e1206603188190e1120ce362883291c70e9c75248dd8d821af2467d30d090213fc20085289133176c36f485d80ee01e467348598bb617bc4a74855a2d20cda428c605071a1c42419c3c50d7920ae3d0800d0881207e33285ea9037199c1ba40a981e602a2157c2a3055d1e6e266873385e218fa36fc8dd0dbd1c6602d813e8df31ba4688861d19411ba630c86171935194e34086770cfa348231ecc7711c631ca31dc1eb05be08ea026c0ef009914be0279134886f159c1e9c4ff0abd0c8633487f3046f16c401a41f18ce646bc35a41d583f61c620cfc6bb07a90656086920a829b0e9c8e0410183960f5a067c1f30499033631d80d50c7902f602991368097176c74140178096059400b40278af206ba00bc06312c6019400b91831dee075449c4025832e233a00bc04b02ca0094032806312c6175c0258d311df206e421f80171236009c75b40178986019403180bd002e0f4c6c0819f1de6122424f8ee507f63bd407f81910a9e11bc3cd8178804f019403189630bae0094698882b087e3be40dc84c30b32164c02580cb0046010406e8197004e3bec2268ef3019a0a841d583a717b2207c0c286f50a3a14fc77282931bb206542a78ef4819b018c4b1806500ce3ba42ec84c31a62175c41580cd017a033c7738d9f1dda485c18a40cf80c6258c03280671dd21764261882b04c63bb41a182d322de14bc29682911afa0c840f886530e5a1ba40f383dd06b1009e031806500ce3ba41388eed05a62af493888cf04d63b9a012c06512c6018c75c8ef71056175c42a814d10b2226434a804b04e23bb407680671dd20b4c25b80cb004609ac77381eb019e1abc0128027228a0eac1d38185103e0e3c772853906a206440d98d7d087a20ca013c9631d7221540a6885900ca018c2eb8ef708a220ac44c8695009609c477680671dd209ac77381eb019e1abc012804701da0b4c25b8027002e08dc75b82ad10ba04044288dab0a72122421887dd0b6a0aee37c8733041d08de01280bd00ca018c00b819f014e3b9425180ff1dea0ffc0d991be804b03340328063004a01e403a8eeb05763ada067c0ed096e018c03280671dd21b0c77c81b9019e174c40d916e819f018c03280671dd2033c0668643046e3bf2080c2d3087a10dc33b916f047a1a2439b87f90da61ed408081b90a653ae6032804b0232114c8e7485580ca2154227845320c5359e2ba85289a5b196429b4bf788963daa4b1c15f0095256627a85148dd71bac35a42bb85760a624a1c73704751b96372868e917309c445c491b80ee01d403c80cd0196018c011802512363ae475e82990756061248dc07700f602f40318017033e360424f8f06922b19b48a2490f85ae1e82415c04b023220aa1e9c0cf017a0f4a47fc6050a81233e15680889173098c2e541d58b260752447d2710111067e0658023033e061221fc599087d07562ca81d490e3065c06e808a90b3009c00b856f1e6521368ae806b8cc614a2025c0cf017a012c276806a8687176416980e912321124006801322dd08462a48547028f15d427e852880d701ac1088063028e)))) (q (q (ReplayFast.packedGroup 6 0x336a9d6c23127594ef61d481af035604a49de4581864a36f2273d1ed09cd02c637e80b10b014f1e15183dea78b10842808528a77b01fc01a50ad8d4e06ba745d0ad1d1641f29b8c0832779292e1da83b31495499637e807124ca18ca566c3b1159906060c09370a53f1abc94f81aaa787071c0ab53c180be4572058ca9101620a9437740e1808a03829dfc1c92349206640c81ab035e01fc54581072486017403893bd880200d29ddc4850b5610042e753b985de0a7a932ca9124c92a2e019802f0d36469454580d3276f4ad40384407880e11fa9dac5290a72199c281910903e64ca61ba83710396055a860c66d218219b479a93288a9b1d9c3f7854d07314eb61d493ac97f719fc6af4b9997f60ec45cc50c1864a19a27a0cf41089e43029d9c50d0ada4dec2af8481030244fa9d8c17f0abd4eb6891939f275931f663e861918ad2d6e9cc8668968b2d145ad53af85ce17a29d6c12906912cce1d98b32a7570dd49d4c1110cd14e9e06080bf07a94e968fe90fea747172c33285ab0b5a0d349d0c12900694e7e193832900694e5e1d48421272d4e6619593988feb01643fa539d8a6a19a2322c0c1018619129cdc50526f54e661968034a22719cc88946eb8ce61baa9cbc13327254e567a7816320ad2d6e5d683b716b54e4e7d1834d064e00d29c8c133069d4e3e284832d0cd14e360508e84966f0ecc1da8b36a7170cbc3344a9f83d62a7a5a5cb9d076e2d2a5a2c3b507662d129c4c1530a6d4e1e64084d5194d4e163b08812a70715cc6e453818212042c334537f865a0dc29bec579095d4dee2b6855ca6f30c6c18c8b3aa6ef39546255375820e06aa9b9c095035531ce06b809518e54dc6286855e99b719d466d536f95820edc567536d875602849b5c22305954da62858480a6a700a49a94ef3a0c6114c77953678ce619dc67053658ce619e45cb5363818202fc1eb4c77891631da9b0c4cd24994d7e13f8dd704f14d762fa8d1c8a6719f4299535ba60a1a229acc6cb1ab54d5e9a48346a6ab0ed41ef5353803204f497d535184aa0dd29a7c38907e12a0e27a8a82a62f138c27080d6a3f319a411bc5af046d1ed62d893168a671ed488784f90b0614cc35c814323f14d3620e8528a69719f40a58abd0f5b1eb42994ce592c233944095349842a089401a53478a0e36f29a2c61b1875344e556861b1a254a3e94784d89567187c30b8ab28eff1dfc37a53438c3e2ad630b8ab4a52b19e494a53419c821462651cca31a014cee1bf933aa67f0274013524d810649327e7cfcf1a194cf618c8125066d3aa61c68ea8a67704cc1a452d5a5aa186c30b8aaaa67315f42bf8cc6a66f2af48be8aa8958b19f433f8ac4a66b104c4ac5333803a00bc09e5331899a2274942450f8066143a954c1190a351ec627c857b0f624aa2721c1251c854cbe0d481ab265b015409e532b824a4a1a889d1130d194ca62839122a64f0bc436286bca64b04440ac52dba5b6154a990c12f04620d3298fc0590359458e27c857b22c54c6e3029102a4e704949395319824a392a98bc2450bd52d9e2d485cc94fb29f4310861914a529f65b3861b149d290e53e8a42a62b0074019842ca62732f430d8a88a61715e400f809d084e48f2984d28509594c1633986790cea2e32981c15706ed4c062d682170b9d4bfe9868b17899a4b62586c5eb0bce09243204b0396062c5c2bd8b0c960715fc2be8b029a2b34541f852fd89fa495a97dc07f00fa06b2102c5ad040947c698691f10a6d48f691e84aea5f3100424052f58ce6399a978c2510d2d4bbe211886d90da186430d8a7ea5db33e430d8a9a95e3348c30d8ab895032a0457852eb8c362952974c24b0b5218042f4518b89e219448c552e7a5c63422972c58309ad47968b483b523c9462e8c58528a5c7186c55252e18c061a5a754c6031d514b7e30287108f631efc3d89162a5bb100424252db8f621efa96cc6c10d754b5e68885f918f54b56688861f156546568ca833aa5a717c48ae52d182aa14da966d0f5089e3daa93ec7fb232649f4966861f259f398452952cd9cc22e0a535c61f14d54b2e2d88668a58f015407880a2a58315d496052c5a26e0a02960c09d084a12c295fc3191ccd215618c812110aa066295ec05d085d4ade2d682170b953cee34682071e754ac612285b10409367e0748d9e96cb18645b252ad8ad213fc955c05f254f016c2944a8389f22a0a277c4ef1895466e2bc919aa537049428b529980be10c294bc61b14791ad6312867b0d694a5618c87ef23214a4e0928c92a523195c2f352898a623e22943ce430a354a0e3a5878ea50315fc35a4d4386321a0c3704cb58ba2172c2138d42950b2a14940861f19694a0630d8a85950a185c543527b8c2e49ea93ec9810c3e287a92cd259221549ee30f8980a4eb185c30d897ca4e7390c8c04ca38c362a8264cc3850d2d2aa618c8334913b101c44e4a818c32186c5404a7d8c36186451c4a7b94f62aa430f861d14f92aa6554862119312bc655a8621194529ee30c86170c3629ea521ca430c422bc2936c1271925499e02b80a49907186430b8c82a07b0bec1624c939c8a40f2648cc911a0218746494c918c32185c6485263881216ca8c4c4c909012c7e8c4851895df2bbc58f861d15e12bbe30c861715dd376e3128ddaa4b7088c162525986324a2a92bc6990cd1) (q (ReplayFast.packedGroup 6 0x3bc43718eea81ff14e4365856f0b3a147400180dd29060c0c020859307b616e429f80750cde4f0c6ec81e90366079c394872723ce49c407f83ed0116022414382850f410a1e23184c31ecd0a1615087b9059e0a1c1428f390a9e3cda142cded053107a606e94830a724f0c00185b9008202149ea830300ea0f6c2c98f0b1e023c1c0dc83ff03ce1cac394872724e2379404482cf05421f3436b81e9050a0a6477f47cda78603f408d8159241644ac1bd8f0313120ee44ce45b982ca000e365856f0006167221bc4532059000e29c8003036606e45d893c31fe9000e06e9483060602149ea8003086e00e41ed859303ce222c39544378a723b7c29f851d13aa14c476493c31d9610dc6ec8c5713ad000e26880dd290602149ea853906060f6c206856f0b26000c9e1853f0a3a2ec40f385b90e561c9c7648edf246e1f1c26185310b1e28142c486730a961a3489288011db61de43e685f708bd16e622a80392786037403a83db03ce1ca4393927101120a840b18fdf098628dc3d08fd918a63f82001c3db01ba0c0c2c9866f290614e42dc81b303ce1ca4938930f23ce2b2421b8edf224a130c76d83ff0a9e11d40bc80030c360222564c3db01ba0c0c2c9866f290614e456485b898af153c76d4ac98366079c394927100722b22629c2d505be0b6c6298271200207548034c5382d6096c80145b98b72037403a83db0b263b2c01c84551fee3fd40dc84c303ce1ca439392710f4202241508fcd18a63fb416f82db1fca07547f34c5380ca072ca31815706ce0dbc1b683c10052006c01893ab262e17042174bb1837206d47ef4ae98a6240ba51bc1c9152a15741f0c49b18ad0c0ea4685270a72520c181818f032629d40cb866f07c252120c3c54b030d0f861f0843e8dc737b438b43038a4e0c0c0cb8193290614e4a4244dd899213a2181d483031e064c53a856f0cde485c36585390b26520c51b852715d24f0c0c7819707b60fcc1d186e318a606dc06e807509ba3b2476f8ed309860b543d08bb10e92075476882a50605314e76b8455203d1b8e29c93c30a4e164c12f86e31dae23ce0b18fd88dc73f5437184c311e63b7a371c2d5036e037403a8bb1077a1b8a5d8c1b705221d0c0b18edf1d9e14c41a985890da2152c9594ae98326065c04283db1fea3b2c70081b9098611547fb8ae904e23fa41de826b1fc52ba616a82711fd129d648d84ce946f149c0cb94830d9615bc33785390b7214fc8a28d5b146e108c90f4a5b8c2e31ea51bc19718a629d451b8bb128822ba251bc08714b6510451b4c5398a6021c538548f817e034c2744c5789924be253aca75010e315aa46c6cb2835522e0c2948180365202a44c31f0731521e522818914c5521627393c31fd53f567ea8eed1da53f367e681631d95520e365856f017a03dc2ce428b83da0a8c1455481806210baa3fc03300620cbc3f9547d82be3dfa8e2c07905a20a8c8e24755893613a237fc7550dfd272e50a81e3139551ee2d485ff0b954f0e08693c2a8f3013c8a65477809e04f2a3ac15b02b202fca39c01b226d110e48c844328e30034a37c01323a5270e2bf81e303b6270aa36d46d1872076c4e9546d83c6076450d46318c3618c2a35c4c70976165a774c5a91dd151a614d8276a8cf159c2af5465820a0562a31c1cb02b5475e09291d6a8c315a46c34f3b9e761742a2fc05f046551761c5822728ba0d1c3538696a8bb19942e5545b8246146aa2cc5af0bd5515e0998db08f6f1edc35c45818ce21602a2ac58902f2479c3e4533b864a4cea2c3c5870521514e1e1816aa89b0e84a2654518742089ca26544f86f64632a26c37b156d512e02f937089d7127c2754e278cfe389c8bf5449897a0ffc22040ff81fe06cc0bc4fd582ca058c7ea43d38ad20f4aa23c6c5288b0e943378b4ea887039403654418cee4972a1fc67d1c4e2582a1ec169285d50ee1d8942e847308e42ee54398bb643223f1c4c503d61f8aa1bc6870a8d50d63b3942ea867049c8bc543186324ff2a17c31b073150b62b68d8ea857113c87b54298cca0dd2a13c31b0dc150962ed8f20a8470c7c1d88356a84301ac2e7541f85e250766f6829e9d4b0e8c7524025808200921dfc1bd077d4df6050937ca6430ea499054138d9645423eec0df0fb92e2606e8b88a4671b04a094deb8ace361a0c0c56d03010636146818c847f176c6f59233047d1f8e2ed87e300950c26188830901ad506e2b7859ca8331b0ca0bc5670b39390e8c0831b1c85505602e91550271504e35d941185ee1afaa07c223245d50360279136a817087c1664d91874e3642a04c6390d792f2e5e586bca80f049c0c45405874e1abaa01c05d0859464633b9190a8031b0c34c86aea7ff0c6c9fec1211ccd4fee23c855ca7f31b0c34c8d8ca7ef0f241e380d6a7eb348c30c8ca4a7e70b341658309053d4fc62be917ea7df016402e81a4a7db01fc9f5c07d03554fa603e8083095d4f9e03f80830ac54f960a88374a7c70dcc1288378a7c3108c8ae53df849617aa9eec5ab084245729edd3710ac505de06f8176a7b317442e585ab08593bb60b2815f1dd94f5e3328372a7ab0e945e6539788524e5a9e9c4ff0a0646929e8c5ad0436172a826d04d053d4f3e0d781ab020e37329e6c05d02794f2e19691a497332e6462853c98a0e102a66dc07f234a032c01a46538ca6) (ReplayFast.packedGroup 6 0x18c616b80ed0c6a0c042ea84b70ea21f94318475185ae03b431a83010baa11443d4861f0bf518d62ea845105ae03b425b874d0e921d4491b87950ee6111c31a84df0afe3e225f9c25f1efd2f4e0868ba59eea06fc7c44b998366258c7ba4b8d84ea3dfa5a9c5db07f613142244b3f9a9650ba537c3ab0e2d29961d58095035d0aee15d8e808f9b1f345f983b1171929665c38c3f07622fb252bca5716a60edc5d24a57876a0ecc59e4a4d8f9a0ed41d98b3e9497292c5268a59076e29ba525ca4b14ae0ec45324b75819e0a025a2cb4517312db65a883b7174528ee51d82a905463e4a51dcf8f054a40e24baca3b12ea04944b74a3b8242048c51d4b3b8ada4ec2599d1f71e9127c66e99022933b267481384911f0d267624a848b1f09262675885db1c5d25b602c866d0cde25b209fc05d027d25b62008ed092cf072408b49518bb21754719494d9e7219a2491c9f1024a2652479c1250246267246cc3b3076a2cea469c0f72819232e1da8b32917b2db45e483b1182d22de5e98b7507623082456c45308963d8a450c01d006610c244fc4551ed521f6099887c8fd7251c3f58e2c912b092c13f47eb91ce1fac2f885f7281e254243ec3a90aee4bea43cc2271dd1145e27a81230a2d21ae88591712209021e1448086904701f40408e02810f020c03e808100fe021c7da8f9f08ce05bc45b42f990f2208c435887d08ce020c03e807f05f222540cb8fa6912b020c03e807f05f23fc2449c57508464fa2446c5732801008671f802100fa00b40148019005604e409e856d27792226041807d0959221e35286a727d921d603e80810d4e0b2a431c2a9054a3fea3bbc0390eee1caa423c6650bcd1fae3f5807d0102380c71647eb913e1fac4b3482982c64142413c161201d1fae3f580c50052221c0aa88271c56031c00c807f079e20a409b88632426211c44481612065211e0ec884690c7020c03e807300fe26247ba8ff11fda036c01c82db036e115425e93069053031c71580c5110e0f3c3f5802902aa209c03e801900fe069408c813d1c7e484c29d88751186228449183b1029640ca3f5c0c50052221c0aa88271c5601a403e801900fe20a40d281190fd604f2414c8630052006403f8137105204847e6488987660ed44444887904e17c4715808300fe32641c2894d0d4a1b1c360856111a601fc49888bd12da24f42be83b320ed209e2f88e2b018e031403e8029003201fc4138ae1034a1a9c08c813d19320f3c71f92130a761fac43a88a1110e248c461831f07620624342814b1c2921d643a80c50052055444488ad11660ed47924875818a00a40aa83b310ea2254449858302c6417a43ac3b3111a21e47928874911b19fc0c4875302c61d746af47eb818e03141e7921310c6223445288d9063606243f5867f076e0d6429d814b1195231e06380c5079d209e0b28019005204dc41385f11cb611540ec88c6904f006401481370be2396c47988269cb703140149203071a05548f648f3818e03140148e5b02aa0f3c4794e5b81020e144a690090726403a479c989072623ca4c4c08102c63f4a4a9ce5b1fc5253606380c50e220f5244fce63113e17c44a6920312cd25364a3889f0be2259c06380bb00fa020464c86a726d60c5244fc9470be2227c2d48eb91c59235606380bb0629227e05d80c7113e398c7158314913f251c731889f0192031c062807d01023a9411182cb0c7e1a9c1e786bd129a254244fc07d010217c47168ea5044609bc16586a70d2e031c06283cf0056093444f88d51182254c1d889889cc7251c7318e2c9d773af47888ebb05463afa788c2a505523c424a6c5d912993c960a5858320bd398e03e80811cc53c767bb85bb1f05253606380c90c86031c015824d01063c940408f1d1e5a17544a64f1d9e3a184c7964fa58a4e10c2715c07d010238b41d18e2a9f43092c7cec5eb1ecf19941b84f2fa35a50ba787c2c725a93af675e8f0f055a3cba4a5c95f0c2e252a79cc03300620cba035c575084601ac6a74f378a161572785c2cb1e0f03c4052431d8b5a086c6a7411d863a047419b4f039aba114c7534eff8cda19ac12586069dfb17bc30349058cd619bc2a2464f8fae241432785be9ddb49ac2f44eeb8cf2470c55444dd893e03cc26e4edf83d63b6e169823c9da735741358d449da3128c2194ecf894e323a765c24d04ed266e4fb812513353b261d8910507be0a0c81e4b4f8cde0eac5a74e0186d619a26ecc3cd02ad356e9c0803498af046442b492f803a24ba629c6a1058a49920f3c59503cd2ec607282d105211f9e1ee82d50fcd135e2be84d68f5b19f43d686b8974f1ab41644b55876e0c7c1cb4ac9820e042c2af4a378aee14a24ebc37d156d0aee0cb82ba93ab065c0c88f9c9313176484948998ce20d24350866891171ed4a2c80348f9b31145d383b716a91ee626288988e57036c03647298d7e0332371c2f1053d16e61c0824b04f1118e36293f70d7d0fb660f8efd19c10fa60c881971f490c0e1818f78868b064c7f7430383263f9215dc1911f410a1e02182ad05761f72142c3a1068a0fda001c527000507a6017813682f34e0409b40ff820605e2020c3a50355000e28e800301ba520c18180410b260f6c0af85b900ea1b2c2b7866f01fe3be427381b90986079c394872724e21e8404482a10bae0fa477682d5054a))) (q (ReplayFast.packedGroup 6 0xbdc7c082f11ef60e4c1758f7d01d22f4c06a807705ba03f401887370e82479c7f3923e82fb05f439b8111060a3df41738f7905ca3dec0f7804a82fb04347ba8111060a3df41748f8105ca3dec1c982e71ef207bc5e980d505ba03f4018922923ce0a540be86131fc90c162328f79021a3dd408882f31f0203a45e9807705ba13145d4874f07ba03a4182446581d23e242638bd3021a3dd403b82dd247e48dc5d491d50012176c0258d7d00260d44224852b02b50d762a5928482230d747c28465021a04440188fcc86bb1e347c680290046002423280d701b20d747bc810d1eea0b7401784c10bb606cc3dc8f2c8f1b00a4011800908ca035c06c835d1ef204347ba811105ba00c40178f89037e3f347c284bf053e3dec3dc84758ba618fa232c35d1ef23fa43c68f7b096604347ba807705ba3fbc7c684cd1f123e140df854f07fe11b4232860f08e93fbe259810d1eea0b747c485db037e1ee27f4c35d021a04440758c211f0e13242b28fe91fdb038c75a4fe99eea03ac7c384c91f0a3e242a78f8d034a03a47be8fe904e617b27f4cf790bb6075c5054fe782fa12f47f2c54b1fc74a147c24fcda50a12042b5855e9843008c014800901b203ac06b84cb1f0d1e66a37844886bb1f3c6b18d650222043c017824d0bca3e340868f7505ba0d741208eb5184200bc07580e51f0e3df4264825b1f0a3e247c5854f0f323cb614f8f7a984309046108eb486bb358c6b28111021e00bc12685e51f1a008c014800901ae3cb475a835d01ee3e1a796c0290046002406b80d90222043c017824d021a3dd416e8c219ac635942f28f8d098a174c03b86690bc23e2c22a8b9924712f667c380f71d010b765ec82dd1f1a0b5c6db42dd97b20b3c07e802f05ba132c2668f871f123e14796824d06a2396c6108f730a6247cc8a19448984300bc5ec82cf1e5a09346b28d6302220dbc7c0941f1841396e2298e5b1d693cb616e86370ba613347c28f8917b20b3c07e802f00120a7c7bd82db1f020f644ad835112aa3dca16ecbd9059e008c014802f0012035c14f8f7b0c7e0b7479645e58bca19a25eccf7905b23dec167878d805e0a7a0cac2cf097200240ca83671eea056c295845317b23e142a794490f1a1d0c2c886b107b12f66905803100120d9c0ad81951f9a3df45ec8f8d05c2095c7bc4fcd85ae2f647c64f8f83723e3a788cf111d013c760e18f8886030b8429885db060138ce35d86a50d4e06bc0c24c2185b63dea38fc4bb05c648fa31dc2eb24ed083e1ee91c480133f347bc80091ee6072c7c082df041e3e1c075863b1d6a114c25b86df0bb63e341078f8700123dcc07584b7038e3dd403b81b11f9a3de40e58f8105be1e843d18f890b2a18ec75a845309b21224148874301a603442e986430d6216342a5854f1f0a4c1c38f803f1f0518ee7e68f79041e3e1c0048f7301d612dc0e38f7500ee06c40e58f8105be48fc3a09237017e18ec89b835100a651d47c1852b0e93112c5144009a512002231dcfcd1ef202fc6eb863a8013083c7c380eb096e06c40b18eb500123e040e48f7500ee1d24610923f246e111c22887d38fa63e2a610cfcd1ef20b4c7be873182c61cc23a4c1631d6a3f343a48f788fa709d4a3e4009841e3e1c25b80eb02c63ad47e68f7905be00243a4c5d91c65083e1078f7d0e921cc66108eb4841f02fc7e68f7905a61f4c7c587491d6a034424391371bae3c7400e80371eee07ac2ec823d0e6e1cc410782a105460a647bd463b8c763dda3e9c7490f532e3475a47498f52058c7b980e3038e3dd403b8f891f9a3de416f8fe31f1606c47bf84c30f421d2413887d31ef93f8e0718e031f9a3de40d885d908aa110c16f87a89fc30ac47bd4fcd9f9a06c40b180e31ee63dfc0e581c704be094412b8f811eea3e247c58f771efa0b5403b803d08aa130c983430585ae0c127efc25f1ef13f662b785289fa714c42234fcd84823ad2740c1631d6936de48f8f7c97e72fcc7c5491f84ae3dfa3d4cf81039617ee0b18f7282bb072c0ae45a39f060fec2fd435d84b209847be86311f15090612e8f7e801709c47bf400983820d4c004923f0da21d04007824080130024005919e860309042d1891e85bb01e406c80c3017e030405d82dd1d6a03dc7888f871efa12dc16882a30f52487216ec5e31f16036401e845500da1bb437882dd0e9e3df416882a306010b7607c8f871d0203e47c380d9017e00f42e980791aca358c1ae852b1b6e0b6c16e8f811f1a17947e692891ee53f361b7815d1f6b043c9d44db782c61e847b981b3036e3dd47c0836f1b6d3e9e07c8e811f0d3e7e0b18f9382aa3dca70ac52b0a6238527c7c4b9225d0f961f28f7e9e5b3dfc1288f769e4b18d47bb4f1180c603d406b4ed1831e061275fc1b705aa1e8275ec07905b648fa740c4b91f1137063f98dc09cc73dfc1b48f729cb71144719cb8d1f15374e16984b701da030c2668f891f0a01ec0dc85950f421e8c6e9844b017a3e0a6e9c4b709b202f46e94e1582ba3dca701c4c31f1136e65a985db0f1e47548904d5f81ce01b261fcf7d184309bc7bf4a1181da137a3f2c5d904791f3e1b48f7e8bf717547c18f1d089a36e494185fa8f330ffc3e78799246e36e422684551f06121c75a47b980f228423d4c1b91f111d463a8879581da0b8422987b88ea33ad431ac2691efd) (q (ReplayFast.packedGroup 6 0xb7408840658bb60192088ce03000a3e1c00582411ef20b4c074828b052201962ec83011f19001e0028f87001609047bc82d3022a3ad407480070ba601947c683011c06110a032c00b04823de47b982d301d213149448290800f3dcc00582411ef20b4c07480071f1a176c2628291129e052c6be4007800a3e1c00582411ef2045475a83010bb2253c3ed8f88800b002c1208f7905a6045475a80e900121e540888453096e3e3436f85d3000e3dec04082f101ae01947b98f1d068648fc9838e950e8200140a5823a800f09047bc81151d6a002c3ca8f8d0222001c7c082f703de3c747b98a9900fe2e920f7c2411ef207bc03c84b7022a3ad4229800b05a603a40118009247e3a543a0852b0476052c176400784823de40f78079096e045475a845300160b4c07480230012001c91f8e950e8214ac11d835305db055c7b94007896e045475a8453001609047bc82d3004600240e08f7305da08ec39f91e90dda510c00381570a56235a176c1c11ee60d445cc4241822a3ad4011800908ca3e7a005c00b1ef902de176914509d9019e2298d5e8017002c14a85d9022a3ad4120806500ce3dcc0718f7908aa3dfc1318f7703d600f403686ed23b247a411e80b7108d090614a82411f1a045475a82e11fda1314221c4550dbd09063f581151d6a00240dd82eb1f0e035c07584cd1f0a3a443c791d5184e00f47bb824f1ef23d0c7f04115987e04547c380f7171a3e2c3f58063001209042218f8d0996035c17a82f105ee3de47bd8f811e861d043a682af1e49110e08a8f87171a3e2c31a84870b45090607b8b8d1f161fac03180090bb217547bc8f8d05ea49da08ac241171a3e2c08a830585a612dc22885d914221e9c91b8741135d04562ca8f8882233de40888f7708da3e343ca86310229044616980eb0966008c00487511f1a13347c28f8900f60ffc72d81b908862ea43d0923f0bb2475437692371f16110470a8351060a0442236c2d3099a3e147c48e5b00f603ac2598dd31d6a00f40dc930688cb058c73143e581b201b21a1c79b00f63e12180cf7f1f163f7c7c5800b1efa3dfc13a8eb505a603a42fd84cb004600246b28d6302aa055c18083630a6a3dec71a8732860301e4011800902aa3e241a884c30372381a005c00b1f150bb6274857109d90b762958156838706e46f241bb81f218ea011ce0300463e2208ac7a91f1504461368eb480470c047bc802301d236da011c1bb1eea008c1768351005e0c047bc82f3049a358c6b28115022617941a18f7b00f2174c0888f7303860b7423692b91fa60f94a3e43439b5a454c5c842ed86023de401182f302223dcc0e1853105ba03f417686d100f24abc7bd42ed81d2308438d8f7d06863e32011c3011ef2008c014800908ca0bb406c80eb01d23e1c7be863b05ce3e3438d83438baa096c7c542ed9f0203f40888f7308ca47cc90683011ef2070c29882dd0da23af47bd82ed068511961808f7902223dcc0e1853105ba0d4448f8f7d1efe03a412e825107ca3ad47bb803d00da1bcc24193072572174c5b043e584be09747c584551d690d0e01780791e590c061808f7d02221cc47b9430182223dcc0e1853108ca3ad41a187d28523176c145c91928e211220ddc1111ee60b7403b81bb05223de41808f7d051603a42e98f890a62130c23692b90f310c061808f8d02223dcc014800905d6308478883011f1a04447b981bb00ee0b7425984cd099611b47c28f891f0e4ae41f2428b86023e340888f73037601dc16e8f7d01d2380c23692b9051613342658f851f123e1c1f2c3ff0a62396c220428b82223dcc00483011f1a3df41458f890a6200a401180d701d206ec16e80771c0611b43ba80310c8a1ac42c8854b0a9e3f8a145c0e906023e341488f7902223dcc0dd82dd01fa00c406a82f705e23e047bd835307260a2c7f3878c86030a447bc81111ee606ec16e85db098a0f941808f7d01d22f4c1a984c11f010c061f282911ef204447b982e505d23dec7c081ef06a60c047c443e585223de42ed81111ee600244aa8bd901d21c6c7be835307ca3e025ecc4c505223de42ed81111ee606ec03b82dd175211b48ea92b917a6012c009814b08912f4e26281111ee606ec16e8077052248247bc4955898a0a447bc85db02223dcc0dd807705ba0d446be871b82223dcc07e80230052002406c80eb01ae3e1c2648f8912aa3e12148c1111ee603f40118029005e002438d829101b203ac0748f871efa0b9c935863b049a13247c68f8906a2096c7c28f8b0baa2552148ce0302223dcc0dd807705ba0a447c68f7f04be09747c58eb50baa4bda148c07702223dcc0dd82dd0e36380c148914101fa00bc17a824d06a247cc7c448479fa63e2238dc71b17e51e360888f7300ee06ec07e82dd25121b4238dc16902223dcc0118029001217c438d82f50f1a12cc25b8bd901ad1e3608881690be21c6c17a8c210ba604447b981bb00ee0b747bf825d25ee3ad238dc8470bce198c08b4613879e454c1ec44c185d20bbc7be8f7b01d21ee2120c2411ef1120e16e870b1ef601e49834465822217ea182c06d000a08ea14ac91f1ef10a2e38d8741090505f61a9823a822304440be8f8d05ea3de414a82f11ef607bc16e82eb1efa08f42ec8f8b05ee3e047bf810d1eea0e4c074826b1eee0f741454295822205f47c6810d1eea) (ReplayFast.packedGroup 6 0x26aa603cc07081e2ffa222c41308892c66343854895bb48b481b49939632264c0ee8adca343185c5fa519f8ec20cdc8c8c15f17f530ce3028eb8985f30bc6194ad183ba2b428c2c1e3230707644da4bf397e6324a8bed1831a4945ce5c28617171d45c60e48808a287403c0af9050a283096c95782c6a25f0b7c16d908ea24344dc273417d85a607ac3a0817ca0ef1ab41d59076a183234c14d84b0939b273461981d9142d379e6858de7145d42be8ad855ca15b103422250838766467283fc1c9175d41de52c911aa08b28845908cb724da345a52ccbbb1b0d295e52b8a58a07b05a42af50398a0a51845dd8536a06f0ecca1750338cb61984333941c82bb043c0ae50278cca19843338ded255e1b8c2f45023974a158a804c113031540061db917e8bbb19ec2ee4dc385a6370a0bec2df02f93f4e2618fd29ff719f494048ad88a222b279bc47b1e6d2ec603c8bb09f2700bc7c94ff590fa2b827f8c6630bd505de0de81769fdf12f48d04fed81f21d323a4c4b70e910b761d382dc9fd303e45464fe78aea4d32058d1e301613f962b393fa8e5700e439544eb899213aa7f1c4cd2621194e343865298d715c46354fe18d8618da699c5691a653f7e302945c9f771a6432e85eb01993b3e0798ece9f6f15bc9da4faf8d320c827d3c3a927453e9619693aa9f3f0e8c9f9423f85c208fa7c9c01b2765206635088189f230f1c99346538ce6194a7c6c32b259531ae3658dbe98bb3174635857f18cd2dd65ba827e9f17016c8c247e585a61f921f3c0590802128c21743e387c60f9c3574f89826204ac11b49cd83b6078c4e64f7987623de27c3c42327ba457433185ad146e34e49224f858ec20d5a7c1c2690ba13e0658b863e9eff0e946134f7b82963dea7bec1f50dc53dee1db831f287d3de618f8e489eef19f41d9929d23c21ae27bac247049618fa7b9c57128013cb62d48d4e9e4b10349544f1d8232476a788c5a90bfe51ec97885ea9d6b19b488b4e958ae216723ccc2170f313a061d1830d24b5398e333832b030a4f6a72dcd1d0c4a348a414c8291e8d395682d81631ea538562b5847b083e12ba3a6c4cb09d91d063a0874d24a1381e0e5836f07e929ae30b8a6a8bbb169431285dc9bb30dc46ec83749c0716c414f4df58a4e2e426f2c07923552e3602e8fa494772e3451d8f909ba716a43344dcf8d3647226dbc23505f609e26b4c05d0a4e455409e433986360ce26b2c6052405358e81f81631e41357e13b8ab785e609321bfc37f156d34ae1d4933a8dff0c948604417808a105c37f808a99e739548c34cef9ece17a261fd3d30349309e18983f69843048409289c0980b49a419d8bf3824204944d84bd98c6a16cc8b3801d026d2f4e36483a1269d18de31b86ba974b15740c54b9987524e0a5c8c05d236a10c25c6c085147640dc156904496c302141528e8a969b0074017813895f300bc0199315196a10c257ac05d13e52a763018c989247248c091812115f1202640486be935f0ec41db8c04931f132423f48d7889e235a4aac4bf1b9d247e0d580550351235e5f79448908f042c8b9482b9a6a08b42e747db874e08b49c947d380aa02923e7c619194d1ee6338939f276e19a23d4cb371699002600487a90bf217dc68747a9a6ba345a3cccd350b991e5667991af19dd1e36554917d22d11dd61d3939f06991d562128d668ea31a9425847338742513402d944e8e630eac0d4471b8b5e179a31dc63b0ce633fa36fd44d274d1b461d38d688c7b0e9c10f89d686f70e84192944d06f64a341f7463b891e33a231ac031003e04da318c631024604944cc463193ea048457e45fb8be627ac0908af48be7048c092898e8bcb132424f930c822304447dd8faf05463eda2d1ca2f02422caa2c8d055202a05847a6458f8af63382260cce9267233fa241c66706e511b636583a507e111960e391ca85b30b643dc4445824e110e8cc851a86a70e9c19481291ad10d0e338940486031a6493f83d485e30ea469542ed8632475c8c842dd845604d41a64295806a442420e8a36852303cc05141a38d5a3a341a7810900aa068c0528575027109061118ee8832b04ec273414989464b7208ac3a507e5044608890af0552420a088c2ad054a41fa07dc6a5215902d60e481a4804703ac54e40138742513a004c63d0be631fa003c05926e100162518df48003001c00280d9022a3ad40118009016a14ac00980f91f0e00048ec80fb1f3e11947bf8f7906ce3e040db82df08a620aa07dc0051f4e004a032c5950b1d000600982950dda001400980f91f0e02d429581151d6a3e2425b81b900020b7c7bf81951f01004e7be81491ef20b4c05a852b04821bb48ec91e9022203ec032823d0026111207dc11501f60012088c2410dda3df40a48f7905a602d429581151d6a114c7c3806502223e22120cf7d02923de405a852b1f120b4c26181b90003001406c81151d6a0a2c0328f8708a600020a4c02300121f3c0aa40019d2a000403341118986476400280d9089200340dc87a0816b008c0048156801700fc22c8d5e800f3dcc08a8e80800b008c0048005016a001a002c023001200141a88f931e3a0442002c111000a3e1c08a8eb5001603a41208f7905a6019422183011f1a1b7c2278f83029208fc7c281ef89921d520a4c023001214ac0a482ec8223008c0048007800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a283bc0171fc2118a804c2071ddd3f3e14f86e305de1af27dac699244d36561c383a11b293e6e05082ca8a1f00bc2874f2f98aa187463a4f1981e20c5274ec01726ad361e2a28d871cb7258c88d4799802e1e620f6c043055207b4044925f0fb1390600b812f27413896082815691cb3ed40ab4017802e23926f2c44f214936c62b993588fc70fec3f14d89845a0b326b6c57126b1356e36583a507ed344e092925c986f30dc1a64ce382660bc43338a3699573d3c2ca8f4c991f04cc51b4c858ad235b2633c63f0d75319625b844088ff152c23f4c51911a152261bc6670a5130b610f82f098570c649394c25a1e217648514c2387624f1c8824435875610d260bc133075228dc60ac6670691303e02e931e915b22b4a158f6c981b095477e4c0785de40ca602cbb509aa2efa5ffd46324252136211857510992c0e2bc84b092a72c0c4a94bfd832606440004a1b940e27ec2c18a1a97e74abc1624b0fa5ae348a581c19703223e6a0bbc19302ed2b5e5818ad7161d2f560cb8fc2976f1a8c35583f6975f0a8c7d64bad82e60b320e1c59503851dc606283d48e7b13142234419a21214a21dfc7890e7a10620dec1bd077e0e4c3b891e702f52e8e34d8ba297571b0ca044ba38cd22e762868b9c974315cc3984b9d8a1600d25bcc6b328d9223e8b68a2a89bf223c3c444bb8976137a58ec60519312c162548c8e960307646264aff97d630f48cb8d1895cb50042a34827904e3d1a56dc3a71d392b667e78d08937b075454883708fff133424047f18e9230b45bc44b580ee1fc20e1c4b501d6070c3ff43b9817e034c27641d78772075c4de4ad7963a160c5824acf8afa15ec6324a618cde2982563d10b222245a2031c063009e356a560c36f156d2ad687185db21392ab655a8aac90c7218c0004a1583960552065cbaf2012032c2b58f37273d27b603c82d1247d276607c84ec938f396c69349c586fa36c24dfc6670a02140c9a482f08f7719942f44649a686344a2aac3ab145d1466103926887330f2ca04417382e60eac17c8a2f03b214620b9c51903c641dc0b983ab0a7614642aa8399140e32ac5ea8c67088a26fc67143998a76460c0ec83988a33155417c817320ee0eac1d186ad0c922e8c61189c7186e05bc29d8c0f280e049c27a87530eb21eec3918791199233ac28c8461010a10342578c068c9341dc1d183ab0aaa0be43248c2b138a2e8429d8c0d13b230942228bfc93b3192483b83a307560be4615853b181a2e844e28555137f42b4763464985f20e8c62683a30c9214ec609464987460eac3248554932707b46f24649a6321ecc3ad81250312076c4d6463b9c82392a1ccc9ed024a0ce217cc63b073215544c982f910ae17dc2fc86490746310a324c3a3048230f231dd07705f215544c989bf03ba06243a991ad0f7605cc92e86490c7605bc67385590c1e34224dfc55505f2264c0c4875b100a0e640b983ab03c6285434743998732078c1d183ab0732076c4df439982e60e8c5ff855513260c6c17c9077073227640b78ac093b305cc1d589d8958318ec73343998aaa0be44c981890ea646b418d8399075e40dc0b986a70d7e31c24dac7dd241e49424c9c3a317560eac0b9918490cb232c5db45558aaa05cc1d383a310ca076456d486583b6155217cc3a707560be4318455587560e9c4cc42f98d421ab41d183a7075641dc0b98119136a2b3c17c8b270c2e264a17cc86509fa14a49e2883d08522b0417c855495832b1c4c381dd1581155627e939911de34d42aa938915292b3e1d183ab159e0e9c4fc4ad5990a32f2568c5a90b9d28562fc85f71426090450a4acf83c60eac0b98121143126d61d183a707562b54567817315a2078c4da4ad187460e9c1d58ad5159e05cc0908ad0959f26b40908ace95ab0e8c1d383ab13ee27e64e7812115c527de1d8831f02be38924e8c07d058d270602682c693630e8c95291c29357186457948f391e627e40908b008c1b00a409b45fb83b227d22f9c619177d1616103922e8aab1994331851782a2045a26dc2230df10ee60eb84da872f084c110803483af26ac4e983b7134105ce83b83ab074e0a8429e853903ae0ee428b899902e6283c4cd89f7067226ea0b9c6730d1a1fec8c98c0502e62fcc4d841738ce61a34402877d0ff61d9c8c9831b0766062456e9083253a0e5c88985fb02e6077c2c282d703da15343068de48a2f07640eb43b983ae07641d583a713320e9c29e83ab0a7241dc1dc89f9136227dc318848f24b90ee62c983b9141e26cc31d85f324b90ee61dc8bf313750ee619c929313350ce68cc8e4a83af14e429e907707560e9c1d181d7067227044e8929313150ce629c86a707720ce49368c0d182e2e7409084938d7e0c6c0b78189075e48c21dcc53915b22b9c56b8acf09ea1afc0b78517075e1eac3dd91ad0ab20e6c3078b26867314e429e86a7185630544cd8c51175a392c35f816f0f560ebc79741d787460e9c1d58ad50542075c56c8ad715ca048c6c441d795aa2bfc6158c1513362eb40b784f50a2e1eac3d981cf03ae1eec8d687250eb615642aa942f19d60ce425f83b909263c6257fcad50ce6048492e8c9317392b564e289c113a244c44c5499b9336048c0908afe957f0ed41d98abe959b2b3456a51c39a7a0b1a8d7d059207616ec82951ab876252224d5c3b30762) (q (ReplayFast.packedGroup 6 0x4c5c6589113075e510460983b3178d51061c0846d027618c476c543f8a3250f62f894358496468a8b0c57322c150b630c8c54a2c31b2c8b0540f973a15724ebc22713ad4ba628c942d25d250d42fb8c7b15d618f4a075435964a18f49ed542d8a3250b428c92e90be2174420694350bee19d434687fb0f3a47ec62c5435a52632eaa16c22328574a4c989541f95e62c9c2338b14a81f186c53952e98cda17c42d4824b25d251647dd938f280d502611482170069501e3f585f11dd24adc1148034a80b13842ce53f78be217429f9c5ab0b5a33ca9edcd1b0c362ac29e9c7cf1a49393e2d48e4ea78f16a421492f4a77b2ecc3a653b5803610a49d9d399207b17c49ee866d0fd64574331865d20794ec622a84511db94eb60958a36a75734d48ae53a983b2272a9d1c51d0cd14e86082813700b64e629cfd26705914e663f585f10ba2172c9cbc4291a69265e4ba861b132d448e20f915c8dff448c2d586fe996b174420f8cb49a0f15ec6835393a2ce4e029b8c3cd0d7d45968b2801689e713cca134aa78c362a9a9b5d167271d2abe30f8617155d4da66f682c4a6bb159c35740a78036029a9abc4fd0a6d05e65ec8178923f247c0538040a69f141459d534d990a522c1e9534989fe15a481181070ac5461e8c38374a68b19bc34d84ff0cd14c460278528a5eb19bc8848b5a9437048450d519782e60b2a8c3c32506ce055c082834899e704d4679510d825a08da81ecf8b0a513f962fc8c8095db2bb42fc8b2298b7316c2fc8cb894d729ac8c34d138c2e32f2677c583232d233624793668a3314643dbc5f9243d160630b8cdc8a331a1c00485810a321edc34385390b7241123dbc5810a32233429c8b21196e04943db8d190ce61fbe6898bea8f6f123c92e8bea8b0333bc7f28581225634622c0cfe519a619dc3db8a210fd617c4125838117d64ffc590832526221fbc2c08cf09fcb1edc51081d9187933ce09680348b031a6c7f8858095ff2c8c9ff8bec8fdf160c27c837106ea0ebc0a187ac8f6f1a1c00487b719a619dc2f8824b119a2c8457f8cf109f244345f587fb06361fbc2cf85ea95ff14642f88a971fe20ebc5f5910d28ce1fec56ec16928691ede68c8cd30cee14643f585f1049623345908add074a0e0436583f107ee2fac1d783c107860c4c18d80d719e633c427c85830f6e167c9ef4add919a2c841258cd30a3215cc2f8910d0ff22bfc6788ff115b92bfe8878d190b062bfa56ecc3d1a322fac81e8adc99e715cc7f889c58aba3f94a09847d2311146668185b90a3123361d487eb0be227144eb824b28b2233228cc51919df1a1c004451984962c8428c85f1268a0e048958d1917d619cc18d8d1325ea33bc6798cb70232334c10384fd242e28da9a2c1e3187933be2bf86eb233a188c1d78ceea68704ac01a533b8256005a998c3b32225461e9a28a688a3314646d58a1e8a331a1c00485191a06077461e45b98c7a4b5228cc5f117d644ac68c918725aa1fec31e830d23262c8428c85b8a6230c940099311264f04141ba531f861a4b5298ccfa526514c5e2bf86eaa62344c4a2650838a0e47b270bc31f0296392470b875f0232420a62fcc5d0afa160c62f49bf90fa26fa97dc3ab25af02842bc81aaa35b0edc8d692d6a5ef052ca1f52d7a5ae5222978c14b0b06389a96bc16907a5441618694691ddd2f7e365811497370e1c56d4b49876e0c7c3398ac722161fec3fc880517be06e43b3875d0efa131c5aa8357253a03a416c49af8ae20d0a465c431080244e2432c865169221944d78b9a90cb21941d888cb16bd3186a40801694e33de48828a7105123182965c6c51b294ace39486bca55313f48f6422b8eaa00d210cc3a70a5230dc28185010456086401a528d860e0c3c06b5289a91e1672941c0c105ea4922940d48f10111ee633386651fce1d543dc52778aea19bc33493310a3a12aa7dfcf9520760aa4823448ba4ee3efc246848b1f793efe86584951f7d49de7e090d509224332939c699288d49ae71691d6a4cb4efc54b525fa34a01024a6c94d0901496e23b89d8a4a33c748bc4f81a5b248cc7c08d32a48b51fc2174bab87962eaa91cd16d06e93e6e1d58f9aa46303ec40480b50d7d48b60e5853684f309f49078278a42f09f413c8053241f03d489b520da78606a2904c9630351481e33193dea3f3454406b80f3179947de0e481a8a3e7034c31f4419969a0d3200bc01708312e8e00b8ba2973b005c5ce4f8b802e3e2a4dfc017137d0e5e00b83969f13005c7c44e63802e398a7c3c0171f0d1f6e00b87da8eeb005c3ba482b802e20aa57cc01715f1211e00b8846846f005c11b51ed802e47e23dcc0170f71478e00b9206800f005c0034dc1802e37028f0c017289506ee00b81ba852b005c14a4b5b802e2d6a69ac0171a69118e00b84629117005c4454309802e0c228ebc01727ed3e9e00b8fa6a397005c9b84fb7802e3eda8e4c0172779471600b93ac8dff005c37f51c3802e4e7a8ccc017272d461600b9316a307005c9c9516d802e4e62639c01718e544c600b93489f5f005c7d74cb5802e32d2190c0170641233600b88cca247005c89140d7802e035a01ac0170069442600b9108a237027c1655111a8ce4da42b050f18a0a2a5c59d880aa15b29cc30d8c7a9f6b1b047da50a5874a1a64a1650a396de1582841c767287a) (ReplayFast.packedGroup 6 0x41c020435b9a2232dc3748b20847b05d4968411b82361d740a58e4906b607ac16f823d0e6e1b4c2d384fb0dc1493e96a86f90cf23c7495f510b861a21b2671c6a7058908c630c8c0a843b04cc6718a37046208727d3cd111a1e3464720c625158d385e36191509a8f351c5934da9857e36a26cac6c514c21be26b0ce8303b2377a68fcd61197933ee646861919f12fce120886c97972f2c1f946138996184a576ca9719f61fb2529cc8b0c323372528c3191685293612086f893ab072c35f47cd97e609ea373ca4d0f990c0e4ea83028d1b19d434645f98cc64eb469a45f7825e089410a85f6825f0ea4594834f025e470a2fbc3a91c82470c1a444198832294430b8a528833186c30f8b8285db0c9c20c41e58d0e1fac2f881e50bf200242fb82ed0cf236549e88eb9225219942d5840d0da2046467986e718b117de0f28687001217e408b87eb0be217dc5c58aed27a23ae489486650b561034368910b023233cc3fd924f19752dc67d385cb0cca4c82346c6770cf22dc22fcc1e50be21a342fc921f1a3e088c96985d09a3f42b42fcc1e50bee17e4687868d0be22bb411185d10846216a346c1e51b2a1a34a258c5903ca487c11185f10ba2103470b89dd05da3b8c08c91db1a3d385e17683191c2d42be2b390aea33b4e7c162468d9b2a07942f885f90bee343c59282230ba210343464e17824e4a1a346c117171619e465d868d0ff61e748fd4d95a15a2bb62fb81e527b50bb608b8b5c83cb467412081e5243d087610e910883cb4674120919d05da07942fc8117170a365461e853919a6442c3fc875d1ef22faa4a2cb8522161fec3b39193128a0a845768d190d321b0c1a18b2117d6492c0c8943a9b2b045c5c2925d0ade0e8c365830d1b2a2c84a188a2117be0ebc29c8cd31c2e2faa92ec48f26c946b683f8a96a33b21b42f882ed25aa452e2d493e083cb079412085f103ca0bb47a1c5a927c221b2435c421064e33ca0f2c5f90ba6045c6888b851a064b54150919d187a07945f5428da3b61be20f2d10b100a1df43fc875d0cf20ec4435942307be0a347a181e5229546762fc8117170a19e4176919d1a324b2c59086c50d3250c45a78a20a33b17e408b8b8522161fe45f5910f076e4fc48d68cf0a20f4c7403850f18cde4aa2811c45108aa3d327f2c0f324cd2c3e33c943085db0bb41208b0e9cdf19b47b94e67a4ca05fc4044e4f9a1230d45bf8aa50fde2f8a64ec13b0001316e54b8c6b23ad2c3e587820705da045c8838b5fa4b24bac5c74b0f9c9e0bb2375c95916290be62b3902285db045c343921f0bf22c3c65b8b8505da30f488587fb100a1d9c3be92d50dd22c841d3821f16bd0bb6375921f0bf2045c5c28cb705f2334c96a92cb05d92bb61da8ac715da4672176c2ed16411fbe144886a85f31bac90f85f9022e4b5417c8cb7170a1fbc10f92cb22161fec40287670efa30f45c28b5f9d922faa3f7cb850cf21fbc59046e9863219e49368e67144204648ed86e88f6f1b0c87846eb993a1edc37592d5022e2e1410f910b0ff21d745af4aed8c562bb25afc117170a19cc2e985f117d60c7c1db911306ae188c11a87bb229e2d2461e4aeda21620143be8ac7098e4d540dc92248dd71bac62d8aed16be045c36f8b8696bf045c2fc8b5f0dbf19e436f46eb8ce6045c3db86ea993b3f9468c4c69881e3272375cb21170a32dc36fc3191cdd1466129826906e9045e9e386df0d3214642f88c690482088c75c85d12732198c33284230dd615bc3619371274242bc5a78a9524ba149c08b4c698dbe4cc437593a3078a31a29d1c6df0dd61b0ca1f92b298d314649e38c690dbe15bc10b87eb0452442434c866d0be24f74a00940922da0eb409585c50a514cc628c93c71c9e31a436f85f10dd64e841e283af266215bca25866d0fd64adc2e585d1273250049da91090cca49741d6812b022e05a434687fb0ece50bc5f885f717691bae37594368b8b19b42e293a2a15f198c85787eca7ef0eac69753c78dd64ece3438544a7431b0c959536781860c52998c48f0dbd4ba69c08138a07b015c02d81ae8dd7146436f869925d240f43758c69289540f627e866d0fd616a481e531793562c9a426c28106ca09ea375c5190dd64ba442692d38846347e68f885b90b6346a426c51925d20cc4969822310da051c42693a126ad4b4e9fb8518a4bb0d9c1b79216a07b3e349698421278d1bae28c866d0dbe1a642d4938f0be2092ca2c94068dbf1bac36f85190be231a4a1a944a9e772b4c596933115c531a61be82271aae149c11393f68dd71b7c28c86eb084631a468fc5f7288131a637586df287e346ca1e85188dd7347c36f85191e7617dc63d8c631902189498b86eb18da160c2b78c69190a2b249d94f3b9a3e4d9ca1f86df0a3217c468d8f3b144e216c426c5770be221342e8812b2079347e36f85191a3e17dc33a8c7b24ba108ca165441a85a31ea92ec6df09fa14642f88f3b13ba28dc08c925d1769347ea1f86df0a32346ca1e943f1a3e19cc36f84fd0a3217c479d8a27146e046492e8bf09e77048479d543d8846216a36fc5190be250f41be832528a2089c31e8d571652172c894805d027204149eb83750dbe091c18a92c4a87b1464a20943d28972c942fb8aeaa88f186c5225443981618845365441a52650fc066833125d2330465e8f971952))) (q (ReplayFast.packedGroup 6 0x27fc4a781e50d121fe466c9141164927fe10e8617154d265608d8585132a4f6a10ec2270439046e08d8c01023610642c2868d03ca1a241d588050efa1fec3b3921f04463b245da49e5929e27fc56f411b8236279421e8c1e93cb161434681e50d12106408d898113ca2b8c3fc894f13ff450460d49e5843e08746ee4981983a10f4620411b823607942c2868d0d121fe43ae8419130227942bb868d03ca1a24500843d0b4a2c2430b89ff0846334a500c1e50d121fe43ae8a531ef217ca08dca010b0a253c0f2868d0d121fe43ae84191302279459287fb23261fe4554811b22f128062c28cd893cb087c10e861713ca10f466949e597ce333a4edc2c5059a1c2ca3449818832161434681e50d121fec8c98981164e45e408c91db10b6265621e8cdc930321f40998c2d043e2b6c10e8945a04e1be220cc5850d1a07943448945223626044d387fb132a464c3fc8acb1716169420c8a7d0aea108c8c59427168526560ec8b569303251488d85850d1a079434487fb232626544c089db161e186c51a49db83b226524c0cb27130236ac92c8ee3040e0464035862113c9265634385470ade28042c2868d03ca1a243fc911b13b626542d29123084626644ffc7fb23261fe48c58d42932b253c4ca89ff2283496408d8ee2a24725144364a018b0a276c4a2927493b728044ed4a259a9e224c512511b928a446c1138e2d10da353c512d3f300d52806512843d1401446e4a292d4a1f3273c0f18a18928b25142c2868d21f2441e5ac81d9134d43e60f286890ff21d743fd91931fce398450189cf1ef226e27f3cae31f4707644cc4c37971e2c3c51549e5961e27924a2c9450d0e30dc2a342dd874e3e8c41585cf0cca0b7261bc2230ade30dc3edc4210852149c3ed4c37874e3e8c4158135186d251634385470ade251430b8c471877076451549459876251461e4be79ef22f9a61dca1f03b230ea6b0c66724cd12ee1d1937281db03b425d4af980562be2032c4b900c91026331840883cf03ac0f3421d9ac221f410e4f9380623e4a40cc69f10313e1e36193709e8716ac891415d86da057279bc5011fcd3afe16987409cc70cb473141bf837e515246bc03f11ad1f6e47187da96c30bec5b04af9803a2be2617c0e91d7d008e0dc802280cb06e4032440988123f320f3c1b903cd284e4498f869057238c415412fa38a04ba2c2c58522e618041208f428b0b032c6178a130b0a493a617cca1164e26ac5a0c60122951616300858524b1046e02383190235284e5a093b2939b273430b89c99392076491d8c2e939327240f18a129323078c4c84dab83ca49f43474b4196824b543008f4293034b3c4c04b4183ca090434787fb23263cdc5a08617249604846d54b4181962d040908dde9e6f032c1208ca0968307945a08b269d3f434422590da9b97017452e4d53a8ca05641948d529ac321f48cc4b9b8132372a526c01f072b027c02e923c84f343e42278f6e81974c7410f827901960e1c5cd830d072a1dd602a804f228209da0a1c30d17360e1c09a8394819709e498e8241149a032c0a147158cca17ba0a1c1430a43087c1d38adb1b220c9c19e8a5d013e059e166816705950cf67cd843502cf0c1c14f4143843e3582065d31d149a208c12082790d0e487c10f83a71f46032c27e87750d3214e42908147023204d411b90f1067a499c2058477072a27649ab814303ca1a3c401871502ce113c9304395843e0e549578e9e8eeb18f41d383d10eea36443308a610a721b323bac4fd074e087c7d188230ce24e841389027072a0b7411b87748197293498e8687074e19c40658f730a8d032e98e83a7043e3e8c31e8159149a090413c86870196358613884351ac1032e31e83d10aea208c10f83a70ce22b6c6c892eb026a199c33092670196298420e8f370d9a3ea404c843f0956073423b924d04920c1c74f4945928a2882813c667067a4afa74fcd91043e09dc14d91371d3e03048194fafa6921204069814107a51dd633491070bdd0d3633391ad28cd0bb637185ec84f309e498e821f074e19c4526882305da2b6c6c890271f5e3e6c00f8a5c85db0e9c338868705da3dcc2a442ed84821a1c90f81e5074e087c9d0824128b21dd44118faf069a4d34176854927220b2c04f911aa7230a7c0608307281a1f329a6c21f086a4df418386f70bd9446e1d38671273d3ebe1d38671204e446c8e14775874e19c4218809f00ba0b2c813834c84f34c741d3821f0482487c33881e5149a208c3ba8adb1b2204d43309027238609e41ca841d04b24e6438d8fed11591dd64118575074e087c7d193a1269a148461b8135111514861d38fa30ce2107421291c31f5e14843ba534da742208c2ba83a7043e0904343921f1f4619c40f29391186e04d419e8237274613f49a691eca747151c9cfd39f0bd94e8610f92af04ae0e529cfcbb3226e11ac9ccc43f11594e46411821f083a10942938774a69b3eec2f4533185360b32990c0d326992936526931d90f24b52898c6670a061404898834aa5d70ea49c84771818e1dc270dc69b1c3614148f652d3864a0df412583750ce205449a39130a5a3089402e834ea597199c95fcfe724cd4aa66799131069d499e1938cf30eaa470a886c47716191ba634c86e9070e19c48a78d530cd2089488646e9870e0e8433385030a023a722d3c57327aa) (q (ReplayFast.packedGroup 6 0x29ae63c8c80946b135465244c1999a34342c184c08b1f4ce42c784c09403114c2258f4893f3035493749f788a643624e7c3470692016c89a49bf8b8e21ac7464981988e2234691494580ba2e34018813886f7480c192944d0d920e241d0837b078609548c347dba0463a7a0a6c7db029908b60a6822d11c7372c1a7488d9fbe0e2436483a1263e0fda415c38b25c1202e34d856d1a5d1fbe69a916d11dd17e644984230bf10c760358893084615d49e2923d00ae005c18e80a3018603cc94287d08faf3e1c2b387ed2146133424091110f9f00c40c246d19b7a08dc5ad462da06e06440c4462b85e618a617a86bc8be701ac211831d045e005a2dfce4b1629165e3618e668a27167c28992948b0b108c642452d90061e7c296859686b735841a443598c2e2d921a9c21b0b9d0bc60ec90f8825f305c43e8421025d0a360ac84e6846301ac6a781bf826204ac69a411b89a6472c9c6410382062e3c08d8103220d046e08d81bf0196040c0f2880b26b61fe48878b5916862e2c5cb83b31bb506fe081811b0d0e27bc8b9411b8206046c565929316d5046e0df8539023506fe08181bf043b078c5bf41bf96b2040e0818585046230ea081c5850462079433c86890ff61f5c08d821d051a032c1ad82f1101632f42c9818f03ca19e434487f90eba443c3fd879d0ece14ac68d8bf51a4a0c7c1d891ab157a2b1c1ac89f70c5a040c72581be85e3078c684428d843a161411881e50cf21a24402877d0ff61d9c8c9811b164e2aa4178835318464a4c5e2421d843a087c08d81730b0a08c40f286790d1220143be87fb0ece3b245fa421d843a046c0b985850462079433c8689100a1df43fd91930d0e0e3c5938aa9040e0a34336824113b60bec9aa8549111a4cf465f428d83ca19e411886890ff6464c1468b26843b161411881e50cf21a243fd87670aee16fc10f821d026621f461692eb204e26fc8d581690e6116fe2bb811b09fa05cc11881e50cf21a243fd91930d0e0e3c5939251155245e41038119241228dc37c82410852276c18791208b0b08c462343a9a2ce495a1adc1e509fa087429c835b03c634021adc981081a21f4099821d075229ec69c841d2306081c2df85a1155d0d4e99e8a8685e314e41788c2303c62f82178c1e315450b769c98138846308c416e82f10c3607644c142f18dbe0b760f286790d1220143be82f106a6089c08d81730b0a1fec11882dd05421fe4887879d019618641ad8629163217cc0a685cf04e219946c486d100aa046441581071bd618ac7258cff1cde3232315c7cf1cde2b522f9c3530196079433c86890ff61e7416e82310b0a2c64206880b0be6516c3e746299d7244a4332840d0da2046428d85fa8be7032c4058a6a8b0b0b7408d867904622c644e78c131e5230a472d8dea85bb0bc41a98823023605cc11382dd08521084293918286a70d4c0f286790d121fec8c982310b0a18c48bc8fa28b0b0794178823106a6046c29c86790d121fec8c986190b0a45e408c883d0242279a1a9c1e50cf21a243fd919304622b8c4fc917884630bc40f2823106a6032c2f986290c5639045a48bf08c572fe43f78aba8c530794178823106a6032c2f9880b03c6393a2f9c227075219e434488050efa1fe488787fb0ece1a1c764894505422fe41adcabd158e39049aa86290c5606e44a7922486a708c408d835303ca19e434487fb23260d6c2f947cf9982390465d45f38c364c4c99e8a4486b714e40f192e286a71a1c1c7823103ca19e434488050efa1fe488787fb23260bc408d8223048205cc4ed82fb06a60d6c92893550f9d0d6e6a3916916590d4e3438173044619e434488050efa1fec3b38ec90cda22342a4835b0be508c60f282f1023608c436f821d044e0ea433c86890ff61e7434388e313de304c1a9827123763c941a7435386a608741d48d89013620ac2068d7f12b22df461449ef843a15224a2c21d075219b4628423184621b7e30d8a6c86b713f43368893107a34e4211812b260234d41979256846308c460986df15c508c60f28687071e046c0b982f1044609044ed835b169e21d4346842304610d6e73d82730db10bc696a8ddd0c2e0d6c0658fa706b6032c17885110d0e1524405ca970d862bb4069880a86b7185c178851106b50bc61788a8505e22514500861703b227ba500c2f11821251650083a705e2032c3388c110c2e32cc0f18caf111a390465c42f194024b5408d8617146a087c975887d128a0bc2535ca311c82289a533c2a700e128065008a851402046c53586170a72299c30d8a5e94cf1fbc529c1e3154128060f286790d121fec8c98a010c2e2bdc8bc8119105e476c6414a018236280430b8a358a722722500c1e50cf21a243fd91930c2e1be49288b2093ff234c4f2c44f1ea126fe5f4861d1779238e4718b70931b048c092898c8237046c9d9499585ce09324c8ca13148526064df8c8e851b45e408c828c8b0b07644c842398b4a189c11c411b82362d7408d8585087a2dca2c2c11b0b0a2e2a346c223083315dc2e79421260216ac09893428237106460085850236106434681e50d122ed43fc875d0ff61d9c5384419823610642c2868d03ca1a243fc8995130227fc4f2843d0c36299a4ffc21d1bb926564ca89ff0236161421e868d03ca1a243fd8767152647bc5e849ff932a046c20c85850d1a) (ReplayFast.packedGroup 6 0x2802399c1430def260c0ed8aa4899f256c29b447d84ce05aa23bc8070a6d0e86423823d847a1c6a1c4cca50c3a345a1c3c4b114f50a169a7847d273508fe7a8816320b1063623b840a8287187c510806383b6340a009c063002502c66eb9137009e0d3a031c6610d3a02c41d08387229e0d24132828480270e1c05881430a560e841ed867100c60d44a2680130e660c94132825307ee05ac1c483750d8a0a6c89b826d11a605444eb863d042a02ec06180d91d3a370438b92d3125623d400484cf047e1d24225878914d631ec91490b72156430c7e5818d1b8508fe85390f3047e43ea267d101215208fc87e406380c63a8c2fb801f01620e8489b80c1017e0c4c1fb816b0d8a0f62031c4cf016219c475191a9044e24e4332832700c6013c97484210b9d133e96a80b10742087c186933087df112c87d412f8896419a058c3a10ce20e1c058812f289a1ccc1f78e5d0ae61b2c6ad846d07860f0494f8da9230a504a1f7c12f01620e1ca2b944d0a9231c4901412f81620e1c0a183a1025e356c1f78661068e093ca0984cf11d10fbe0588db1025f3a8c09780b1070e0e842fb821f061a00cc97583ee825f4b547ef80b1070e4b540978548882319c430390830bed0fbe1f785488347209c82840b98822104c53b40b187420e1c0d18661068e089c1d0838701721b2c0d18661068e2bec56380b103460e841c38661068e050c05c853d0cba1a6418582670dee11ac2f3800883470e1c05c8979034602e43658387074219c46c68325289a0e844e7824f06e9068e05c86cb070e0e840d183f684233a5421541a3842202e411381a3137e35b421549bf81720e1c10889bf0742099c55782271ada487c3ed948f09d2132c3f68d98937f0e8405c83870d960fc2108c0b9070e25e4186821092f30e8436583f684230e1c05c81a307420d3c74686650ce22dc42e792d4834714e40a140b9870e1b640d140b180e21c14058824f0171068e1088fdf070e08444bc92d50742488c10f8eef1736068a108c2110c7a08441d089d725a91c1e3838f70842315244bc838702860e84751835b042204b44df8a15044e181c5de83b902aa4d5a50ac3a1070e3a8c1ad814309fa3a345128665064e358490f860708162d2492d8414937f25e41c38ea307420d6c108812d026a050c27e867110f247b46408aa7243e102c23b89bf142a276412d8414942b05ac7039356937f3a8c27e8a150bae38e411e4979870e050c1d08979289a0c944df853b2406273c9a84c5d819a31724dfc9790742275c63c860712f2004c1d089d709ca26fc90f4c798742275ca26814325a6032c4a54c7184ce0e224bcc38712f2050c29d84e51fbe31e2608c3f50a6d25e64bc8548937f310420a4979870e25e41858c71137e320c11384e51821320e746827d064e09324dfcea3137e181a640caa711de0ca419392a898e313946388c8110f210ac5de4c8189ca0e1c3008c7988563052638cea312f20e1c0a183a1154e23bc19483272552007c638824f04ce222a638c3a1070e13941a7852715a2305262eca6b21c525e62a48387028625e41d0834902d628561948a1526ad25e61c38c5d064e0d0413b897918ba0e1c1a0828109ca180462fd21f0a4e280262ec12d026a3a8c1c3814307420d1c8d490f1042a181c5a445d7846e17ba267c69f0cbe477429b8963035506ce0d981b5099e47fc2eb4c51a3e200c42424c418a4e505261dc54f1ed112860b284a0911b30ec227888c987743942298f5495db1fb42658aec87d32384227834587d20d1400049f19e6a420c01a499d933a27c48104c2d806210c2613cf6302c6419a60eca6b1ca9306e1dc84e5006211ec26e91a503552f4e2bb85790855050e1c381429797057c77d4abba3ae2f2a446c44b1ead050e44683a102862aec1898aaf0712151a5a4c27f12f32adc0b546e98bc609da0a1c88d028615bc37489791d1911f623e80d695472f4c79046fb9de6113c37d46e9911a1ba40a1856f0742149c1a489798cc24d62374c143111a15bc29f8979044e30741d0888d042a050c2b78bf7026a3a8c55189790a3e0d043748c1b04fe0c2c5a44c1b8d960e8460d4c1d801211ac9ac4c1b849e0fda4bcc14307421b2c4bc4afb95f60fda60aca01243d260611392d48287151c343888d07b6050c4c04c118b1e487a535ca6b18f52a8e8e18aa297ef30542944be98aea12ba5f3c56f22892f862ec85d5213d0fbe3648ea907dd2f4e2299098978b2fdc7b04bbd882a487a1c4c3a107122e5e36483f696e301749744b65a0f63ec4154908e96bb42e42278f3c911b22342a24af79fbe4b5256fcadf15ed297652e834e96af27e41dc91b109d92d262d785ed0dee102a592cf1708963c5257bcaf71e4d2b3e62f8c5d159e31c257bc44b1e452b7e2298de4807700ec01c8000915b112c79f4415882a22b21f7cd5f07dd2b1e05883ee957b09442f5470788a64402381c70708961c0a55dcdd7226e04d41a74aaf8d96309a2c7d0230b1d2806500917b1e990d6e293841d06b526fe1d08939044e26fc8dd4aa1884613921bdc1eb1d7e3b6a0a1c37b028642b22c7cf5108a6436a260c58f09810dee7ef8df117a6050c754838906f62a446a98aa0954f19942d785b1154733cc1a44aa19546052c823843d15412a8e21e8b8a954348645584a87a8c62a5a538c5672221)))) (q (q (ReplayFast.packedGroup 6 0x230443088f9010e24ca467c6f901963f7c9fa43a98a120ea2446d1cf20d918a61268ab70c5121e622a88e08baf24bc3f985b28a5f02cc54886bc86fb0f3c9594291989a078c6854227960228ba0c6d20b0d7d04e654a81c90d7d032e00980cb0c7a040a085c52315c9032e06592d5044e004c2eb837d13ae0c946ab8b290d5a21b4512818d0216173c33185ab01462234123889f06e62eec2af410ba5aa089c2eb837d1aae21b4512805d064a2ca409c8105031a004c08585c127ae4e9c5a392c482174b5411385d706fa355c4368a2500ba0c9459481390216275c35086710cd1063696a822710da28942eb89d70d5a1a9c192837d1652355c0098879119e173c980818d256614bc5608687118a1512051d23d00aa0a4405184ab0186455a467d2d50bae1a1c436822706fa355c02e8325144a275c3508b290ce22dc409c88cf044e28942a248cf8cc63f42033c03d00cd230e4318ff8917b18844f348b7a74e0dc245ac40f0826278a446c32516520dd4964888c913f47042af489981ee09da446c32506e2004c6ab92a50a5d21e61e5824706e114be1ba852f04ed21ae44c8529109710142d9477d883a22745f4829119891c6e33b8675199d1c5654b8f870fda159c1e58ccb214517de5f5861f14c5175e009810287630ec446c8b6c886f10dc77045af98d2487a010c5d70b5e089c010838b0026040c6268d27172a0ed44e39169102e1df457893f507be0bec0ec8435145d175e43c85af8026040c010838b1dcd0bb695782ec894309bc4e044119676035a1d0c09f00c10d3e2938944839b07348c24349a0ca113c77c433d89422f2c77043299eb6059480f4327a56e04b211ec9fd087a28720d3cca30c3e2a92014d1cb227100860108fdf034d00860098021074e00a210fc6ad096212bc1dc80f723c5069e01083a725a9068e92a84ae831b4b1c18a80f9096104a696e9321119d031e5ce855e804304a47ef80211b224b52010c0c7004204a43309382825304a4066801302060f440d341298346008409480c7047a06341a441a3864e0d3c10f80c7047a04a440f825303450c9e09480c7047a0634010423d8d8e20aa10fc1290c06087c1a7826d0347004c0818b45065205641e881a2843f00843018129031b04cc2a24129818e00842b98671031a2ca41a48215044a04a470d821f047a17dc66d93ea847b00b41d0421f804206341a481291652089410a8879018e14f42b9801304da087c016807d2391087e1e8841102062d14239418d80420634333821f065208f210fc013018e14f43008021043e17dc081894a843f087c00980c70a7a18040108539064e19943338715181a0d3c2d7833d005116be90f842b1402523c608421f8cce14dc194817502a9063633385f71c2614da063c021031a17dc9f68579018d063601980211096087c0c68f4325a90636010884b0066087c0c68af710d515066608f971979087e10f833c831b063438d80130042063442581030c062d1443c921f0d9a0f442a0840100e2489a2a0c6030b5e305c2eb93c90a81175e2bc801f006200b460d888d04c2175a435c9ef0c0d212e4358013108f040c9fa48238c06179a063c823018d0636010889f019a20ac4258021108e063444f80cd0c0622d496887b51fbe00c49de811b25a922d6066857927d212ac2fb84cb0b5e2c3244fc01307a206340388021108e1b34913418d908e008400980830bee040c2668641019a0bd444f86030319227e00983d1168a1b3491386611f7611cc1368b28908f211c435cfdf0df10ec65f28c3907622e02425c8870bed211e0108847043e4bac2a44847819a21e453d47b984a6163a3b8c771116d1ea633f86b71f0a204a3b8c7a9076e2cdc5cf46e9a3fa227a1adc6e905010d1e78582c4845b22f45a583b3076a2cd20c6c5af221904b6140899504f9031e478884a8163034405f88468053040c5784021805202c4037802114ba087c01480b100de00844c08a5c804300a4058829b01ea502c01480b1004203dc14d812d068e0d2411380c6825b00a405880c300264d8c05d806f238600842b7812d0f724f1453d412d805202c407b801326c60a6c010853f0a4e0d040638ad102062ecc0d340c78a4e29ec2b78fa90b3900a60968823002604b405d818d003200a409c8527018e00ac116822715a2211a116c12d0192006401480bb031a04e4293808300fa487c5008be909d104b6096835b15b6087c4718d910cc208b400983d10042487c43589af0ee222d42cc888c916b1dc41e8882925120fd2435c59b18291dc652b861d16d2329c1db8bbe86b72bdc1ad45218d364d721adc12d00260f4496a822711c62b440668103034f2d144e390c8825b04b401080130a7e2b6c29c946507a2040c5a28828825b00842b7812d069e2fdc113835b0df104b62938135025a4b541138d350b9d053621f8a008043004c0a680bb0ee202c40c680211c2620a49ca8e31116a37f4461418d9c26139a0a6c86b029a148411686f8829b21ac56d8d91064e33cc10f895b0a4e14940c68adb029a317a0c6cd91043e199c4ad8665031a069c4ed486b90d62bdc2a4486b93020d3c1a392d50cca21ac2e747158e2a098438d41a785020d1c33080130ce2180c0d3497981aa4d9a0c6c4e5031a27624adc0b1053624e607a82cc91eb034405f8314908f0c54765482789ca) (q (ReplayFast.packedGroup 6 0x90c99445138a260b12528c053086102762bc809d1dc9276e05083ab0af2476c4ed81aa949328740814a258426088499d8396943b008450ac1e514290f6693f83d88e1f1c3c1f84a15938219e4559868f0ff6476c08c861701422c9c804921493ff129c40c916093fb181c20a49ef82624cfa4edc1072799273e81e8232846b08d42f649c18b6a1be2325c935279d104627f84108137192c04d91a492bf176c850467982060794010861712be270433c89cf0aea19bc8a389d78b6a45f24e7cb270b6a377c9368cbc8cf3271430f927b137e295433c93fc938b187c522495f8c2e00845938c4b0ff6464c4af49c18b6a0084577861d12ce081c92c8b689253016c4948136937f0c6c52849958ff6464c3b3862c930305cc1d646bd8d7a059a4b4c127067616f458f4967840a1be24afca2b12af39845c748f981ee13a245cc313061638ac06b4683a26e02f40278c84850b00b414242398d0608e2015c01d005522be33792fc90b71b2ca0b4409899a10223e7c30101a61a641e8824b1256292412c91d10db11e669a292768eeb016c3ba477d85d64a0a399c021115d1ca60758f8e8ceb0f6c9d4402b80561e62323c52900c245922dfc7cf2311169e0d78107277d104672e8573138a1042094c56f09fe16fc09485a6815302a4a4644199e7222721e2c3a51b9d08165f9800682171a6c71f84ff16b5001e34380070c8e0814436867507563fd434c8419085210848b681e50cda149c28e86690b5a170469a816702160a6c0a8833c840b081432383c50d0e1b3433a886d075638f4394852708311ca62bb83ab169e202c9dd807124fe47dc1ea46758d0e1524102c2050c8e15cc34c86c327ee21b214bc6c30d762f048a842058efa0f140f285390ca61a2c3fc910f040a216c47c87330c32337467c8cef188d08161e281e5000e1df4323886d075615cc71e84190a7210a4210916d00423e4c27f8b3b0abe055c69a80350b96090c1028283052e34f439488b904ea0b340cd865310b6255c5fc8675189d255e30c8b2717ea41a4623477d80421df242dcc8b18aa10f464f46758d161fec3b38b2d1faa0f744ab464790b619d40109317111e4ffc32346bd80aa1af2499cb2d27fe2fe2497c4f9284d247e32e85ce90672b5498b88f1111d1d8e06a8762837f198c0df8a368efb2b5494993168e534abc8198370814f10a421087ee8137029c04d464b8ae60e9448f43c5a2160f122d3c5bf19090f1600383c5074a21b416282cd07020a6c289d2af04ed0f16003886d07460b1416692af009a0e0413b4337878a1ca4419409b8ae6169c92f4007800e192c5c74007866e0794336886d0206001c2bb91471d020a0c33c868b0ff61d9c3238b5527a5001e00386790042079434587fb0f3a4c5c4b48021262e2b54499840d0a26173a003c86d0206001c1e9816903ca19e434587fb0ece008474082830efa191a003c86d066e3e4c08183ab101621d449785cf0ada4c547cf80070136503a4adc30d054d252e0108a42928b18dc231493395aa256467d492f8b5a34d404d8f9e91f3186469246eb8dd62bf2478c1271c8a40d43444865824e4d04a1945bf8c6a3eba19bc68710ca1524432810310da0e8c01081e50cda1a14318925d0d121fec8c9879d0b7e45e419b902b16d516fe2df8afc90cb040c436802103ca2194471868f11e24d9461b864b0c320c649fe89e691e33a043368f910d8a1fec3b38283061a09041d19033053e16b497e873307e60ebc4ab48e39332233e0ed8b1a90cb0c3412083a30cda2f9c34293f927760334533482b8ee2219421e86e68fa71ab41664793997632a421e8c58850f07ac143404b83d63afc025477d99ce0e7418f8aca8e672f445f8843d17691af61a387d301820a7a0a0cbbb25420502342c6cb0a410d0e1a18a628c7b1fcc1bf45b98a1e07f22c2c3cd25650e9e8c283cb152d0e2e26586bc86ff07e45b1401587fe00547f742dd8d0a0b721a1c621177d0cfe34c8ded1f9d0c7608c822485bb1e4c8b142258b0a0c72065c56f278902c61e48184804302c411280cb071620ac34e86a70d8214ec010832504960dd41bf89cf110e4b4a112c0b101960e2c41586a70d820084192824b06ea463410ac105265104d602c81668163032c7ef85b9019602c410a88ce8163032c7ef80b1004218f411281348163032c09a80b10c7a3f7c112c53d0e6502c606581350a760cfc7ef86990ce202c411282dc8163032c09a838b067e1b047ef834f0a7a487c388869901620e9c1a189db11c609cc7f68a008163032c09a838b0a760cfc5a686c10d323f7c009867101620b7219fc0cb07162b6c57b413581963f7c2dc88cf026a032c10acfb5004104d606581350c7a2bda09ac1350a8600840658fdf0d32233c36089af25a904d601080cb002623c410a80cb0a3e3f7c1a78135119e1b0434c8575068619c4530833f0cd21df47c080a291e31b040628808842b233c2ba80cb07163f7c9659131042922b67a08453115923668c2913890d745d474c434b973a11ec9bd40cb91b2008431e80ca829f053c4b393e2842b0d2c10a886a91b3032c33883a7119e3dcc00988d88197032c57848e38d4a1aea470d0d113fe3a7a46cc0cb052122de12988b7226d230617b889e90c348cc31f42f9817644da094c12929020be2058c04f01622022043c95f108a) (ReplayFast.packedGroup 6 0x2d3c348827f04fa0c3c15f81a30fb6303a115c57714aa2cd43358a3704560eac906837728520dd48fb8fa503524a949e58d3323c209da115c57716da093a0e0c0030196151c59a8543045607046fa863505b60c141cb870d264d0c162a185250a8e09f413b8691060a13945008acf0fc64e5489680d31c490c1653082c124790b6e52a8ac7049f09dc47a92a5082108ae460856906ee0dd483f855e8383000c0658547166a295433585430742039e5a3822a8197151c96a80cb243e1c4413080e709ca28046fa830509cd039e12585470196150c360866b04861dd45a380e70a3e093a073c24b0a8e150c388825504c21b04335824301ce147412740e78aea1fda065c54701961a5c35383c30496151c06585430d2e1a941a584e5048e090c00184830c8637d428f87db181e2304066829f14d6227c7a990b520b6437486490d3007e039c03c82db096e070498346438a8e1a5c35286a70e55120e2a3854309ca000c33584830c6a0d3c3ed864311821e5c41483968f2f08fc4e491af02c63c4c2dd8f488c872b3c4e490df219e4e542dd8105072e4222065c54300060d2c130825b04aa190c3cb83ab01960b340cd83d28197000c125834b04c2190c3cb84e51bea032a3cbc543075615dc395d20d09cd190e130824b0c8604ec31a92bd0e5623043cb482989fe026a3cbc13b0ad213fc31a8d331592157c9ca87ff1bc251b472a86b310511cae27280ca8c87150c241c3a11182139a1d0c4e50e56190a1a5c5470486120c34b86a706960e841e1c25904a64cc21a5c5430d4a151c33583c3026204ac6fa803502360ee41a543c3814203ea1d0c24b0a8e120c2a186970d4e1a943358b4707420d3c28f87970786026c1cb43c384962e6c1e181a28f2f151c34b86a50cd612c41e1c055126d0e8612585470906150c5a3866b04861e5c32183a104420e5c884809a8743092c2c782430a8e150c335828113b20f0c884851d07410f0e2a1809b07851e5e2a3866b09fe08ae04d822a8c872b3c7a78165202d120e12585470cd6090c001826104b6095421a8643027615d41a789f70772270c7128435059a0b1c25789b10f2e3f8c241855f10524e545678b791d5d27de121824b04b6095421a8643069e04ec2ba85470cd612c44e1c055221224de04d81368c87150c12a8261048615d432187f7952a30fa321c24b04b6095421a8b470a8e19ac12186428e571fdca36872b15ae270c50d472b93ee3d3a321c4250a3a026c01a447d94fe1354552430586de484a132c4cb25b1093e95985b31c01032e5008c0e8153132c321409b865a45aa003ca5314d1000e5fe8d650a8a0e041278bfd0b262e7c08b80cb22562e74003847d01360a6c6eb82651f8603dc322830500063a7c535409b8702032c5cf811717fa44ac127856f17a22e74003847d213a08a41a8827f1ea20ac4859893723d21bb460e809b01523f0c395800311c23eda60ec66d183a4f82003c56f189a001c61c88d308460a6c899447d8ca6045c1c082070452099c2e38d5b1f6e046423e8689075e1fec8c9833b164e49044994c398cda0e0413b80071a9e30761f18f66849f30e45fe40cb97fa032c13082530496359414d85451d4a35946388af081972ff46b2854507022ff41258b9f022e032c60e8c71049e317a638c00718d3108c2e84c5fa8a6389411f4c1d8702359412585472256091c12d825528a6001c7128423230a17160668a011839032e5fe8d650a8a092c1218bfd1872032c2b78b9f189a08a400b916d0b8931360358006987f018400b4b9f97fa0e0461c8bd1173d30e66b28546986f3afc91a4c1b82c63712182d0bd213e438c18290dc8fc7426c84490e10fc6433a606c6a51c110e264b3838897fb0e0460686cb17f9305e261909a981b30342a343bd85a60ef260ac1172229304680a844b2021303e0668a6b159e4382606c3810d922ff670692d497f344dc05e931097ef17fc34b434b875602849be834b03564f2c44e4bf386a6059a5f4c3ab014215e494f486190c24b621a2c34508962f9e5fe8e0f1fe52f16966845317890d4e2d6835297cb134c5cd81a297970e5c16347758cd62f2a1b9c37106e6096c0828775026d2f461118e81255e44125e5c6990d82447a499c9331461145e196851697831b1c34b4bbf8d8e2c725cfc6cb163a2bc219bc6c5066d1ba637493a4973b1804a1a41bfa72e06fa5c0c5c1037d1b7e36f8c4696e330fc51b4b6d8a76295459a823328be4a9a256d1cb09592da62b590a28347068c2724b638002218c1569006969b14d44cf4b4b8c063e824c2c12113092c06125802116023734a3b827c96930cb49f24b478c6a3cda59dc89d09092cde2bb8131181e28da324c30d0c9110469bf930287873cdc3aa913e81371b2c6ad846d1efe0c2c1e1841101351eee34d824b0f764f0c2af8b358cd62cc63318667263123069e183d28f77092c1ba8377103623043dd4b1f990a13fc69c812b069600d2586c26106e92c06196810515a92bee846845316492bde3228a8c946b342c51a8c7e95cb37b41a34adb864a2cc46ab4ad584960dd2563c05b0465085610a837495833d1459348a391460c5228bc5090a2d2a9e70192af0bd52a5604f801694cf19bc40f8dc0874f3e1c1d34a5d84e609b421a4a57803200b421893e893a316d474140818102274252ac02f0656))) (q (ReplayFast.packedGroup 6 0x2e2414784892006063c62044838802080c06c8e1d1c3e30bc3d0909305a2423c3ff879b180e177c300879913e50f9602980ef1f6201d407a90910406426425b80d90186030470e8e1f091a09b483d80430fba0ab437a81c5185e0b44849908f0c7e301c3008e350fe6230a101c0f71e4203cc7d8803900ea03e484880bf0176387470f8d6302ca156c8018e25020a14ac60b909b03721b9c1f286ed0daa4764617848314521104849908f212a0fe45a6820300ba00d2373c0f71e42358c0b29003020a194e756852700424f32223cf211ac605948018e250a56111a2c2ce25200510be2178b8d091221c4801455b9e42358c0b283f520050a0e6da8db30d5d06b60d68283237d155678e88568953088c1024427822e20321f6c21325610e5621a8f7d1d650a567a194091969067e0a4821b0cda00841208223033e4f442e88c69084e0e5425481730276155458e829507a219fc31883ed203e11542288ed7090e40721f6c6e7087a0fb214ac2950c52030418392488aab31a42ad44a98cda0524111819f0ba24f4435784a902cd0e561d1830d12b5067e0a48605033e0e8c2c2419f8c0a09040cf8d1d029219b41ca911702e6155466f843d03b2300a1cac605072a05cc2a343958c0a05241ca45859d6a0e565308548833f05240cf817314c23ad41b9c6050a91067e3e785c10b5616b433286050446086c12081490cda2064035857514c2151c8a2810306e61c5491e92b30582067a1b9c5f100421a3c3fc910f020604643298585126615d401086b7075e0dcc12f814106f20f4c1ca914c8b0b194c2c289330c4a2b048278bf08b0b2c9c42b8bf4833f16141e593b9033e0b1431f84cd0996331200ac07b0029256e35784a9059923fe8b68370903318142a247cf8446353c30281490cda152488b855b82e615120a4c6990cba1a6c350824104463ae406685cf064601c40a4841f859a09cc13886d88647198434c895b054e0c041e887cf04e20c8a10dc66d0142086c88f865d10323b3210dd36d0d3a476c1d592d7020e01fc050866d0ab6086c20f8e1526fa22748218dc68ab7476c1d592d7020e286c21a82e507564b5c03f91db020e32d4118869d014219b40bf941d0a0a156c46c88fe9437469405f80d320864e342cd8a1a94a7410c8d34a1b89da4e3210cc5770266086250ac3811c1927de77791b5072d27b624d84e50a7e10aa4eec82f1492266a4e5c5c70855270e25c84bf21f90bde2b886c30cb2157c3f686bf03920bdc4d8d1852831036e0108b26811700e406d808a87fb0ff4248808b92aa1dfc04549af8a4e4f32097c9af025e41aa4d7c44d08a2418a4b4d447164d230e28e84308c4f2d8c46141e9803a07a21f7c3ef220111c63138470926f2e5450a8b84888f28a422390d30bb64252473c6cb0d5a1672460c1931f85218e30380092031209e1d2866d0d321b1488e47f7840e36da33fc67f104e079463f467f904e31fc0108aeb176a0c6c7ee882700422bac90f867f13ba31fc4738205215a08c462c8f1d192519fe3fb882718fe19fc4b38c550c3a188463a822314e519fe52d8c75031e209c63f81e50cfe089408c8857176919fe4138c7f03ca23c462c43578cfe0d5c9c2917e905316a42ff8abc904f2ed44138c6d243e181488181e31801209e29e8c63104e14fc62c48278042390c57547f780422baa3f1c79d232625a2316cfe11f0e2eac06b42f980320be21afc35f071d08be3ad876f0c59086e117821b00691f6e2ed84c522dd1eee16992348f2f2b6c9e6422b845606ba33ac9cb0cea076c61842f1a1f2076c1788c34826b017c09a46439f1228da2e2cf4b1e9e153c78041f583ea0084119449d818202fc1e7448381be27b223ec50f03f1104624e86ae88171a641e8882b08e50f0e44e918887431b1c4d7434b803630b2182c0c114f10b6e17488dc852b1b041be80d310c109f6760844f1f79053e76a844f2021039e1698c368137053c04d854701971b0454e409b829e487c065809b01ce151c52a80cb166a1b0490985431bea0f341e581310256389401a942908162c5c63340e78a8e070402d804f00ba09dc5008fed25b1026e0a78a55243e032c2a385430cd62cd4388921301ce063c2bb8a3701360a6c139826d17f2014c24381a5035e29949e18a6f28523e9414a827d08fa3efc745815f10c509f61a89099217640548438fc12162011c057409b8196151c59a854301ce28dc90983cd060a2cd43358a550eaa026c14a40e78196151c90983cd166a19ac2a18a5504fa0b6c642856901ce014ca408e631bb10b6e13e80030536151c3608139057643e213ec543243e0b6c13e4305a902055c27342db8aea148c413427d8a86032c2a38b350a5209f4a408dd909ce0db4909427d966a19ac52a80e6849f0a6c115d37528ed070631a813722da4c9a0a7c0cb0006151c2a181c1153a2d2c30186a50f76053c40f8214829f2a74352860314aa2cd40018529242e299c018832d2902053c952827f26be0a6c24380c3261107060658547166a000c0e0824f0a8615dc1158bf8849f07040658003049e51e402786352471093e14d854704fa093c35286ad0d2e09cc13682cc84fb093c2a1857514f5093e2a38543166a14a40299137045702fc9d384108383000c065854714aa150c0e0822b1bea0b6c12788c1163e13942e2424f8aee) (q (ReplayFast.packedGroup 6 0x2ca06400d801a01a484d81652006358c08280e3004a41bc033800f0022144429383d3212a3ab401f83fb004204dc31a80551f62064c1fe8417092a425c244898f21310046010813a801f00840e5818f01a2426c0dc810501c626bc007837102b1003e0348ead212a424c8378c171c3a387c295853500223ec4a0e800e80cf01a460b81652006358c08280e302ae14ac01089af212a3ab401f8bef145101962448966804b01a460b800d213606e40b290031ac6041407181c710823ec476893c30a6a14ac4b181c7020a01a401c8025212e01944d7808d212a5124248920480cb14ac03f8e1d1c3e01940fc805b0dfe370439990951d5a0a8426f8a28804b4f0c29a81c700fe041470e8e1f113a3e2c012806596520612012c075278614ac0e38105001626bc046909514521e2491b9271247e038416791e321310036034909b037205948018d63020a038c0058e1d1c3e199c332800d1f6201d401c806706a20db41958325212626bc84a808d182e0194012906f00fe11945dd81c727864e6c0c7828523c614ac0448f8b21322d943f84025a13606e407181930049019606882cf11ca48fc2959237145100960b490930072426c0128089211e44bc032408980ea0a6437182a1213e02241719252811b04144d78eaa80cf00347d8806902ca400c6b1810501c6156c403896328ca0344837852b182e064c3298025a0de424c008909500ba149c09e834120f607b4819908e80230fec3bb8440801b1994034909b037205948018d63020a038c0058e1d1c3e015400681cb038e41bc01294650022029438692e91a9e149c756921e8023305c29580772126034402a807d031e003c100803507f200442209237247e0b5484882b5053100465518ead094e523a007c077211e44bc59c8ebd1752004400792370e8e1f6422082a115461fd47564025838e41bc03b81cb2126034402a807d213606e4082835106560c948b68137027a0fe40c78527004a423c8978065182e3ab46fc4065872601dc0f0839300ee05ec0de871d0b0d00969088298801b015403e86651ac6041470e8e1f0ab623941b6832b064a23fc2959093108204f41fc8c1720de149c03b8ead088248dc75e923f211e0b8c371909e801702ec05f800b001a3ec40778f21004a063c0b2855b20060c9402a81c0804b002c0068fb101de3c8407890910406426484d84b9037200943968bb1211e0804033810f017e03040b2855b20060c9402a8299012a04da012c00d1f62019c078909101de426c1019099001602fc0f383dd21260db42ad400da136080c84c85950972009406c80750019008e0768fb10406426484d84b90016009406c80bf0b2a0194849808d207e042484a815f0045042624a928f01c1019684d8203213216540768fb10212079c1ee909101ea01947904109a13606e410190990b2a12e439387c70b1a1ac43598bb3213d03b61019099213612e400580d9017e03c484885950372019c046909307ba0b540f387270f8e12d42c483e520dd0236087836d02a9019e0778d628047400c0108109135d002e10190992136165484d800b1f6201d410190990972009406c800d8186003401187a309b212242468495080e425a006c00d0406426425c802500ca3c8407a909105a2423c04687a70f4a48dc987927100ce425c1ff848d28922554237853120de152c232903e80cf080c84c80670fba3df483d4067891212543ff84012129019610190990972009406c80650f4e125c26c406580d200941019099017e02ec70e8e1f246e358c0b2855b20060414712852b0a6a1d24632909507f201742938f8b0f2d003610190990972009406c909f001a424407a8f2100ca425c1ff848d09b2070c3d387a501da4c3c2384065a13e003484880f51e4200941019099017e019c3ea87a70f4603b43e3862f00ca358c0b2852b0b0903b601280bf246e1cf47e9852b207e05942c240679e4206e403a8203213212e401280d9017e008c91f87a3246e13640b284892006111c02e85271af1003603a820321320094033400ba1360094101909901e24244005909700f6003484f806785ae1ca2006d09701de3c84101909921360094033800d2129019e25c803f18ed003684b81b901e242440778f210406426406180c1001a423c168847502e1003602c909701e203bc79082032132003403382b9102a07d2033cf2100ce41ea006c2032132030c06086ed23b211d4748400b81e2424410190990972009406c800b0dda1bcc8ec8773001a136407683f909121ffc84f400b81e242441019099097200940058a10880f4be484a400d804a080c84c80f1212203b484f84b901b21364244915b037203bc79080c31c3a387c3e585d30f36191484786b117621d0c2c6854b080e19a2005c0ef0406426425c802501b21e9c3d192370016008c25a800d1ac641bc22083e58a564f0a005c0f12122030c16b82d1213e423c005848100661b8a005c0ef1e42080c84c84a300164252046c0250406284484c40258406426455180f501de112c22890911f62425484e8075004a1bd4046909f05ae008c84d408da13606e4046402580a60f94244848d212e1004012842d0a4e400a1f2c7dd04da41ea046c203213212dc1f2808d212d009621780250b8e41ea046c05301de3ec403a80f521220364136907b00860ab424186f5011a) (ReplayFast.packedGroup 6 0x385c0588091027e0e9c24f9230827f02441848e1700461fb431c86c30d7e3f84739869b14e20f0c0e486ab23f102460088d3316fa1512011c02106121fb431c86c30d7e39cc2b38ac9004605746998561039204fc70b9185012104fe09f871915a1057618480230cda1b0c35f8e730d36057470b817f074e0f0c1b58601103d05fe0bf815d8612008c2d48021069a4d1409d40238042008c0cd813b09fe05720cdc02302ff004405887b702ba13fc2a2415d8d861afc058917128cd008e18487ed0c7239cc7c39419230a008c048c011004246d42a2918916f9008e36183090fda18e47c38e73283246143eb818f243e42bc31680f301ee024406c83510022008435f85d30162152c33784ff0a72149c9a2815d06be0dac0118b5d04fa4e5416980750372130c6be40ff8c62189a008c3090c060c247f086c30fda18e40088e732832461453890af0d7e02c438880ff0302165c1b285ea81ff0c240088e730ace1fb431c9419230a3f8414b409181f25062008c3090a7e19ac3f686c30d7e02c473985670d3602fca0b81c9291e519c2b086630cce13740f7841100223fa415e911f07420acc1f6860302762e8c388826f00c1004618486c3282e523c34d866b0ace1afc0e4856108221374a3380bf016200440cd860302fd004618480bf0d86505c2b386bf039215840f7948f0e76487c34d866b08221374a33850d0912072c0d8853f0fda02c435885930a960f94008818f0eea2e64548813d1b9a00dc1ad869507fa03fc1a48a3b0526024422a8eb685271bd43e383f881ff058c75d840701221bd414980ff082f11347824407889a3b0a1fec11107fa1f248f3927101223eac07f8f9887fb09e41fcc58b08721632008c0b106121b0c35f853f0ace0724a338561282e523c26e869b0cd6104400883e5839602d40bf838b8d2a139a0bfc7111fe2008412892af02fd0dce51385f514410c26576941885ef3574176c44f1d2d05fe16383ac825330844c540b181625064094856702fe02fc635829786e629c20bfc1291ce6118a058ca9702fe39cc1e383a502521b0c1e491f9016249ac0098c6b24e650648da918882ff5064058812924d603e46ad8d3316fa0e342a24129a2561b0c06a80d32832184c1c540b1a25639cc36185670d360e8c69783f902fe02c417b855d052e2c5c01081291b0d0a5e0bf8e7305ee0ff20bfc567052e1574739941307f205fc1f283c707461b0c895861323f221040099185215e060434d894d0cde27da14bce7328260fe40bf83e5078e0e8c361912b0c2647e41848d5b1082004c0c085670d36196427f85050c96151409e8297058e1a5400e82ec85ef159c17b914687fb159c36183f9016215741d184810062061405f885b20ee2aea058c50d01621afa1fcc3a30d86159ca33856122a6142c88c87fe87cb1b0c5ef838b06110efe96d91628737353c102439389fe157c64292ad24410dce2df8b6e86c70d8c0ac4341a31e47ec2078c6285a328b4507846713d1057634c86bf02ba19a2142d3c10b95080e5ea901883eb230483a41ed8b56173a0f3cbe1156907863368dd2838f2e4c9e141c3a8c61afa0e0c99b193906f609181211585066e14d940d034905ee14d822a82130794593817b15a6021457e819b162a26ac0b88109133205bc0de868b0ff61d9c3de8cc90c1e0e6c1d786be837b05ec24788ce82f725a40e08b2d03ca312c3fc910f0ff61ef4569819b162a021457e8e5709ae4b945658b1b161205cc0de846102f63324799857302d24cba0e0cb2d03ca312c3fd879d164e32840428afd03362bac375840f15e6086c304817a837b32845968ad3033619b488983af076601c457181bd22c2507c0bd41bd994219b488b86cb1e7506b610d84a882f72cb43398ad303362c540428afd133205bc66487bf0f8a1ff43b7868b24f205ea0cdcca1033606b4102419b83362c6c0b881db1331066e5938171288e15ac650869b0cda066a0d6c2231485021698b8ca102e202144718b270aea19bc34d9447033745147f3408591c614e446681e5010a34843444085962a089408c8423133215d45a3923d010a06640b78ad282f7045c5654109821205c65938ca10436511a084c6c50d862c6c57181dd133103b64e28b2081c30154083819b026d03762bc83ab014206b47cd40a58066007c1194095a84a3d4a046c52700420dcc5c8408981820bac77640678efe11ba01fc4d50cfd00962a59124801f008409b400d820a26ba005c00b001a3c84007903f02be5034801400f801a3c840078025213a00fc84c800b017a42549e1852b04da09cc14d907b21223ec415687f0807f009484e800f00fe0034790800b04da234c14d827320f6400c7d8909100ea03740cb87e7051e424c37a84692136305c84f81b9121d009600793c30a56258c0e3807f001a3c8400585f1022e02f40129095182e42642268a290f1e375c9af874b20f606ec2dd8be10bf900969e1852b001602f484a909b089a1d2491b87a70fa9003e0068f210016003ca39909b2006002c05e9095009241bc0c88e1d1c3e375c14d9137004241ec7d881a5003e03741fe9097004a427413990910fce0a3c84986f5039605540ab8b4d182e102425a82d7213d009683d90951c3a387c2dd802502ae05640698b311f990096024852b182e0fec2268a29131a0efa007c00d1e42))))) (q (q (q (ReplayFast.packedGroup 6 0x29c0a3826b026205d42bb8135014e003c028826b02e600845708a2504d219bc44e937d038e05d43378577026a003c0b9802115c2289444e937d0a7213920d9c63d026300240d94051826201420e3c4151e5d04c605381470a76181a028c175001e029c27e85770cde04d402881f9028e18f4477926326fa4dac29d81730a56071c09881171a3a345c2fa8c7c838f0a6c28c825303560dc40e393be85bf0cac24841319ea2435c09890d082eb05d405385391399014634c80510db105d60a3801302ea086634e8a1482eb003c053813509fa19bc477863d17b205d20d9ce7b04d211aa0bac4fd0a521a9450a4147801e0884799814702ea15d409a90f10a7238820bac0a70df1051e00784fd0d3e4aac0a3802d006205d436c8251001e13f434f92ab028e00b401881750db209aca2c417584da094c445414789fa051c32e80c31bae1b640ba83690a6d05d613585ea828f19749db92b51e664d5c1b782ff04da17aa007c00f02ea14ec0a3896727e905d6291817302ea06cc166829b0f9906ce0b98e3d014e19bc10c829b07ce06cc35786d911d20d9403841b38366016409a84fd0cde1a741908151026a1a7446288ee843305d40d9919705ca2a9a0bac00f014e05cc27e82190d3e14a420f835105be1a641f38071060205d419142df85420f6c18682c5059a4abc14d86dd0c661bf43dd82d301d2452210cc1b302e6003c053853b1c7a08641628389026a23bc2f084fd0cde051c3aa832104e22d2210cc1731c7a06cc09a88ef0bc213f43378f8d014e14ec007821921e21d541c4421982a24ee41bc41b3814e14ec30380a7243e06cc00780a70a7608620d9c1b3001e051c79b817309fa1d5424091db026a14e4053866f11de29842d98ded232e0b14253858f07d627320d9c173026a003c29c80a709fa19bc16f8a370a521a7c90f88ef065a06cc00f8305283a0d1a16fc00f014e14ec09a82df0433002410c42df8cde175c477421982e613f434f846b0a52014c24041b3814e04d433788ef0bae04d4477800f014e05cc27e866f146e1054240801f065904c607188d6801f4d5c29380a70a7605cc0d98131001e1a6c34f8219003a293435e42198cba120436c846b06d217ac004400f826205440b984fd0cde08642ba8a5908f6003a10cc3170d7904c60d9853902e6029c098848104320b7c9be84e517790bfe36c920b00e10b7e0b98481014e04d433782df0142179459d8703243d0b7e2bb817308ca06aa10cc1310aee054c0a880a7026a13f4337869b268a386c2ae83d324c621046f69196837f134c9be8435099227620d9c173037e04c4240848304e205440df813109fa05cc240848324160da410c8e3d014e14ec09a82a1059a03841bf88590e121b7403884730dfa06cc26182df19ae0bfa1bfc66f06fd123657d844f1649120e0a881731c7a029c29d813509fa19bc36c837f8da2181a0dfc0a70a7606fc1bf838908f715d4526437f82a2003a0dfc56914b1029e09a8173029223bc2d5837f044638f423d81510fde029c2e881bf00aa09c45d641bf826a0524477822302e638f423d8151014e14e40df84fd03c214ec62685290d4a28546f3447b826a13f40a481e1044611ec626883d0a764fd223dc135029214e40b9822306fe14ec27e866f0a4a4bcc69785d104be0e0413883790d9a338c1e5941c86ff04d40a488ef0b5a05cc27e822306fe10a423d852900aa059a23dc53b0d4a15d40bf93f486ff04d427e814903c223bc2d58173044638f43f7853902a22d24240853b06fe096c2e88c7118d2149c51a84e50b210dfe1118512865b16cc1bf8317803a2b9209ac665026a3b3418b42d183260b42195c00911c10c9613d836105010c5e37c8135065a0cac192866509fa15d49f48493028e00d409b93c925f611ec2414135826a0cac196831700fa00d420e8661014e1be218bc539026a149c29183171e6e38848b6431786560cb409a91cb02e6149c29181af0a7613f45d281670446139418b8a3517ce223a18bc325062e123209ac32b02e604d2249c17309fa027c3aa805b02cd1246004860718b9123e2de8b32891b045c4b3868f040e4a2c5774483865a4e248d24481853624e489b447598de076c4ef4471a77e4e6c0c2446f9dce4fd410d8af0888f2774220cda11b461aba21cc985148d0d36992834d0cd110be06092c2837b06f44d18125130d101e30f8d0e876733545e783b31831100e5f6892f16450ff620a827114010efe2fa867e81472d1c05142eb80422c6a16ec7b1077e154416e42db85d60b6a10cc87d04310e3e010838e87f30e1401083ed8a76026a1f2c3830db10f0e2b993f6874318ec8bc436b8d36294a1b1c40311850d7e0089264869b043c1b140239126008a1a4c56b27f500ae017802a86530424595405180a222da085c66f02150c2613484a0852f132ca0d4293824e124a13ed2f70ca24d2a0f7c1170d1d06c693481890337081c08c8ee9189905fe111819f040905862ff91a282bb1a9c35288a2827f0cf41b38328816305847a840918d2a4052011c5750be500460118091002234cc642849b2831004604883090fda18e436186bf1ce60044a3381c91361004600885050a890246048801101621f5c42340918046004436186bf0162159c0c08e170122199c2ae946707c2165c642836d238e1512048c0231ce6) (q (ReplayFast.packedGroup 6 0x4481c8546892b1254612428d935e0a32063ce51018d128634084f2893f07bc9ad44998d320e1429f809a892f31c45c0839a892b17544af4493a45a1afa248cc231551110e6588b1b17c6049422141ed884207b2241c88d08a20cf223dc455089a3d8223bc24b27860de223ac61b17e911ce2b8814912290d0e934834286e30dc44a1441f8cae19b477e407380e61f6a1f5c0731b3d0e7e039871e872301cc983414580e605121c4c07312110dfe03986ce86e301cc369436b80e61b5a1a9c07323a50d36039921c868f30145f143418a8e003c2a4432d93ca434218ec6b106390cae0e49212864b1a54500429fa83a143c14f432383764b6218fc67f0a7a0c7418f8cc31d520c8621e8cec863f214467f431d80422c5433f831d195a104c995831b17b90c7667f853f19d2076c50686c10d322d3c9764317941a0c269368cac860b2a6c30f8cf08603185c67c42ff8d161fec8c9830106760c7417f43018d161fec8c99269136649b45e142ff83ca1a2c3fd919324d22f6c30c8bb885bf03040618c7285a3187c58842a9840a4c2c2fc839a854b14d4992421984320aa41568e36843337dc1528dfa83ff3a2c5b082a9210107e635186ab07e6203a0fbc49b2805071e407834c8367079477341998ca21eb20a3d25914f904d61928668824f02849ea40dd8232037203dcfa901c20f4a03ac107135d01ce03a80730d1e07940394075917600843fd876710ba0424039c07311a2076403a40778eca4a7203ac83f12ca01cc03a88d103c624ea03ac07500ed01e600892fe80eb0eac9c1807b00ea01e434d8859024e35d409a8d82824f2164545869b0142049c9dc829f00e20354986412790b247fc3c5407780e60084363853f0a7a049c03b886e824f220409281c7117501de03b8079119223ec42788a910ba07fc3b4820b0ec224047bc8b1d112101ce03989650a7e004c09383a50ae605ec03d807927061a6c42c86ef0e0a04d68e6836a824f01cc4b28127002604d40fc81471042212491181230ace34fc43b414783f2049c29e86cb028e0e8c0d981f70331051e03b8075103a051c42941f9923621620fbc66b0a4201dc03a81251a7e0d0441b87b30e4a33aa0d9c5712445066603b8075105a23ac0a3c86b19d504d603989650a7e004c0a3886e824f004c29f812710de04d40a3c8310242071c4544135802614fc1508146824f0a84009853d0a7e19ac0938199104245841d2857302f604d20ccc53d0026049c150853f024a071c4128147874a15cc0bd9383026b01e442c83910ddd049e09a87210eae1ebc0a381271a61051e74c8872826b01dc03a8123033101ce0a3807312ca00840d98135110201ec03b81f70ab219342a9855703f2150c490927303b620d20fcc07b00f214ec48691531152188c42e876b0f0e185448141f78f8a1dbc42e8ea9129e07dc455853b115107de21e88a6826b01dc03d80791992145469f87c1081a1e1c09a812310420e940fb88690af2363c59386990c2e221443d8f1f0e76253a0fbc07b00ee14542078866836721dc0d989110a7623f409288b1038f352c42e41b390ee1b2403b8079036623f446f88b110ba07fc3b4876b040e1d5c3c1818903b6046441b81c700d624b430b8926838f15dc03d807511da135424c840d288a197c29441b39c8622c20a3c073127e24940a3891309f201dc03d80210ab22c6c3e2876f10ba2f8a0a3c0130a762c6c6588135824a34fa039c13512ca1b24335869b00e625ac49d88bb028e226c01081b3120e14ec00141b380ee01d4440885d078a1db467b883e828f01dc03c831f076e0e7c3b4876f0eae205c4b0891d002614ec440933d120d04d603b8075004204d40a38883117e21743b687230366210c67581991216046464281c70cde15a48a3885e838f187c4a48621084623da0d9c1b31292185c4ae41b3874a1b1440541478cd61b141e281db107d04d6010807700ea24fc58d90a5107644ac42a8896826719bc2a4413180321832053c0a10df10146053857702e606a4028800f026604c41e84133828e04c609a80a702e613f459b8133025604c40d9830d038d06ce7158236826314e42bb8527014e12ec0d984e502e613f459b80ef025614ec715813103ee34d45de41f79c56149c0fb921f0a7215dc29380a7097606cc272817309fa2cdc077853b026210520fbc135026604ac29d84fd02e6029c59b800f0cde0d4c8ae8035065e4d1c09841c7801e05cc27e866f11de0cbc0fb9368836702840d184d2828f149c29c81730aee029c27e8b3701de14ec028800f071e040c5a290c51e8e113c60181e318dd03be89b80ef035504d6053800f09fa1a6c23b807125f63142098c68d0c0d029e007896326ad024e89b80ef035d014629d800f0d3205cc02881030d8a29844b38223001e0144081869902e63652028c46f09fa014436280a70cde0cfc34c81730d8a29840988093061a4672098c4fd061a0b1c5d392aa814f014400780a7061a1a640b986c514c214e401084fd0cde0cfc1848e8108ea49141a382c91fca09ac20a40a78d3205cc02886c514c214e400784fd207204e46288a3509ca0fdc783907321aa0b447e040518a72379a007c00f014e14ec09a84fd0cde051c0ba8051043218f451b83812256181c16f4051828e003c053853b026a13f4337805104d606cc028800f0a76) (ReplayFast.packedGroup 6 0x35620e5cd5d014b097c6a2406780ce00f401c8089050209ec125808903f1021e335866f1a5a1512033c67f089e19ac33785450a5600f42e980390112021c12f80671cfe394c7498e2305aa03940db84c30515019e04486ab00cd021e73486ab011200e4033c66d0cde10ac25382cd25a900f601c82b11aba384401e8e8901ea019a036c6ab01120204354865927ce19b4335866f0ce20e6425d8967010d019e0db80891cbe0b5407281bb00da0e4437884c5097a1d3c7588ea1055e1e6c72340398d4600e4128826b0cae17ac33580671a3a029406684cb282218fa052c9511311019e01c81cb04a209ac32b805f0bd6082c206866d0cde19c40a381e5019a3a846ae8eb1097a0ffc2a0849f08564a643fd8489094e02943ce8d8b0542256403387c283bb185c0ee41cb807219fc13581ca841719b43378401093610ca01ccd450072095473c81cf88aa19fa01cc2b51cd235140448e4d01ca19b4337867100160b4c13f89cb2532122424d820b014a39b401c82a1097a07140e781d30fc10b9622d867e856b3514148c44f0cfd082e73484a71af506ee03481bb05d9072e17b81bb889a11546a641338cfe1aa4336866f1d4e35742258e9708560d2c57c805309590226044890481eb1aa435586a30ce235740b28163050600346ea408985ca03d4044831304ae096c73c87eb041606ec35586a30cb2133c1f840f58266082c32b867f0396032406982b501ea17aa0e5c08911720314099808906260c2c35586a3039609c46a283f11532306a0e5c20b0cae17aa099c089062619ac137940d039604cc14d93d483971aa433686ab0d4619ac33786710276111a0ddc6a31289022610581cb11aa23d4044825b056a022433f827301eb09c428540898396082c46a88f501120c5407a81bb05ca19fc4078e791ce211746a240898cae035404441bb91ea235432b80f903764ebc18a41cb85ca082c35486ab0d4619ac33786710882231c1eb81c903960e3c0998dc50b3a523c0af92fb05210b861708dc487af0c1c946863707ad110622082e5101d110635186bf05ca3994335810316890f36335813285cb0b940a980d104161aa432b865b0d4619ac337824b15aa4dc413885e90a92486c2ce42e5841619ac12582e502661aa4351859c85cb1aa4336866f01f20ad40648a5709d10ad632b81bb0bdd082e10582b18cd619b4303429182761102105c66d0cd6082c324820b05220ad433580cd05610b860b18d44856b19ac33680088563271c75842918a1e19b43358291152e1fb40048e79099a09bc1e681bb0a190a463358291041719bc0a3866d0ce207940668eb10a260ac41728e110a2a146452483511cf2187430b8b270416095c1c0826f1c5e357417092350e6e49c43e18d8b056a3c6228ccd110c4a346228ac66d1a1e185c68d45138cde051c0f280cd1d6215040f28e470c1619c49498b268a1f19b44a3450d9e0619fa285cd4509e7114c73844df8cfa0edc8bb44d98042000a0cdceeb03363b1221bc29b281a2f321e1c6cb02920f0a19bd3b1086d0b7e388853d0c061e4a0eec1dd197a16d490f82df082600845938ea926560cdc4df42df828e348a0eec5b51bbe3a0c0ee8d08828f0b7c0a380a709ae304c65881dd13e9135e0109293021113560108630813b0274119447588ea298a16fc02105fa06b40b8c0210d0e0ca49498d1e828f051c0b884b90d3215cc36193f705be487a266c38f1cf10b7e0a3802102e21a642b986c327ee0b7c1d5834b08564f346cd42df8d32051c2b986c302e24fdc3438021075612ec0088f8705be18b43038aed082a0a6ca0681ae897715cc9a941718042051ca15817114850d0e1038342828f133436180a70976008434c8147075a3ad2266c4b903de1fec01084bb0212133493d861f0fc62a22266c6872089051e0a384bb1295051e01084bb12ce081c0a381ef0ff6464c4cb833a828f12ec0a38966899309ac09f44bb804212e408b93b310662a5c1e581731f0e1b0c2b88e6f073246142ce43998ae2295a04ccfe10d860e647c380110c5a461404c8c8711b1051e10381468973029c08144b5804204221e3c6990b7218a2192c32508290c4698d86f883ff293c51c8a7710ca25ca08ace8b03fe2ebc7dc40a7814e1b140bf912b02290bf6343942b065104564368e2d022a1b142b8940518b5045643680a7022a0bf4336915306221f4458c4311899a0f1208ac1150e9a454a08ac0a710da209c3438311022a1522188c6c5014e030c06085a918cd045633680210d320e6c11282172702147c9c540a39e5a0e6c2ba8c4d0846028a053d2d5014e0c44362830d0229029e18880a706220bf4020830d078e0e945d391df059901061d285a700810c46010912b143a0c443438009126e2884010810907e71a3c3fd91931cc10d2650e8687021224dc5878a2086234b544a383a306923f84362831107e6475c63586f886230c442314349a5aa0084362912b143a1a641d18b1914c20d22254cfe109c6118a20cc6870c0d0f16010869908324a121a4c967040e0d221cac0110a8d0d26577925906910bf625482fd078a1be21acc1e512ce081c775834986b22e0a17ec6c50ad6451c72886590692157c35f915323ae0c4417e83951bd112a61e292d486870d0c52144a38d0e2d7c19443c5878a1a1c0088548878b1b1433683c50d0e))) (q (ReplayFast.packedGroup 6 0x60e01c914682df00e43574167807219a20a6d05f02c63d620a3c361103d04ce58581211409047e71281570a0614a2053c039087e05342e3858e808f0cb433f4015802a008405382070446128a00ac0a7040a0054023839b18d2224c5c04047814e081400a821b007b008417e4015814e081400a81e50d0e0084194803d03362d0a00ac021002a1a1c19489f5161e2daa00ac021014e079410284891dd212e4982868910021e143fd87df0d0e0ca44788a2b134e289c51883191dd63b142d282390c4a177489e8047023e395c0f584f709ea0dac00a87450c364a8c30a41098ad6000a053c0a70205040601c92ab0e65029e05392d481cb00e48b040a7814e004c1a440a7814e1a1c2a480510a8d029e08081270ae61b2c05380e5023229941868bdf13f213a42ce40e583ca04240728a1d209e2faa093c0390d960e8c093911f01424bec54592431a2a059a084ca1d014e3462080c0e5143a029c0f28101170e0fcc511410183ca039408083f30072039408083a302121a140018571228a246c50e81e5167a05bc53a8def04ea378a084ca1d06b104060f28a1d134a287c18c8c4b0ff61fe488780390ece19cc1d18685136e000c72b9001076e2d54308854c81cb28740098b20818f060c06340a58cfe468c27287b88147280433f4089953a0e1434e888707d9000e1808cf10006022454d821b19f5022615092ec80d7104c33f4003800607645064003800630a201ec1e518ae01aa001d2ed06020394044800319fa029c67f803d022e028a044c00319fa02242398967040e029c67f8673007a045c17f40a397ae2824090904e811333a401e800319fa07bc3fc910f014e33fc04480a30d6a0c0467a8b9d19e102260528593000633f405384c1007a000c67e8117014e33fc0f8842705c6022415081ef10061e7c3fd876700422c545ee8a0d0636413c9bb83bb09de51ac0c880eb13260e72051c0a50b26000c67e80a70981022608080210212028c0444109a52e2c9a080c02102022a6c01e800319fa07bc3fd8767014e33fc08b861f17ae282418d904f26ee0644155839c82030b4451e40e5800612d467e40a5800633f40108109007a022400783050147000c67e80a719fe19cc01e811700420bfc10380a312cd0226001831719f9000e01e86c90112000c58e867f17ba2834656844519e1000e01e853b00060e0c3648b1d225624c42608e7707f1000e0108b15007a14fc33f831f0d621b2458e8a9d019a008409d853d070602946d1901b00061e546568839088a22ca052c121024a27aa01ec03d014a33f433c8cf0814b00f467e808916f628340f2819b061102260108b14807b008458a803d0a7a331c0448c2b16f5022601e853f195900f601e853b00422c54044931b19e1022633f8b7b195a0c64209932a807b331c01e8cff063a19fc754931b064100f6044867f03b610f401e408980422c6c5038b77063239843a9875d09be2f8a01ecea9141500e601c866d0cd600f4303827504c209b42e98088807b00f401c80690d5219b435586a30cd619bc338829b2522002473c82690266234c14181af0c61022601c8089053637fc726800b06f635ea01ec03d014a00e404486a90d5619ac337867104d20a6c0bd82cd133603940e08d931b3a0ab455c403d807a0f32032ccb1024a2c6a01ec66f028e029401c80890d521aac35186710b3a03dca06826904ea097414d8437017a0b344b38065095e3f8c01e89751b3a369c1418d931b2e00042dd828681eb03dc3a640a5814a39c433f84510112393401c866d0cd603d473c40a580720224726866d0cd6029407ac26d0c0e37fc13085d300160dec14d8d7a814b00e405284871cd1029673c806d889a19fa01cc67f014a01b401c80890cda19ac33781011aaa34ec0d98d4d037609ec69b860703d6174c76d837b0e7e34a495c896d1aa212dc1ff80f48377040401c8d5508a23b4a0d9c0390202112c6aa41018072114c080844f1d1d040601c845308aa3a9c080826b1ce10406336866b00723a9c30385d300da38a4052866f1c163b7c1bd873f1b0a4ae44b68e9b07fe12f407ac5450a561122072c66f0ce204ea036c03901ca01b4286825f09e619fa072c06d0395029601c80891cb23504043c4530cfd01b60e780391aaa019e228867e807b022410c8d771ad60a8c6b94039807219ac33681b28073019c33f803d00720224336866b0cde01b4303884d04f62adc57c81ba80db021c036803d0072022494881f9176e09dc77f82f302020b82043c06d245600f2036c03d0072022433686a30cd61aec036884d0c0e0d6c1b3808680db029435186bb00ce19fc01e8039011219b4355866b0cde03d430385e30ba60d6c0368e19089e130c07181b91ca60b642158e37094e0b34548406d8cd619bc2a4806d0ba619fc33686570caa03941058df30372113c26182d31c0a0a2c215852b0a6212a40e38dba8417039435186bb099619bc0a3820b01e6118c407420b81121aac166820b055a35bc16981eb0372130c1a9420b8cda19ac55640f58cfe03d40dd40a5807a029403341f98cd6097c20f40a59cea05940b18daf25763742033cd5d1ab202940dc866d0cd6357430385d3007234dc0448d411a760dec1f58d29097e13746a8403d80ce00e469b8d490112350401e85d3036e072c69d837b07d634a426e8d51097e) (q (ReplayFast.packedGroup 6 0x11d40d8c1b10651068606e868714420ca44ca8c3c83230aa41028f2d1c7e125a093cc8500050476321816681bb270425a8a4903de1fec3b391931566185c08e80dd17e9047608e85b51bbd047630b84b5149207bc3fd8ab3023a003c3f18cbc823b185c66e811d149207bc3fd84b50ece464c55985b50c2e2fd406e8dde823b29240f787fb0f3a19fc77a84b52326185c65e811d0232049a08ec4b50c2e29240f787fb23260474093c18917e904765248117096a06440f787fb024e3214206864f0b6e082410686172326047433b87f9221e201455983330dc213ec5fa822f13a20e8c1688d0919ca07447fd852d06d603ac1cf41918a56049c343839513ad049e25a8a4903de1fec8c987f90006468493481910b6e049a0c8c19114922acc0078580832329240f787fb00061e7433f93351a25053e2ba93e9002d04f632f82e282731574001412f87a6000a093c677125d03fe5cd89668173103c33f40818786049c37c407d85fe51da03dc34f00f501e60178c6080ef19844de8e3a80df01dc81b40578cfe163c0dd8546809b15c40d94041a19e432c2a7907080730a6c03788cb0961004602080390cfe0c94008860500823e0c388404180221814388853d00822ffc01c867f0a7e008402685711ad2120c029826927b1013601c80298d8e1672008c0390a7e1b1c014821100720e34881867f0022303413983fc802348cc96c8a97079200e4473838d155e00449b084ab062100a601c853f0d8e084401c86c722a200e433f8029009a491c192404d8052008429f813b00ae1c4429e804117fe4b6454b80390cfe004400186c7177a04bc137826904ba16742b88079009a03fc3978dad0bd60d1418e8631133a2ba44f0404d804204ec4ba8a83009a267405c81fe80f300e4363859d0ae201e202bc0390cfe14fc01086c70d2a16748a88571085604ec3188c1080830e1496c80410e22177c29e80390cfe1b1c58e8a5500ae0984425832480af01043328f870a7a14fc1ba8dd91c4a0d2c02b40418d8e00e429f8041163a0842020c699004214fc01c8041070a015e01c867f152e0c9414d80290d8e008429f8711182209b41398a91022a45444ba40418cfe071c9e69477064900e601c86c7153a015a01cc011007214f429f8021236a44ec96c84cb0d321b1c03e866500820a0c78888608083008409d84cb152e166434c8041020e10242cc81bb01ca068424e84af09d10106010813b152e00441af932d08120104257928080fb071c0b3813d003a0cba01cc03925b248cc54b867f00520044001808109c604e403e87f5053613748c284690656139c34a833d08aa053a040d2d9099600e4008808104ca23e40d28465070a139a040d2d9099600e404082652461053e0a7847b0a9e105a0a7c44d1eb904e60d280b500fe4612040ce5d08c603cc9ea404d80422a3c65b8a3f1c86297a01cc0390052008434c9103075a06ea01cd2d90996180c4304029809a00a4134826d0e2100a602682230a7e008402680290b321a643638191014e04ec008853d05e619fc10580810d2a00e416f813907d222d40a781651e9100e601492d9009a14fc2cc86990d8e0644008853d05e6082c26583990071082e010869908560d2c1708399074e0cba053c3ab279d020604080210611020629f8021027619fc0408ee1089e4092040c7eb00521b1c026859925b2132c34c81910df200e61d3803880af4b642658860805314fc02680210d321b1c0148573075606449e74029809a1a6429f867f0d8e00a40c8805705860afc15c8571233a030c186867f0a7e013434c8325014e272c0e58251103e2182014c04d0d32004429e853f05e619fc04083250856017c1a580288103088c026c04d061e013404080110a7e14f42b985990d5a0b6c34c820b053e0b2a105c67f05362c14192408186020204160820a86031b1c06480d306461672040c67f0a7e1b1c0408019005a0be4180842d09d20c92180c19f0731020616d80d71f0e0cac04083ab0602008429f813b0a7a2ffc33f831f061621e418b89f4863f008429f813b071500e60088039095d0c761b9867e860309bc1398710809b0134163853d0a7e48cc0088300862f26645018c2b134d0c0634c829e85bf14fc16f40818d323722026c67f0102166429e85730ae201342b7830106190206040853f0a7a0a6c1808265062d0c0600886c70c0a2efc120830104f50c5e33f829b061b10ac192408181021b1c21a8183033e0a6c29f853d00221b1c18686950c0609dc18083a70b390c36010853f0d8e3264186863100423284008800307420ce45c7861716790c362fd8c128617008429f813b06790c2629f863084cb03cc13284e881bb49a40c4820701b90c160088002807300e41e2430180720f1a09ac03902690a7e01c829e82f300e40bc42ff80724e4a17ec03910fd0bde01c841085e700e423e42ed80722fa2171c03916610b8601c88da85b300e45a642d5807227fa168c0390d090b3601c833e856b00e41d442b180724e72157c03913e10ab601c936a855700e47b9428b8072267a143c03907c50a0e01c8af4816f00e405b42398072370210dc0391c69086601c8b5a841700e4a0041fd807251fa0fcc039223d07c601c938e839700e458941c780724e020e0c0391f1906ee01c843e836700e48a2419b807207f20c8c0391269) (ReplayFast.packedGroup 6 0x5c042801500420eb401182ab1391008e0b881ef002a021401081d1034217da00bc1ef0ff6464c0f28015802a136c4b34015807a021400a81750046088ca1b80470d861a9c1108021168e15d400b888922da084c884803704d6098c13482510cfe1054374852700ae01842ae800300f64f7c2cf80fe80f709a406e811702e21c6c09b84c90b060eca030c3e71fc60b2202bc26904d6094406e81170bda1c1c38d81370d661322023c03d002a02142ba801702ea1674a1b40178046088c01b826b007a021400a8175286e0944110821309c6138400b920727be051c4a385ed0c5a167c99180ff08ee038200bc03d002a045ca1b808500422d1c06e826b04d219fc10381ef0ff6464c2ba871b01d644248b683a7026e011c00b839304f20464001833b0b062c1a023c26904a200f400a81ef0ff2045c2ba817101ba149c24d84c90aba0ecc2998002806f00f4042801502ea045c0118223286e088434380371cf6015c27181bb226e0af40238f51112a149c0b2886280af00dc0118223007a005408b808502ea19fc06e80571d3e163c293823d0536080a02bc03d002a008c0108085168e15d44448397006e05d4111943704964dfc04c83af03a2305431185ec806f00dc0118223083100de01e8015004608840108085168e15d401b888922da05d4111943704aa0dd404c93c3018d00de01e802304260884042801502ea088c01b814f04aa09b436c8267286e00845a386870b363b3c0dd8607056e251c97a8bcb22da0e9c03d8f66806f095400a80850e1a0852011c03d0aea008c00a81ef10021de43fd87bd022e02140ba867f0912144406e8687021603ac02b801b006e109404f8341096212bc26884e308c2181c09a8061281a1a0c3aa8003031608f41fd84f112a607d420d855904ba1e040b6837f0605018601e8425002a018408c81fe826b021406e845f1f9208f40348193184e4f0c83c40eb922e10f44a04057807a0054011810b0aea015c08b8687068204d40758607027e0504907846b14c20acc16086470b3a10343438607002a07bc4008779022e19fc06e84d1074e117c1058165206105063438023021600f43038135002a0d042ba805704f636fc89b413f8d0e008c085803d0c0e00541a080570efa0a5c31f413781ba0214010817e81d71a1c08580230c0e021401e8023069e15d4860803d026a00840428137020e041428f8023069e00545a3916d0d0e0d042ba811702ea19fc0b880dd08d609ec20a82fb060e0e9c0e6889f075e086400186e50b3e03ac60c4135807a00543438341004202145a3810b0046045c33f8243048e00d409f8135069e041408388e104ba0d940e689fc827f008c20c4135807a00540858023022e02140ba867f01ba04d414d825d1f8640640cb823c826b04fc0108085007a2d1c00a82432212042c011811708d616cc09a413f807a021400a81750216015c01181170cfe0374343920f04b6095c36c832d05fa08f42938bd510c5042e01e8023002a02140108947021604fc5a3916c827f00f400a810b0cce008c08b8755023206ca085c0150046251c343810b013e0d0401e8575084a12c4271801f002a092c0428191247a018427f814128cd042e01e80150d0e0d040108085168e008c1258175027e08dc085818b0132031a0bfcaff144504fe01e8057002a1a1c1a08085013205d4011824b00f611dc06340e1a8ce000a063c0dd03de1fe401e81d107a6000c299820c80f700bc042803d02e2005412585750ec64c8c2f7859f01fe000c0638ac90b3a2da424d814e80af015c34e803d00f61074212801510ea008c1b182190b3e092c8b686a7010a05d43438341055603849e183d3000603fe06e820d01d707bc3fc802101ba19dc299840281c300f400a887500f6109420e916d0a4e1a9c34e805700460d8c24081c10496045c56a8379075e4ee41628271027d015e01e8575010a00540ba807b084a1a9c07f869d0046045c33f80dd0d0e149c1b1860701c20d0402b82ab037603ac1f382cb1fc6082c38340eb8dd20cdc08b8351010a15744e1813f0906059482083691eda3c6c7958f0d01d62a7a070c03d084a44da03dc03d002a038412585d30d4e03fc34e8023032206b46b3817f0d4e1a7401e867f0aea021401081bb0c6a01ec25583fd091a2f1456f9285115a06e425983ea835b00f400a824b0cc6199c2f78799099606ec2764191807a15d4a068f37190a0a6c91e40e1804603840bfc03d002a02140ba943681c30054353869d022e19fc06e868705560334105860703760fba011c03d002a0d4404281750cfe15d40108687048205fc2118149004607b463886a70a8e147c07f81bb17f23ea43e88a0107fa12344568bc500aa0384074825f229a3f3456f86fb09660b4c3dd91d5071102160c8821125aa06b401e8015022e00842aa80848423064406e8bea841b37c466841818302000a105c5191a1d08261d580a117c9081627f8002832306b401e8015022e00840c88423040e085c114814f0232465404241b381ba06ca0ffc0dd022e06ce01e802117d6215c04241ad8df206b443641b1807a008434381b282e300540f787fb232605c401e80210d0e11d40d892d483cb00841a1896682e300540b8803d001e2ff20b8c38117a100f626b81e5096a00f442b8bc6807b00f40b881ad09a9074606e8d188367)))) (q (q (ReplayFast.packedGroup 6 0x180c29281e90a7e04d418992c70346028a09acd5f02d5045e0079465264a14a2040c017071a0202085c067010e07947b1410985223db2048c0911e11040e08181cd03823d82081cf6b05ca43d2040c0170d921a5c00b86c90d2a0204a2240c7a1a6079486e4041818e0102080c1011ec207947b54101810e0a4487a4081802e04042bb86c90cbe14a47bf80808203005c2bb83a50d92363c07f86951efe02f436c40ffa206005a075c01717c60ce464881a701cb042491140e1802e009c39d40dd82c2005a063c2910b890216301801680df01fc04240578cfa1ae42c1812e809b3ddc037858302d204ba023d0171c4a4e5201ec20502e9008e08481ac802f00f40118057008e052402680c7002e076c06e40d58212060a019c033010e171205bc5d50bb23d4c00582f5015102b666c85831a0d027e04f81cf00ce3d3204fc2031ea101ee0f280871e91016e01c901080af005c085405585224312007c53b001e008a028cedd039e40b2007c53b001e20f401e400f801e016c02a8893084601449d5810526ad014600780510e1a0154211853b09fa170c13688af04d61b640f08117019a03fc12a807b0129015629d80570446003e007935680a314ec00b400f8a4a003c27e8e1300a205cc0f68055084608c44b183f5237a034c7e684ae80ab01440b9809e80a3149402a84230852003c4b183f5017e00848a680511f6501566b8800f1c260414292891f056234d402a8bf307ea258c09780d30b560d74257809f8a76015a048cf650a9e3daa007c53b001d02264de82010539003e0078046810b020c0d0403380664352030d029205e153c7fb4003854a000a00ac01500c2011a040d40d0db1018600a806080f70a448694015a636005201bc0372031005629f838d004200542b983a502f6356c23686d9050d00e61488ed4802b14fc1c68021002a1b2c1ed813b006e406401c9011202e383426181b905223b54923827304da0984000900b1ffa0ef400540398a7e008409d838d002a00dc80c842b0ae201ec04880871daa00e405e407b8a7e0d2c215838d002a008409d8da30a7a121c1cc84d9051900de0369011039e019c76a84872029005601b8021002a18c203bc1991c4d01c60b68138806f04649ea80810d9615cc2ce83a5035203940b48699015a477403881c918920f0439a807724361c0200ac1190a7e005401b8021020500de29c856f27aa0e9414d872a802b008429f81190a7215bc365859d070200549e19475054a056c0978529017e034ca478221016e0b5409f8134802b14fc08c80210a7201ec7ec8663040a00dc04280150112027a042cfd90d96197ca2240378a0615bc08c8037074a0d7c0d4407b8702046429f851d00f61724011407b8d9615bc2ce948f040e039403d4015802a160c042409f82ca057c77c40999ede30ec786408984d209d42e6802280f7008429f8102806f008401b853f065100de29f81190a72008400a86990ade048407584d900f6052c0118915026a1a642b78915278a14fc075853909b20c143658037044a03840d984670a5e2a1c04c82892091021604f8121010901e605e82690852483c14d80c1209a0b1c977403582be4152019d0d90a9e41ca013c7eb0a3a16a421084290be2468c1228035004e059c0e3810f245e20a412984e6804f1a747884009842214fc5508211001214fc10c80271a560222013c2110432085411385770be2002424387eb004e035406184cb0bce197411b8f8900f23aa42538e0323b60c5408040278422086410a82270aee0024243853f0fd600cc32e85b1046e3e2403c84a709da276401380c1074a476c14c81018aee14fc08081f314da078c55240338422086410a82270be20024243853f0fd6179c2f58033033507ce0e78eba833707cc1dc82070336059a0f9c41d09c9066e2bb80350226071c03c84a7034900ce019819b03f607cc95a86db18a5089e00487eb0be21ed4884422187c21c4a10cc2110be2440c108853f05e10856108853f084a1392108c023084600241208056840f1a641f083d900e105d60ba8138801308441038aa10011084e2bf83b504f908462f89103040e2a8410a82190422081c550920109ca15d44f6851d0a76084c09c84f90b064d2a10cc21106a2081c1dc86c11011085662183bf1879084e66c83bf19a50846103821315422e141df82108427081c3f585f10a76008464c838509ca1a74211809a84232e2c10385f124063414106c1e31885081e29f8009084600f2101c08721b507fe2a286c703ef1a5c2a241f582da000a0f7c43b0cfd0796225867e83a3116433f41cd88ba19fa0e0c4570cfd06ee21e867e8367152c24241b18a9646920c5c54b0315000e2af8002835b158400141a18ac6000a0c9c5650005064623c800282ff15b400141758ad2000a0b8c567000505b62828002829f1a6c0014147839211c20a0c40103ed04fe30d8036826f503429485428267008434c81fd0861005600a8132826b005421c4117802a3472085c015044d040e00a85a281ff00544e340eb802a2112070c01513d1037600a8a2e818f0054685409f802a2cba04cc0151375021600a8a3280f700544d44061802a00f42398ee680af00545404047802a2bc201ec01527e900de00a8d2280470054773401788de00560b88103002e07bc3fd9193002a06c200bc17101ba) (q (ReplayFast.packedGroup 6 0xa60898044803b0074072811303e609cc0fb401d802206b414d85730226008401488d301ee08ac89b8dd7075600748a1822d053a045202ac0551e8d0b2e86283dd21710b264fc892a8027004c68242c580a60a6c25642c3a872002a160c23101a609f20cdc021088502360468acd03350afe2bd85831a1900ae0a1821700550af604287b48573050c14a42b789da276444c420d83c2078c6664109841a01b4084420d9ebe073c87b41c7955607e464d405d80ba04ca094c06b0172071a009c0130419005e00981288023004400b42b385b6005a158c309002d0ab624c80168557004c41542a9802619d214fc32b002d0a5e009876282bb004c0ae42939866005a144c9ed002d0a1e009849c8507004ca2140078026001a13ec861002d09ee009837c84f3004c20542759782005a065c0cb002d09c65fb801684d7004c57b426780261b7a132c0131301098e00988f484bf004c1d8425780261dc2123c823002d090e00989cc847b2c7400b423b80264a9211bc0131d05075e00981d68463004c404422f953a005a116c013149508a6009822c844f004c718422580264e9a110c0132381086658b8016842b4b6400b42119d8e005a103d213002d080e38880168403004c54641ff91ba005a0fdc6c1002d07ce363801683df004c4d041ed8026274a0f4c013114907860098c1e83bb004c60941c98026302a0e3c013181106ce00983d4835b004c1e841a7802630f20d1c0130629068600983ce8337004c57341998026311a0c8c01316b1062e34a801683071a5c00b4179802629b20bbc01316a105860098c4e828b004c622413f8d22005a090c693002d03f600989ac80a3005c01a80510d2a40b2028c5f100a200d412e900504d23ffc0f580fd201a0b4c13a902d053600043a087e481fb00d4137827100a103be009897881b3005c12b816081ab03544fa408d80262afc9b74003802e0e144b180028053005c2b9802880cb2c0c029834b1142472c742404f841601ac2a04045802e14f430181fe808726bc6fa85c1038d00d601080351e9a05948d99015001a028a01ac017002600840328035202a013ca06829b241e030405f8fc12176010c008853f28ee4ccc09d81070ae641cc07783ab07aa0a6486381772161010e0328035202a013c90790bb05363f04a0680d9008641542a18527219a0114046826104da002c84381eb06f60b4c75f83fb03de051411d408d80ca00d480a80430a86149c866806d21b5010e00b802100ca00d480a800f0276010c34b86a50d4e05ea021c0170042019401a9015009e483c85d829b1f82503406c800f28ee03f429e905504c209b4046800b210e43340f5837b05a6010c1fd81ef028a0dc2032c013002e008409a9015027e003c29e80650536076c0f18fc1025203ec34b826104da09cc090800a827f04fc0108135202a4f0c14d8175834a18c209fc01700264f0c01081350a7e0a6c0d282f0826b0414a3b800f1c4a02fca0641138a7e005a075c01315c5039629e801681ab004c0ec8c1280c70e1400b401585e2004e00b838d002e03ac009813f01aa044c09a80210d9204ec34b86050c6200544fa8a21144e269c518861f00d619ec2d083191306368c8088739085613d40724015802e1b2400a86970c0a018c0098d1300d6185c0098021022618c428d87b30eb604d4075895682d707f452840eb802e044c0758d6503b605aa075c01702260084009813b02ea368c6b28015026a03ac65841758026044c26a4167a10a0a4478940d581aa076c0b3416b826a008400989b9144227d418d806b0c624a1a0b3c1490226377a0a4d2df002d035600b80110226052406a8a168293035400b801102264c6c6c040d5802e0524008801317c604d465886c9052603541884149802e00440898711029218146514149802e004c00881dc8287181400b410d8362142408685368123026403380908227005c36483a507ee044c139869680572be40154113802e044c00a86c900261a5c3028139885613940514047808e05947a74113802e15e41d286c907ee0fc4010801302f61a5c12d81130d32053c1f28c4911d227e40d491b506b9044e00b931b0d923dfc7548013002a150c01083a50af24d4c0898579074a008400981a905fe4cba089c0170d920fc41fb82e90392035c08981b102da064409c4113802e1b241f881c9055a044c15a870e827f3aa400b4135802e008498d8ca08263021c76a4121a10e1fa485d411f8afa05b2040c5830afa27ea009c017071a004a013c027002d004e00b86c91c1a004c00b80810a7e1bda07fd27b1441004e00b80ff0a4e0204009811f0c0a108c01b8a43024222f208fc017010214fc0a140ff802e020400980ff0c06047c09886a1026a04fc093804f02f100fe01f8aa4827f005c07f869502621a8429f811f05f2004c09a800f01360e8c0408273181a180c136813f0a521404281818b02d60a6c15d8149022a0bbc38b821f003a139489b80c308fe122c4f3414992fa25c44b7897712fe25ec18c85a105b904fe00b80ff0262047c09a8695074609cc606829b11a60e1a09ad31b002d04c600b80ff023e09cc34a8b96823f005c07f86950a7e003c098813509ca0ee42ba811f09cd04d600b80ff0d2a028a098c01700260204098800f026a0f9426c4135802e004c04086c901fe1a5470686051252) (ReplayFast.packedGroup 6 0x414c115805b02a604fc09d84e50026003c176801d033501c600b802109ca129c24d84a50102054c0a8800d00f601c48099017030e3a1a040c08f00d200842738043047d01ee00b802102a60034038810d034901ce14b892a80b3079485c40558112005a025d05302be4042023d05b02be406a01fc03f14fd00c600b802105f2026a009c20d0376004a015c1e303c100a60438090803700cc0c94017803600840148017026a00ac01880e503060a6c01bc0fb002900c600d9475002d00ae139829b04da2eb4a3a40178036005c015820303f6275434c82a50386055410a810f04360ad200bc02b0052006c010803101ca044c4b1946528c605641a58ba100b6005c02a4031805600a400d8037001e518c0ad815901a60ee401893b7013e04fc5a78242806f006c4b1802b005200842a18173006e0fd4082813b1bea0ee497d932f02fe04040ae857d192100de014854302e6006c4b1802b002a06a42bc817f17a6057464884e50afa0402015c029003600aca3a82110526088c007817300a602f42d58b9b085900ae0148223005500be17b84e480573ba40a183268053006c00f81f301ca51d40ac815b005e034413192d504e209340a1827e803f4b9c00ec1e304cd006e00d852b003e050c00e802b0b5245740148aa10a8500a600f8143005600a406e8253013d00ae00f80290446050c00e8037013e10bc0154037803614ac00e85430052007c0a18dd701ee016401a4029803e050c77492b7008d006e00f801b03c200a4774804a805703e45ba4029803e088c133801b803e050c00d85a922ba3ba401480e10a4e468c82c901904a602c2014c01f00363ba410b814304e216a414286a70d4a1a7400e8021023e005457080a5055e457c15c401b803a037c00f8143040600a4670801f0286080c00e800f0056060c0ae86a50d4e388415c801b006e012c039807b019e10bc04f407b840609fc13581e680e7080c89b82530c8a079a025c01f0286003c01580478ba2485c096824d018202f201bc01f0286088c240812c8053011c00f801d043a050c0258029006d012e01081e3163500a60a18203012e00a456c4047803e050c0108b73161200dc3128cdc806f0c641da91e50f1a1fdc3d4401f803e078c053401f803a007c00a81a70c3e05e430e80730391007e00e8543001e011c02588d3003e00742438127053600dc7ca8fd720ae065c040805d87722dc201bc00f003e1ac400e80470096121c46981270126057c01b901704c203d408380ad16ae0b0a025c0350096016603381e520b243440af8527006d012e01a8093008e007c358826104e609b400581e500b20a6c8298f95209640ec05e804b0c8a416a02cc035096e0a6c0af805921723ef480890850096503432280c680b306d429380bd20163ff40838645236e50e41f540478042139c6fa80a3001e024c01084e71bea007c358801d077210bc5ab80a900aa39543598046803f007400f8123001e083200fc01d0a8602840a0809d006a05b401082030d32024c02c827302d6017400f82872819007e00f820305f20a6c1368273006a007402e8287226e01ec177801b01a204545e581b1034a1bda03dc1a1016a005202ec1e50595007e0fd801f0a0e44dc24980c104f501660a0809d006a05b4049817b00f6017402c417b83f60acc315827700f6017c0994059806a008410a807b02620d2c099805923e606c40ba409d803a02740a0416d803a150c0b6853682c303d410a41238376048a0a0c0a1003a0502039c00f00e5057668684e5270e00d2039c01d004215e4039414183c63432091c0a10126007406fc1e31a09028600e8161034e07ec34c861f0c3a05e400a81f90391027621783b903f6024c13d409786320ed499b91eb0fee0d5a049c6f9010a060c35386a5003a048c04b8093014202742698527035d02760428097024600740498203085e486c06f4093810a060c35386a50042027421780f9057a27bc119828111a6024a04ec0852582050489b809d0346080417385ec828302140c192c10d4e1a94060919b0a4e024c0ae4097824602140c18021028213440bd817d012e466c6fa80fa82bb057404e417d89a202140c1802102fa2284a2f80bd242e37d404e824902b905f6268808503061d4414d810a813b0214010827f0502091404e417b810a060c35386a50142134c9c68401171a06ba0a0c123003a02140c186a5004201cc00e8035085e048c04281830d4e1a9401080f902f609fc1408245139d03e607c81a28247007400a411f803a150a06fc08503061a94710802123b601cc7c48246814f00746d28d0880e702844ed80a7041100a608f8536803b00a40a081130042007403989230022048c06f800b02be176c82882c920b5037e14d80210e16094c12c8115058e25d2039c1230042044c00e813b0022403c01b8fd713f206d40a0829b04da09cc13080011ffa402c00580df125607ac039901a82830084089801d0329048e01080110226007400b813b006e3f5c273810785360004136827304c23ff4805817d0015005e47981bd076a005c09181dc803b00a4072801d04f207dc08380210086139a083c01d03ee027c07281130042139c146823f0282041c0c081cf0b8907de0f981f7030508ae86881cf1e9107de014801d02862ccc0898011019a013c72a40458536044c24380650855))) (q (ReplayFast.packedGroup 6 0x6c00c800b05664a3406b80f1034a0aec07f401d8002085400b8001003a032c1e5801b0c7d00760008017003607fc7ba83768037000410c8019000e004c21580230002085426580c30432001c05e80328033001c009834b085600040fd8699053e06140fc92d48027002c00080170042003c156400b800e0004008869900fe0064016808301760324276800b06c610c400780310035002e0a48000800f001c007800b000e01fc04182f9008200f2005c001002207ec34c8017004208f404d40078002004400b80070232002c051842f0026007401a836f09cd00d6000820303fe178c31f401d8002081c00080110a86005c5a480430016028c00984ed01e6001c08c8021003a051c0ba401d8002004400984ed01e60ee4272820303f61a6400b802105ee09940d28e330a6e09f42ef828a8017000400885430002080c1368273003a0984005401d800200440b0803503ca00040088015210a42e40c78088800f000400885430406005c010800702c200d400e947704c22d2200ec1e52021001e02d80010406050c01093330276000400881fb0d3204e405181f9085e2b1c14c8167000e004e2658214800f0004008842f01f209dc00b84ed01e60454003820706de123a000c037002e004c0f9823d14f6004c0f98017045e03340108013022609d400e86310276122401c803b04aa096c80d900b1ffa011416b89b50001011602d8131094e00d201dc01d007200dc01d827704c600840098017022604ec0f9823d01ca18c402d834b02ae065201dc01d007200840098017022604ec01b80e514aa07cc11e945f0c62016a01cc0210026044c09d8275053609cc1368261001618c4040401d802e004c0f9823d045e09d400e8261008a00ec1bb8073007100ee14d80e5004204d49e181a48073005c009811303e608bc11e827504c209cc0108377054e01f400b801303e608f411781130096013c023401d8db2004c0f98017045e00dc00e823d004203b424480e503e6008401c81c715262ac42d0812514c6521c25087528073101c072861f0376334a01bc01304ea07cc01b803914ba015201cc01303e6005c11e86f8806f00dc00e8017002607cc11e8113004204ec47980390856404403585ae8073005c0098113006e0084479813b003a039452a81f3047a12242b8803920220d2c02c8ed5026200d47678289202e139c000901327860ffc15d808b1fd500de1508013004200dc1588013003a07cc00b822f009203942b88039022608f41cc8489004204ec52a90110696016476a8131006a3b3c07184e109c6405c01d8001098606e40e284e7059e2a640548ed880b3121c16240398042005c089813b03e608f413a806b105e00e414d827304da0984040800a8093004c00b801d03e608f4024806b017204a40ec89e28093004c00b81f3047a044c2158021027618c48084037803a005c00981f3047a012403580591cd600da02cc11303e6011421580558db207e2024c01303e6005c11780cd003a08f408980e5041639f40fc842b21a602e464b81bb191100760098113003a035400981f3002e08bc089823d019a150473e803783f21be200ec01303e6005c089823d1509004e00980170496021400e881f15a9007600b80130496021401b88950db2007411d8048803b005c01080c502a60072024cf9d002d010e00b813d0a6a206a01bc013002a00dc00b802105f2010c007822f0d3a026a021c0850536005c0c18b0101f500de774825301b900765ce809a80270084009800f006e007414d826d00a9007600a80370026003c00e80a3013e01242e3834a803b00740218ed5002613942bc80591e92126c253807b23e9016600e8013085e010c27291db01f23cf407480a91ea60b5c2628059006e14ac0368f5104aa002c04a822116a63d1c0db891880b3010c01b8013001e005c28b804909ca06942bc84a709d601040fa40498042028c04f89cb0b8e017c450811b0465010e0098017006e003c0108f331b9900de00e8021006e010c0c18f51013e1a94353806d09ca02dc7a482a9094e03ec03a81aa8087007401b8f130db2004c0078021027e012409d93330086028c272842f077207e414c80f9015206cc7988f3d1ea63d1c07484c5036e083a024c01d006e3b5409f8f130db2004c00780210286005409c81f90092016412d81d51e7a3cc41518a41024a32ea02cc03704ee03bc1358263056e08ec0344049806e0074024827704d60252024c01d006e3c4c009800f0042096c79e81d51e620a8c5448125148900de00a8013006e1994032807104e60a6c00b8261001650a47b38153010208940d980bd085e012402c803480e3005c010813516190196009829b001e008402ac1830d4a1a9c00a824f01f500de009829b001e005c0108071169251dc02a803703050156009800f0536050c02a842b090e019400a405580260a6c00b80710016003c0108b4928ee09cc0408015009242e40f2803509ca10bc893821f267d01260c7829b002e0d4404490851f5a079402480af006a41f427281bf00a90226169829b0a56005c1a892350e6e49c41478fbd03ca36e401a80f51f89020600b8351201600040738ffc80e30984009829b001e005c01081830d3a07c4a3b803680d300747a78cab1ea63d1c3598d0c803b01a4009800f002e00841488087039e00d40b1816500e2) (q (ReplayFast.packedGroup 6 0x7740048b6b232200040038003024a0774022916922fe131c18c875f0ec2464c3b3877b066a0f7c0e981df05ae0d346118bc6801300040018007024a00141144003800600140074003800200341a88005000e00240f98011029618c4596857300ee160c8a88003035a41840b2806d1de2121c82e401180120394584400d80162b2a003c0070016008456580010042001c57e800d01ca00840058007000a2c9c0468b2d158a00440a5918f0f56443c3ae86b706aa188c11a8f44802300340728021000e2c22007c00b01190036003802100132c6c0f180ea800f0024003800b032100260068009000e002c5b98e4316850036003800100162daa004c1e301ca001c0058b7e800f000400381dd06324a1c2068267042208da003c001000a001c00481e3196203946544009800245e43a9875d02963de45fd8bc8800f45e43ac87911c960c648c0929b250e13c418c800701ca012c03581e303b224f464a8d031432060414a40078632001c0b8806f009601ac6458cd303b20a540c08a02800f078c0094005800200140108011000e003400481fb22aa0104272813b00990026000800d0022150c01c829b0011003600080110a860084002800703f60994007800d033e007a006c0010d320084005800703fa2944006400f8d3207ec252816e801b00040028021027618c40164005800200442a18007000a4fbc34c81fb001a15e48aa81cb0082471a006c0010016001c002801127de04cc0fd869927ee007a003c011000e0ee400581fb0461001e00080110a86001c14d8005001a069400a400d800200847ed9476801300dc5d6886c800b002c0fd829f0461000600680050012004400c8017042a468c5a08241000202cc01a8b67004e02ac027400d80360024002800b00221a64018800f169e050c509801d004600341a381e3007e2dfc66680491ef1008e004800500161a640188b4f0286284c008800f004629f40a58ccc8047078c00ec009000a1a640188b4f0286284c141400d80120014005803102860044006800f038641ac03681cf20c6010c77b401b800a008434c80090062006400d8b4f1321006e00280210022238a00cc14300130064002800900a600c414d8037241e14741668f0e801300140058019002e00c400781c3010a149c00d80090679006e002800f001600c40e18017010a0064293804c8033005c002800b002200c4042801b00322ef200dc017010a00ec7f88005002e021401d881f05f2004434c811d002900661dc8230802f0014018800b0581003650984e4800b002c006800f0056001400b848711a60a6c006859303c6076c02e801a802f001401980170a4e148c004833d0006258c012806102ca026200bc00f000a00342c981ad03c6076c0f08019003615dc00b81170af6053200dc0fd03da3dec0f7401983ae003400d81e30031006e0078257001a164c00280170af61c242bb8117004200cc15587b50036147c19e81cf00da3d8200dc5770a520474095832e8033089c0f440178062053c097803d024e06740174005801e00cc00681ad000a147428f82a5040a005c12b857b0032040c19e4019801e06b401980050cc6147428f82a5002e00ec2f582aa802f008c830815f203d0016019800d035a00142bb85750a46005c00d8039053600dc3e985d114f5005e0ed81d6800b003c019800d0052006412b801d000e076c29381d7009a000c4b1815b0af6069400b8731017e001200ec029001e00cc0068593007617b40238bb3026d00662e98033001a06b400c8039053600dc01d801d0bda008c023cbb3017900a6019800d035a003c0148529008e0aac00cc0510b2a00648774051a1da073c7ab404d911a019c19e4047801e00cc00681ad007202f414d80370076030406186410556125400e804719b215fc0f181448053003c019800d0b2606b42938007007204dc01b829b00760304061864105561254014400d801a044c12f400d8226003c666800d02262f8c0d680211a1a2c6c019804d00a2046409382bf21ce01b48774051967e06240b48753221e015a026c523001243bc15f853100064182006c11305d6044c9bc8be3035a00cc686867d00a2013400682bf21de011e03390ea801b34341988be3025e05a4006942f0ed21dbc3b088170d6e1ae4263804703720faca118b7e80a305dc9788e49025e2b743af404f82221bda025c0b92655011e023800b0c4a2e3a023c0470c4a036a023c0470c4a0662023c6250ba61ac4023804b04264cf456c81130a81011e18c87530eba011a025ccdd267a003c2a040498ebe1d848c987670ef61242023c5db22b1011618c88111026464c8cf400181b20002001c0030001010e03c800080830634000403b84ba000201cc26f000100de1348000806b0944000403383160002018c121000100b60288067010e3b82014c01d004701b403390e4803b42847e3908b06f642fa00dc01b003a07040e88f5a803b3d5c17290ec803743947aa81cd21d1006603381cf1ed5005e0488029039e43fa009cc2b1999003658d825f23722f8a005c0630001001e000818b02160422000c0010406050c0038019003a000400b800d04ee0dbc10340078002005c00e800700260d2c450800b0d3208e41b682068033007400380130002004434c801714a2150c103840505b1003600081fb003a27540038021001a) (ReplayFast.packedGroup 0 0x6600840058001000e000c0928005198200040018007024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42460 : (runProg 6 (evenMask 217) (s42460,get4 s42460 0) p42460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h35 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s42460 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,Z7096,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5025 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2696 84),(R Z6364 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4303 u56 56) u120 120),(R Z7512 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1022 84),Z5266,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1920 u117 117),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),Z6572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4567,Z7848,(R u1 Z396 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5381,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z5839 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z6769 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z632,(R Z4933 u117 117),Z632,Z632⟩,⟨(R u84 Z1425 84),Z5493,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2412,Z6072,Z2412,Z2412⟩,⟨Z3632,Z6892,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4059,Z7146,(R u65 Z24 65)⟩,⟨(R u84 Z902 84),(R (R Z5044 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1746,Z5624,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6416,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z293,Z4368,Z7603,Z293⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z1955,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1955,Z1955⟩,⟨(R u126 Z3199 126),Z6666,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4619,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1250 57),(R (R Z5405 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨Z3454,(R Z6808 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z695,Z4953,Z695,Z695⟩,⟨(R u126 Z1539 126),(R Z5513 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),(R Z6130 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R Z6922 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4112 u56 56) u120 120),Z7219,(R u1 Z40 1)⟩,⟨(R Z943 u3 3),Z5203,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5643 u117 117),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6472,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4416 u93 93),Z7707,(R u71 Z321 71)⟩,⟨Z1116,Z5314,Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3291 126),(R Z6721 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4676,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,(R (R Z5427 u93 93) u117 117),Z1322,Z1322⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5986,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3517,Z6834,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z4981,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R Z5541 u93 93),Z1584,Z1584⟩,⟨Z2589,Z6188,Z2589,Z2589⟩,⟨Z3738,(R Z6996 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z87,Z4248,Z7263,Z87⟩,⟨(R u84 Z1006 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,(R (R Z5676 u100 100) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6528,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4486 u100 100),(R (R Z7767 u28 28) u111 111),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5348 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R Z5815 u56 56) u120 120),Z2058,Z2058⟩,⟨Z3327,Z6746,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z548 12),(R Z4720 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨(R Z2345 u111 111),Z6028,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3575,(R Z6860 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z5003,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨Z1633,(R (R Z5568 u93 93) u117 117),Z1633,Z1633⟩,⟨Z2643,Z6252,Z2643,Z2643⟩,⟨Z3806,Z7051,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7108 u28 28),(R u1 Z12 1)⟩,⟨Z873,Z5030,Z873,Z873⟩,⟨(R u65 Z1704 65),Z5602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2722 54),Z6380,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z268,(R Z4316 u93 93),(R (R Z7528 u28 28) u111 111),Z268⟩,⟨Z1032,(R (R Z5274 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6594,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4580 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5387 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u121 Z2125 121),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z6774,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),(R Z4938 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1433,(R Z5499 u117 117),Z1433,Z1433⟩,⟨Z2423,(R Z6092 u111 111),Z2423,Z2423⟩,⟨Z3644,(R Z6898 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,Z7161,(R u65 Z28 65)⟩,⟨(R u84 Z906 84),Z5050,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,(R (R Z5629 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2839,Z6430,Z2839,Z2839⟩⟩,⟨⟨Z297,(R Z4383 u93 93),Z7625,Z297⟩,⟨Z1082,(R Z5299 u117 117),Z1082,Z1082⟩,⟨Z1968,(R (R Z5758 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u126 Z3205 126),Z6684,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z472,Z4631,Z472,Z472⟩,⟨(R u121 Z1271 121),(R Z5414 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨Z3470,(R Z6815 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R Z701 u80 80),Z4964,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1545 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z6140,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z6927,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4191,Z7232,(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z5207,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5648 u117 117),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u57 Z2940 57),Z6488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4431,(R Z7740 u28 28),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R Z5323 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2007 71),Z5795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3303 126),Z6731,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4687,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1337,(R Z5431 u100 100),Z1337,Z1337⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5994,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3545,(R Z6840 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),Z4985,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1589,(R Z5550 u93 93),Z1589,Z1589⟩,⟨(R Z2607 u118 118),Z6200,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3752,Z7014,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,Z4271,(R Z7284 u111 111),Z141⟩,⟨(R u84 Z1010 84),Z5241,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1883,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1883,Z1883⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6538 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4514,Z7774,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u71 Z1163 71),(R Z5352 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5820 u56 56) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3339,Z6751,Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R Z4726 u56 56) u120 120),Z599,Z599⟩,⟨Z1375,(R (R Z5461 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6040,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,Z6872,Z3593,Z3593⟩⟩,⟨⟨Z811,Z5010,Z811,Z811⟩,⟨Z1643,(R (R Z5573 u93 93) u117 117),Z1643,Z1643⟩,⟨(R Z2661 u123 123),Z6272,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3824,Z7057,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z7129 u28 28),(R u1 Z16 1)⟩,⟨(R Z888 u20 20),Z5035,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,Z5611,Z1724,Z1724⟩,⟨Z2732,Z6394,Z2732,Z2732⟩⟩,⟨⟨Z272,Z4331,(R Z7578 u28 28),Z272⟩,⟨Z1046,(R Z5281 u117 117),Z1046,Z1046⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u108 Z3114 108),Z6612,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4591,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5391,Z1222,Z1222⟩,⟨Z2136,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2136,Z2136⟩,⟨Z3428,Z6795,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z653 16),Z4945,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1458,(R Z5504 u117 117),Z1458,Z1458⟩,⟨Z2427,Z6108,Z2427,Z2427⟩,⟨Z3651,Z6905,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,Z7172,(R u65 Z32 65)⟩,⟨Z910,(R (R Z5055 u56 56) u120 120),Z910,Z910⟩,⟨(R Z1762 u100 100),Z5633,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2848 u56 56),Z6444,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4391 u93 93),(R Z7647 u28 28),(R u7 Z306 7)⟩,⟨Z1103,(R (R Z5304 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z1976 u118 118),(R (R Z5771 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3211,Z6710,Z3211,Z3211⟩⟩,⟨⟨Z484,(R (R Z4640 u56 56) u120 120),Z484,Z484⟩,⟨Z1288,(R Z5418 u93 93),Z1288,Z1288⟩,⟨(R u35 Z2207 35),Z5962,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3489,(R Z6819 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4969 u93 93),Z705,Z705⟩,⟨Z1554,(R (R Z5521 u93 93) u100 100),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z6160 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z6961 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4218,(R Z7248 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z5216,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u35 Z1824 35),Z5652,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u57 Z2947 57),Z6500,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4459 u56 56) u120 120),(R Z7746 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5333 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5803 u117 117),Z2030,Z2030⟩,⟨Z3318,Z6736,Z3318,Z3318⟩⟩,⟨⟨Z535,(R (R Z4700 u56 56) u120 120),Z535,Z535⟩,⟨Z1341,Z5436,Z1341,Z1341⟩,⟨Z2313,Z6006,Z2313,Z2313⟩,⟨Z3551,(R Z6846 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u16 Z762 16),Z4989,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R Z1601 u93 93),(R (R (R Z5556 u56 56) u93 93) u120 120),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2612 u118 118),(R Z6222 u111 111),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3760,Z7040,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4278,(R Z7354 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1014 84),(R Z5249 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1894,(R Z5692 u100 100),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6550 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),Z7796,(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5369 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R Z5825 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3357,Z6755,Z3357,Z3357⟩⟩,⟨⟨Z612,Z4922,Z612,Z612⟩,⟨(R Z1389 u123 123),Z5476,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3608,Z6883,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z827 1),Z5016,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1655 u80 80),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2666,Z6292,Z2666,Z2666⟩,⟨Z3837,Z7062,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3955,(R Z7135 u28 28),(R u65 Z20 65)⟩,⟨Z895,(R (R Z5039 u56 56) u120 120),Z895,Z895⟩,⟨Z1736,Z5619,Z1736,Z1736⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6406,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z289,(R (R Z4358 u56 56) u120 120),(R Z7592 u28 28),Z289⟩,⟨(R Z1072 u117 117),(R Z5288 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1946 u46 46),(R Z5739 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6628,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z440,Z4603,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5397,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5861 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,(R Z6803 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4949 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5508,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2491 108),Z6120,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3665,Z6915,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,Z7204,(R u1 Z36 1)⟩,⟨Z935,Z5197,Z935,Z935⟩,⟨(R u35 Z1770 35),Z5637,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2869,Z6452,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7689 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1108,(R (R Z5310 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6715,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4662 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5423 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2269 108),Z5976,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3501,(R Z6826 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1568,(R Z5534 u93 93),Z1568,Z1568⟩,⟨(R u54 Z2573 54),Z6172,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3722,(R Z6982 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4242 u56 56) u120 120),(R Z7255 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z5222 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1831,Z1831⟩,⟨(R u121 Z2952 121),Z6514,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,Z4468,(R (R Z7760 u28 28) u111 111),Z334⟩,⟨(R u7 Z1141 7),Z5344,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R (R Z5808 u56 56) u120 120),Z2052,Z2052⟩,⟨Z3322,Z6740,Z3322,Z3322⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1364 u28 28),(R (R Z5440 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6018 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z6853 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4995 u100 100),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1605 u93 93),(R Z5561 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u35 Z2623 35),Z6232,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3789,Z7044,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4284,Z7375,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1018 84),Z5261,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1899,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z6562 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4548,(R Z7815 u111 111),(R u71 Z370 71)⟩,⟨Z1177,Z5377,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z6761 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R Z1393 u123 123),Z5483,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2394 126),Z6060,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3615,Z6888,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),Z5020,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1659,Z1659⟩,⟨Z2680,Z6356,Z2680,Z2680⟩,⟨Z3858,Z7083,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R Z7097 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5026 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),(R Z5596 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2701 84),Z6368,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4307,Z7520,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z5268,Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5711,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3033 57),Z6580,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4575 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),Z5382,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z6770,Z3384,Z3384⟩⟩,⟨⟨Z638,(R (R Z4934 u56 56) u120 120),Z638,Z638⟩,⟨Z1427,(R Z5495 u117 117),Z1427,Z1427⟩,⟨Z2413,Z6080,Z2413,Z2413⟩,⟨Z3633,Z6893,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4060,Z7147,(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z5046,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨Z2825,Z6418,Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4371 u93 93),Z7604,Z294⟩,⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨Z1957,(R Z5748 u117 117),Z1957,Z1957⟩,⟨(R u126 Z3200 126),Z6672,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4620,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1253 57),Z5407,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2173 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3456,Z6810,Z3456,Z3456⟩⟩,⟨⟨Z696,Z4956,Z696,Z696⟩,⟨(R u126 Z1541 126),(R Z5514 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z6132 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,Z6923,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,Z7222,(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5204 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5644 u56 56) u120 120),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2876 u120 120),Z6476,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4420 u93 93),Z7732,(R u71 Z322 71)⟩,⟨Z1119,Z5317,Z1119,Z1119⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5790,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u126 Z3293 126),Z6723,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z493,(R (R Z4682 u56 56) u120 120),Z493,Z493⟩,⟨Z1326,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1326,Z1326⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5988,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3519,(R Z6836 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z4982,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R Z5543 u93 93),Z1585,Z1585⟩,⟨Z2590,Z6192,Z2590,Z2590⟩,⟨Z3739,(R Z6999 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4264,Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1873,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z6532,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4490 u100 100),(R Z7768 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u7 Z1149 7),(R (R Z5349 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5817,Z2071,Z2071⟩,⟨Z3328,Z6747,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z4722 u56 56) u120 120),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1370,Z5456,Z1370,Z1370⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3579,Z6861,Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5006,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1634,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1634,Z1634⟩,⟨Z2646,(R Z6256 u28 28),Z2646,Z2646⟩,⟨Z3818,Z7054,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7118 u28 28),(R u1 Z13 1)⟩,⟨Z882,Z5031,Z882,Z882⟩,⟨(R Z1706 u99 99),(R (R Z5605 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2723 54),Z6382,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z269,Z4319,Z7537,Z269⟩,⟨Z1034,Z5277,Z1034,Z1034⟩,⟨Z1925,(R (R Z5722 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6596,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4583,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5388,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,(R Z6776 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),Z4939,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1435 84),(R (R Z5500 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2424,Z6094,Z2424,Z2424⟩,⟨Z3645,Z6899,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4074 u100 100),(R Z7164 u111 111),(R u65 Z29 65)⟩,⟨Z907,(R (R (R Z5051 u56 56) u117 117) u120 120),Z907,Z907⟩,⟨(R Z1759 u100 100),Z5630,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨Z298,(R Z4387 u93 93),Z7632,Z298⟩,⟨(R u54 Z1083 54),(R (R Z5300 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1971 u118 118),Z5761,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3206 126),Z6688,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4632,Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R Z5415 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨Z3471,Z6816,Z3471,Z3471⟩⟩,⟨⟨(R Z702 u80 80),Z4965,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1546 126),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6148,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,Z6930,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4212,(R Z7238 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5208 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u35 Z1819 35),(R Z5649 u117 117),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u57 Z2941 57),Z6492,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4436,(R Z7742 u28 28),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R Z5324 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5798 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),Z6732,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4688,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1338,Z5433,Z1338,Z1338⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3546,(R Z6842 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),Z4986,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R Z5551 u93 93),Z1597,Z1597⟩,⟨(R Z2608 u118 118),Z6204,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3754,Z7036,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4272,Z7285,(R u12 Z156 12)⟩,⟨(R u84 Z1011 84),(R Z5243 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1885,(R Z5686 u100 100),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6540 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4519,(R Z7788 u111 111),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u71 Z1165 71),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u120 120),Z5822,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3341,Z6752,Z3341,Z3341⟩⟩,⟨⟨Z605,(R (R Z4727 u56 56) u120 120),Z605,Z605⟩,⟨Z1378,(R (R Z5470 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u126 Z2382 126),Z6046,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,(R Z6875 u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z814 1),Z5013,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1650,Z1650⟩,⟨(R (R Z2663 u99 99) u123 123),Z6276,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3830,(R Z7058 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z7131 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5036,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R (R Z5614 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2735,Z6396,Z2735,Z2735⟩⟩,⟨⟨Z285,Z4336,(R Z7588 u28 28),Z285⟩,⟨Z1047,(R (R Z5282 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u54 Z1934 54),(R Z5734 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u108 Z3116 108),(R Z6618 u111 111),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4595,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5393 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2145,(R Z5858 u117 117),Z2145,Z2145⟩,⟨Z3430,(R Z6796 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u16 Z654 16),Z4946,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1461,(R Z5505 u117 117),Z1461,Z1461⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3656,Z6906,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4086,Z7179,(R u65 Z33 65)⟩,⟨Z915,Z5056,Z915,Z915⟩,⟨Z1763,(R Z5634 u117 117),Z1763,Z1763⟩,⟨(R Z2849 u56 56),Z6446,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4392 u93 93),(R Z7650 u28 28),(R u7 Z314 7)⟩,⟨Z1104,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1104,Z1104⟩,⟨Z1977,Z5774,Z1977,Z1977⟩,⟨Z3231,Z6712,Z3231,Z3231⟩⟩,⟨⟨Z485,Z4644,Z485,Z485⟩,⟨Z1296,(R (R Z5419 u93 93) u100 100),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z5964,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3491,Z6820,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4971 u93 93),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1557,(R (R Z5524 u93 93) u100 100),Z1557,Z1557⟩,⟨(R Z2556 u117 117),Z6162,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,(R Z6972 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4219,(R Z7249 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z5218 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u35 Z1825 35),(R Z5654 u100 100),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6502,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4460 u56 56) u120 120),(R Z7747 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,(R (R Z5804 u56 56) u120 120),Z2035,Z2035⟩,⟨Z3319,Z6737,Z3319,Z3319⟩⟩,⟨⟨Z538,Z4704,Z538,Z538⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6008,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,(R Z6847 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4990,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨(R Z1602 u93 93),(R Z5558 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2613,(R Z6224 u111 111),Z2613,Z2613⟩,⟨Z3762,Z7041,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,Z4279,(R Z7357 u28 28),Z194⟩,⟨(R u84 Z1015 84),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1895,(R Z5693 u100 100),Z1895,Z1895⟩,⟨(R u57 Z3019 57),(R Z6552 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4542 u56 56) u120 120),Z7806,(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5827,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z6756,Z3359,Z3359⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R Z1390 u123 123),(R (R Z5478 u56 56) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2390 126),Z6054,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z5017 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1656 u80 80),(R Z5580 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3840,Z7063,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3963 u56 56) u120 120),(R Z7136 u28 28),(R u65 Z21 65)⟩,⟨Z897,Z5041,Z897,Z897⟩,⟨Z1737,Z5620,Z1737,Z1737⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6408,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z290,(R (R Z4359 u56 56) u120 120),(R (R Z7594 u28 28) u111 111),Z290⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5289 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1951,(R (R Z5740 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6654,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4610 u56 56) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u57 Z1242 57),(R (R Z5400 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3445,Z6804,Z3445,Z3445⟩⟩,⟨⟨Z683,Z4950,Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5509 u93 93) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z6124,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3666,Z6918,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R Z7205 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z938 u3 3) u20 20),Z5198,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u35 Z1771 35),(R Z5639 u117 117),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6456 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7692 u28 28),(R u71 Z318 71)⟩,⟨Z1110,(R (R Z5311 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R (R Z5780 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3258 u111 111) u123 123),Z6717,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4663 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5424 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z5978,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3503,Z6827,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4977 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1569,(R Z5535 u93 93),Z1569,Z1569⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3733,Z6990,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4244 u56 56) u120 120),(R Z7256 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1003 84),(R (R Z5223 u93 93) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1834,(R Z5671 u100 100),Z1834,Z1834⟩,⟨(R u121 Z2953 121),Z6516,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4470 u100 100),(R Z7761 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5345,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z5810,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3324,Z6742,Z3324,Z3324⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1365 u28 28),Z5441,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,(R Z6020 u111 111),Z2339,Z2339⟩,⟨Z3570,Z6854,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4998 u100 100) u117 117),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1606,(R (R Z5562 u93 93) u117 117),Z1606,Z1606⟩,⟨(R u35 Z2632 35),Z6240,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3795,Z7045,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R Z7491 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1019 84),Z5262,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1902,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z6564 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4555,Z7817,(R Z386 u80 80)⟩,⟨Z1182,(R Z5378 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5834 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,Z6762,Z3376,Z3376⟩⟩,⟨⟨Z623,Z4930,Z623,Z623⟩,⟨Z1421,(R (R Z5485 u56 56) u120 120),Z1421,Z1421⟩,⟨Z2402,(R Z6062 u28 28),Z2402,Z2402⟩,⟨Z3616,Z6889,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),Z5022,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5586 u93 93),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6358,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3859,Z7084,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7102,(R u1 Z6 1)⟩,⟨Z859,Z5027,Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z5597 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2707 84),Z6370,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z247,Z4311,(R Z7523 u28 28),Z247⟩,⟨Z1024,Z5271,Z1024,Z1024⟩,⟨(R Z1922 u117 117),(R (R Z5714 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3034 57),Z6584,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4578 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5383,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,Z6771,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),Z4935,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1429 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2415,Z6082,Z2415,Z2415⟩,⟨Z3641,Z6895,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4067 u93 93),Z7150,(R u65 Z26 65)⟩,⟨(R u84 Z904 84),(R Z5047 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,Z5626,Z1756,Z1756⟩,⟨Z2836,Z6420,Z2836,Z2836⟩⟩,⟨⟨Z295,(R Z4372 u93 93),Z7607,Z295⟩,⟨Z1079,(R (R Z5295 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1961,(R (R Z5750 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u126 Z3202 126),(R Z6680 u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4623,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1265 121),(R (R Z5409 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2175 108),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3458,Z6812,Z3458,Z3458⟩⟩,⟨⟨(R Z699 u80 80),Z4960,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1542 126),(R Z5515 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6136,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3690,Z6924,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7227,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z5205 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u35 (R Z1789 u3 3) 35),Z5646,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R Z2877 u117 117),(R Z6484 u111 111),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4422 u100 100),(R Z7733 u28 28),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),Z5318,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5792 u117 117),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u126 Z3294 126),(R Z6728 u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4683 u56 56) u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1328,(R Z5429 u93 93),Z1328,Z1328⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5990 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3521,Z6837,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z4983,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,(R (R Z5547 u93 93) u117 117),Z1586,Z1586⟩,⟨Z2596,(R Z6194 u28 28),Z2596,Z2596⟩,⟨Z3741,(R Z7000 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4266 u100 100),(R Z7269 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5234 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1876,(R Z5679 u100 100),Z1876,Z1876⟩,⟨(R u121 Z2962 121),(R Z6534 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4502 u56 56) u100 100) u120 120),Z7771,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5350,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5818,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3333,Z6748,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z4723 u56 56) u120 120),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1372,Z5458,Z1372,Z1372⟩,⟨(R Z2347 u111 111),Z6032,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3589,Z6869,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z778 16),(R Z5008 u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1637,(R Z5571 u93 93),Z1637,Z1637⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,⟨Z3821,Z7055,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z7123,(R u1 Z14 1)⟩,⟨Z884,(R (R Z5033 u56 56) u120 120),Z884,Z884⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨(R u54 Z2726 54),Z6384,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z270,Z4320,Z7541,Z270⟩,⟨Z1038,Z5278,Z1038,Z1038⟩,⟨Z1928,(R (R Z5729 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6600,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5389,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z6777,Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),(R Z4940 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1438 84),Z5502,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3647,Z6900,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4079,Z7165,(R u65 Z30 65)⟩,⟨Z908,(R Z5052 u117 117),Z908,Z908⟩,⟨(R Z1760 u100 100),Z5631,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2842,(R Z6440 u111 111),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z302 7),(R Z4388 u93 93),(R Z7633 u28 28),(R u7 Z302 7)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R Z1974 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),(R Z6704 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z476,(R Z4635 u117 117),Z476,Z476⟩,⟨(R u121 Z1277 121),(R (R Z5416 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u35 Z2200 35),Z5958,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3472,Z6817,Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z4966 u93 93),Z703,Z703⟩,⟨(R Z1547 u93 93),(R Z5519 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2542 121),Z6152,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,(R Z6949 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4214,Z7240,(R u65 Z62 65)⟩,⟨Z969,Z5209,Z969,Z969⟩,⟨(R u35 Z1821 35),(R (R Z5650 u56 56) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u57 Z2945 57),(R Z6494 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4455 u117 117),(R Z7743 u28 28),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),Z5326,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5799 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u120 120),Z6734,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4696 u117 117),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1339,Z5434,Z1339,Z1339⟩,⟨Z2308,Z5998,Z2308,Z2308⟩,⟨Z3547,(R Z6843 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4987 u117 117),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1598,(R Z5552 u93 93),Z1598,Z1598⟩,⟨Z2610,Z6212,Z2610,Z2610⟩,⟨Z3756,Z7037,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4274,(R Z7290 u111 111),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z1012 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1888,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6546 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4523,Z7789,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5362 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5823,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3351,Z6753,Z3351,Z3351⟩⟩,⟨⟨Z606,(R (R Z4728 u56 56) u120 120),Z606,Z606⟩,⟨Z1379,Z5472,Z1379,Z1379⟩,⟨(R u126 Z2384 126),Z6048,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,Z6876,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),Z5014,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1653 u80 80),(R Z5576 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z6284 u111 111),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3833,Z7059,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3885,(R Z7132 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z892 84),Z5037,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨(R Z2745 u61 61),Z6400,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z287,Z4340,(R Z7589 u28 28),Z287⟩,⟨Z1049,Z5284,Z1049,Z1049⟩,⟨Z1937,(R (R Z5735 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u108 Z3117 108),(R Z6620 u111 111),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z431 65),Z4598,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R (R Z5394 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5859 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3437,Z6798,Z3437,Z3437⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨Z1464,(R (R Z5506 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u16 Z2463 16),Z6116,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3661,(R Z6907 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4087,Z7180,(R u65 Z34 65)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨(R Z1764 u100 100),(R (R Z5635 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2850 u56 56),Z6448,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4396 u93 93),(R Z7651 u28 28),(R u7 Z315 7)⟩,⟨Z1105,(R Z5308 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5775 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6713,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z486,Z4646,Z486,Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5421 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z5968,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3498,Z6821,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4972 u93 93),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1560,(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),Z1560,Z1560⟩,⟨Z2560,Z6164,Z2560,Z2560⟩,⟨Z3716,Z6976,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R Z7252 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R (R Z5219 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u35 Z1828 35),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u121 Z2950 121),Z6504,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R Z7754 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5339 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z5806,Z2041,Z2041⟩,⟨Z3320,(R Z6738 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z540 u76 76),Z4706,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1362 u28 28),Z5438,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6010,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z6848,Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R Z4993 u100 100),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨(R Z1603 u93 93),(R Z5559 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u35 Z2619 35),Z6226,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3763,Z7042,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4280,(R Z7360 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5256 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1897,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R (R Z6558 u28 28) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4544 u56 56) u120 120),(R Z7809 u111 111),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5374,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z6758,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨(R Z1391 u123 123),Z5480,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2391 126),Z6056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5018 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2669,Z6352,Z2669,Z2669⟩,⟨Z3841,(R Z7065 u111 111),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,Z7140,(R u65 Z22 65)⟩,⟨Z899,Z5042,Z899,Z899⟩,⟨Z1743,(R Z5621 u117 117),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6410 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z291,(R (R Z4360 u56 56) u120 120),(R Z7595 u28 28),Z291⟩,⟨(R (R Z1074 u93 93) u117 117),Z5290,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1952,Z5742,Z1952,Z1952⟩,⟨(R u126 Z3195 126),Z6656,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R (R Z4611 u56 56) u120 120),Z446,Z446⟩,⟨(R u57 Z1245 57),Z5402,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3446,Z6806,Z3446,Z3446⟩⟩,⟨⟨Z684,Z4951,Z684,Z684⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6126,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3668,Z6919,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4110 u56 56) u120 120),Z7210,(R u1 Z38 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z5200,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u35 Z1773 35),(R (R Z5640 u56 56) u120 120),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6460,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7696 u28 28),(R u71 Z319 71)⟩,⟨Z1113,Z5312,Z1113,Z1113⟩,⟨(R u35 (R u7 Z1990 7) 35),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R Z3259 u123 123),Z6719,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4664 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,(R Z5425 u93 93),Z1317,Z1317⟩,⟨(R u108 Z2274 108),Z5980,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3505,(R Z6829 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z4978 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R (R Z5538 u93 93) u117 117),Z1578,Z1578⟩,⟨(R u54 Z2579 54),Z6180,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3735,(R Z6993 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,Z7257,(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5227 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1837,(R Z5672 u100 100),Z1837,Z1837⟩,⟨(R u121 Z2958 121),(R Z6524 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4478 u100 100),(R Z7762 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u7 Z1145 7),Z5346,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R (R (R Z5811 u56 56) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3325,Z6743,Z3325,Z3325⟩⟩,⟨⟨Z545,(R Z4715 u117 117),Z545,Z545⟩,⟨(R Z1366 u28 28),(R (R (R Z5451 u56 56) u100 100) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2342 u111 111),Z6022,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3572,Z6857,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z774 16),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u16 Z1614 16),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2635,Z6244,Z2635,Z2635⟩,⟨Z3799,Z7048,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4300 u117 117),(R Z7502 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5264 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1908,(R (R Z5703 u100 100) u117 117),Z1908,Z1908⟩,⟨(R u57 Z3030 57),(R Z6568 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,Z4559,Z7835,Z387⟩,⟨(R Z1203 u20 20),(R (R Z5379 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2112 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z6763,Z3378,Z3378⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R u84 Z1422 84),Z5487,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2404,(R Z6064 u28 28),Z2404,Z2404⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z5023,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),(R Z5590 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2690 u20 20),Z6360,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3860,(R Z7085 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7107,(R u1 Z7 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5601,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6372,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z267,Z4312,(R Z7526 u28 28),Z267⟩,⟨Z1025,(R Z5273 u117 117),Z1025,Z1025⟩,⟨(R Z1923 u117 117),Z5717,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3071,(R Z6592 u111 111),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4579 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z5384,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2123 121),Z5846,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z6773,Z3386,Z3386⟩⟩,⟨⟨Z647,Z4937,Z647,Z647⟩,⟨(R u84 Z1431 84),Z5498,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2418,Z6084,Z2418,Z2418⟩,⟨Z3642,Z6896,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4068 u93 93),Z7158,(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R (R Z5048 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R Z5628 u117 117),Z1757,Z1757⟩,⟨Z2838,Z6428,Z2838,Z2838⟩⟩,⟨⟨Z296,(R (R Z4375 u93 93) u100 100),Z7610,Z296⟩,⟨(R u54 Z1080 54),Z5298,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1963,(R (R Z5751 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u126 Z3203 126),Z6682,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,Z4627,Z459,Z459⟩,⟨(R u121 Z1270 121),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),(R (R Z5872 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3469,Z6813,Z3469,Z3469⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4963 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1544 126),(R Z5516 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2524 57),Z6138,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3691,Z6926,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R Z7228 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z5206,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u57 Z2939 57),Z6486,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4424 u100 100),(R Z7736 u28 28),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),Z5320,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5793 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),Z6729,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4684 u56 56) u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1336,(R Z5430 u93 93),Z1336,Z1336⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5992 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3524,(R Z6839 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),Z4984,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1588,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1588,Z1588⟩,⟨Z2602,(R Z6196 u28 28),Z2602,Z2602⟩,⟨Z3750,Z7007,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4267 u100 100),Z7270,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),Z5238,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1879,(R Z5680 u100 100),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6536 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z7773 u111 111),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5351,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5819 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3337,Z6750,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R (R Z4724 u56 56) u120 120),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1373,(R Z5460 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2377 126),Z6036,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3591,(R Z6871 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5009 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1641,(R Z5572 u93 93),Z1641,Z1641⟩,⟨(R (R Z2660 u99 99) u123 123),Z6264,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3823,Z7056,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7128 u28 28),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5034,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,Z5610,Z1723,Z1723⟩,⟨(R u54 Z2729 54),(R Z6392 u111 111),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z271,(R Z4322 u100 100),(R Z7568 u28 28),Z271⟩,⟨Z1044,Z5279,Z1044,Z1044⟩,⟨(R u54 Z1930 54),Z5731,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6610,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4590,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2131,(R (R Z5854 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3427,Z6794,Z3427,Z3427⟩⟩,⟨⟨Z652,Z4944,Z652,Z652⟩,⟨(R Z1443 u76 76),(R (R (R Z5503 u56 56) u117 117) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2426,Z6104,Z2426,Z2426⟩,⟨Z3649,Z6903,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R Z7170 u111 111),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5054 u56 56) u120 120),Z909,Z909⟩,⟨(R Z1761 u100 100),Z5632,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2843,Z6442,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z304 7),(R Z4390 u93 93),Z7641,(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),(R Z5303 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1975 u118 118),Z5768,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6708 u111 111),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z483,(R Z4636 u117 117),Z483,Z483⟩,⟨(R Z1282 u93 93),Z5417,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u35 Z2206 35),Z5960,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3488,Z6818,Z3488,Z3488⟩⟩,⟨⟨(R Z704 u80 80),(R Z4968 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1553,(R Z5520 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6158 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z6957,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,Z7243,(R u65 Z63 65)⟩,⟨(R u84 Z997 84),Z5211,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u35 Z1822 35),(R (R Z5651 u56 56) u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u57 Z2946 57),(R Z6496 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4458 u56 56) u120 120),(R (R Z7745 u28 28) u111 111),(R u71 Z329 71)⟩,⟨Z1129,(R Z5327 u93 93),Z1129,Z1129⟩,⟨(R (R Z2024 u99 99) u111 111),Z5802,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨Z3317,Z6735,Z3317,Z3317⟩⟩,⟨⟨Z531,(R (R Z4699 u56 56) u120 120),Z531,Z531⟩,⟨Z1340,Z5435,Z1340,Z1340⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,⟨Z3550,(R (R Z6845 u28 28) u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z4988 u56 56) u120 120),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R Z1600 u93 93),(R Z5553 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2611 u118 118),Z6216,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3757,Z7039,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4275,(R Z7322 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z1013 84),Z5246,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R Z5691 u100 100),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6548 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4530,(R Z7794 u111 111),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5367,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5824 u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3353,(R Z6754 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4921,Z609,Z609⟩,⟨Z1384,Z5473,Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6050,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R Z6881 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R (R Z5577 u93 93) u117 117),Z1654,Z1654⟩,⟨(R (R Z2665 u99 99) u123 123),Z6288,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3835,Z7060,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R (R Z7134 u28 28) u111 111),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z5038 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,Z5616,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6404,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z288,Z4343,(R Z7591 u28 28),Z288⟩,⟨Z1050,Z5286,Z1050,Z1050⟩,⟨(R u54 Z1940 54),Z5738,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z3119 u123 123),Z6622,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z436,Z4600,Z436,Z436⟩,⟨Z1235,Z5396,Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5860 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3441,Z6801,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z663 16),(R Z4948 u117 117),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5507 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6118,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3663,Z6909,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z4091,Z7203,Z35⟩,⟨Z932,(R Z5196 u100 100),Z932,Z932⟩,⟨(R u35 Z1767 35),Z5636,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2868,Z6450,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4408 u93 93) u117 117),Z7687,(R u7 Z316 7)⟩,⟨Z1107,(R Z5309 u117 117),Z1107,Z1107⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z5776 u56 56) u120 120),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6714,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4648,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5422 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2241 u99 99) u111 111) u123 123),Z5974,(R (R (R Z2241 u99 99) u111 111) u123 123),(R (R (R Z2241 u99 99) u111 111) u123 123)⟩,⟨Z3500,Z6823,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4973 u93 93),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1566,(R (R Z5531 u93 93) u100 100),Z1566,Z1566⟩,⟨(R u54 Z2567 54),Z6168,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3719,Z6980,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u117 117),(R (R Z7254 u28 28) u111 111),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),Z5221,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1830,(R Z5661 u100 100),Z1830,Z1830⟩,⟨(R u121 Z2951 121),Z6512,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4467,(R Z7757 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5342,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z5807 u117 117),Z2048,Z2048⟩,⟨Z3321,Z6739,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),Z4707,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5439 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6012,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,Z6851,Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z4994 u100 100),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1604,(R Z5560 u93 93),Z1604,Z1604⟩,⟨Z2620,Z6228,Z2620,Z2620⟩,⟨Z3776,(R Z7043 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,(R Z7367 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z5258,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,(R Z5696 u100 100),Z1898,Z1898⟩,⟨(R u57 Z3021 57),(R (R Z6560 u28 28) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4547,Z7810,(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2091 57),Z5831,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,Z6759,Z3373,Z3373⟩⟩,⟨⟨Z620,Z4928,Z620,Z620⟩,⟨(R Z1392 u123 123),Z5481,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2393 126),Z6058,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3614,Z6887,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u80 80),(R (R Z5583 u93 93) u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2674,Z6354,Z2674,Z2674⟩,⟨Z3854,Z7066,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,Z7143,(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5043 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,(R (R Z5622 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6412 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z292,Z4364,(R Z7596 u28 28),Z292⟩,⟨(R (R Z1075 u93 93) u117 117),Z5291,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,(R (R Z5744 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 Z3198 126),(R Z6664 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z450,(R (R Z4612 u56 56) u120 120),Z450,Z450⟩,⟨(R u57 Z1248 57),(R Z5404 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R (R Z5867 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3447,Z6807,Z3447,Z3447⟩⟩,⟨⟨Z686,(R Z4952 u93 93),Z686,Z686⟩,⟨(R Z1473 u61 61),(R Z5512 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2507,Z6128,Z2507,Z2507⟩,⟨Z3670,Z6920,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4111 u56 56) u120 120),(R Z7217 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5202,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u35 Z1779 35),Z5642,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6464,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4415 u93 93),Z7703,(R u71 Z320 71)⟩,⟨Z1114,(R Z5313 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5785 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3260 u111 111) u123 123),Z6720,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨Z491,Z4667,Z491,Z491⟩,⟨Z1320,(R Z5426 u93 93),Z1320,Z1320⟩,⟨(R u108 Z2280 108),Z5984,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3506,Z6831,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z4979 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1579,Z1579⟩,⟨(R Z2584 u58 58),Z6184,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3737,(R Z6995 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R Z7262 u111 111),(R u65 Z71 65)⟩,⟨(R u84 Z1005 84),(R Z5229 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1844 u44 44),(R Z5673 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2959 121),Z6526,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4483 u100 100),(R (R Z7766 u28 28) u111 111),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R (R Z5814 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,(R Z6745 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R Z4716 u117 117),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1368,(R Z5453 u100 100),Z1368,Z1368⟩,⟨(R Z2344 u111 111),Z6024,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3574,Z6858,Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z5000 u100 100),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5565 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z6248,Z2640,Z2640⟩,⟨Z3803,(R Z7050 u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4302 u56 56) u120 120),Z7510,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1021 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1919,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1919,Z1919⟩,⟨(R u57 Z3031 57),Z6570,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4566,(R Z7846 u111 111),(R u1 Z392 1)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5380,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2115 121),(R (R Z5836 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z6767,Z3380,Z3380⟩⟩,⟨⟨Z629,Z4932,Z629,Z629⟩,⟨Z1424,(R (R Z5491 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2407,Z6068,Z2407,Z2407⟩,⟨Z3620,(R Z6891 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),Z5024,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5591 u100 100),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2694,(R Z6362 u28 28),Z2694,Z2694⟩,⟨Z3861,Z7090,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42460 ok42460)
