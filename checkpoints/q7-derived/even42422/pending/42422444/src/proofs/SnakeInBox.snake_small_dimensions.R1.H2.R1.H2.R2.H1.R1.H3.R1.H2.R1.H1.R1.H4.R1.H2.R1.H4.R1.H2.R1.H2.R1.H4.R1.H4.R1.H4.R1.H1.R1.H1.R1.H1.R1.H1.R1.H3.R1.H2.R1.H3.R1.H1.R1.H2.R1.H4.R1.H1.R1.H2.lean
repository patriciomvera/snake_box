import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s41528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814492534374444) (lf 6125057710773940551712) (lf 57349)) (node (lf 10805829787) (lf 1035922479409578028) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327646) (lf 1103489670241091596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57181383442468) (lf 828752500516749320) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 900799099506311300) (lf 1008911876090232843) (lf 7453277330577507614758) (lf 900799099506311300)) (node (lf 3691372583) (lf 7822320309438543102010) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821735768226848774) (lf 1130491477735243802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1117015860944044039) (lf 1071965575314260038) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 8265096218100487585864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1130500274633703462) (lf 7449747535) (lf 7449747535)) (node (lf 974959) (lf 891789697402585100) (lf 974959) (lf 974959))) (node (node (lf 972878685320429704) (lf 8412697168098940895260) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802102669479) (lf 1026940568922259546) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930389) (lf 134703462613062) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260721) (lf 828747003898052630) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597573) (lf 864791193073483830) (lf 855771895499833376) (lf 1597573)) (node (lf 12953329823) (lf 8265006136212335362102) (lf 12953329823) (lf 12953329823)) (node (lf 106115557105825) (lf 1103469879568367636) (lf 106115557105825) (lf 106115557105825)) (node (lf 4353927054535982596134) (lf 7010528434717234380808) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 95118293082253) (lf 109960223342664) (lf 7969903258232626429990) (lf 95118293082253)) (node (lf 7046832167) (lf 8265123232001670463546) (lf 7046832167) (lf 7046832167)) (node (lf 57729796874311) (lf 1130522264061280282) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056403) (lf 6272586616372495335436) (lf 2056403) (lf 2056403))) (node (node (lf 46731190509587) (lf 7822194192156302082076) (lf 1071961172301447230) (lf 46731190509587)) (node (lf 12819243183) (lf 8412724213885960978504) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1130507971483648042) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 7010456383720266088468) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 8043600165833586163756) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 1103463281693196296) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 16442523728) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260753) (lf 792716004769005590) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630585349) (lf 864793387331960843) (lf 747687705076613156) (lf 4630585349)) (node (lf 3422871587) (lf 8486457137089800208438) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 1130514567077117972) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 7453340364479616499720) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 119855827861590) (lf 972870984980430890) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8486403099391829803072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 110514274869385) (lf 1103492970118201376) (lf 110514274869385) (lf 110514274869385)) (node (lf 974903) (lf 7231844329804901122060) (lf 974903) (lf 974903))) (node (node (lf 10256777031044682629126) (lf 9150404801462079504412) (lf 972886378143219782) (lf 10256777031044682629126)) (node (lf 106114751766673) (lf 8412697198885266473044) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734747664404) (lf 138000521297968) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 720657309608706068) (lf 3326223) (lf 3326223))) (node (node (lf 17594132414476) (lf 864785693569187884) (lf 17594132414476) (lf 17594132414476)) (node (lf 9224227824150620029098) (lf 138001058430984) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794711) (lf 5903624711100845686792) (lf 794711) (lf 794711)) (node (lf 3252619) (lf 6051252716781923729434) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 1035930178205564986) (lf 101166076264484) (lf 7231862348606289805445)) (node (lf 6778298403) (lf 1008906379203444790) (lf 6778298403) (lf 6778298403)) (node (lf 117111478853765) (lf 1130500273559961622) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 7969903241739952013320) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 972874283515314224) (lf 3288473613)) (node (lf 24741830492172) (lf 8265123235300205346880) (lf 24741830492172) (lf 24741830492172)) (node (lf 113263322349706) (lf 1103486373316771876) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905708437688) (lf 828755799320117260) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14563860617) (lf 8412616103305648078876) (lf 14563860617) (lf 14563860617)) (node (lf 409620) (lf 1117012562409111638) (lf 409620) (lf 409620)) (node (lf 5839052823) (lf 1130512370872401982) (lf 5839052823) (lf 5839052823)) (node (lf 3178785) (lf 855765300040679444) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 981879282807259180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592311) (lf 1130484879725854732) (lf 4362592311) (lf 4362592311)) (node (lf 15101264032) (lf 6051225685288554807304) (lf 15101264032) (lf 15101264032)) (node (lf 85771235803164) (lf 828755800259641370) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 828753601639006240) (lf 548869)) (node (lf 12819095707) (lf 7822257256844736544822) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1130514566540247052) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 738665111048454152) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 352267) (lf 105560230330375) (lf 891813892429758502) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8412616119798322495546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 1130494776270176282) (lf 127007486173379) (lf 127007486173379)) (node (lf 679987) (lf 666609717644263436) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 1035953265466703883) (lf 12348883024) (lf 5570256915)) (node (lf 3288719403) (lf 9150539933640156676168) (lf 3288719403) (lf 3288719403)) (node (lf 647239) (lf 1103490771497566246) (lf 647239) (lf 647239)) (node (lf 7919747134) (lf 909804097522712588) (lf 7919747134) (lf 7919747134))) (node (node (lf 50031738740763) (lf 8486511165991677591580) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 1117012562409242714) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 138001997692998) (lf 16711885013) (lf 16711885013)) (node (lf 3309887) (lf 828750302432985110) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 100064618528822) (lf 891800694129475616) (lf 1597575)) (node (lf 15100813469) (lf 9150449851752004452406) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305052832) (lf 1103473178103300116) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774698310208405636) (lf 116554004594699) (lf 828759099868315690) (lf 774698310208405636)) (node (lf 7046733833) (lf 8412724206189379584058) (lf 7046733833) (lf 7046733833)) (node (lf 57729259986953) (lf 1103472079396962336) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 7231817308207136849932) (lf 1728691) (lf 1728691))) (node (node (lf 5704425477) (lf 774704904928591900) (lf 891820485338775620) (lf 5704425477)) (node (lf 16040452267) (lf 8486529204579442917448) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 1103500667370799146) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 693635711844433940) (lf 3326217) (lf 3326217))) (node (node (lf 6862900449933387776138) (lf 9150404810258172526636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1103466580228128776) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020867820175514) (lf 138003205652568) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277145) (lf 101165136936982) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 954865384912748602) (lf 7010528450110397169700) (lf 4630683653)) (node (lf 11208532131) (lf 1008906378532274230) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 134700107366420) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 8781505937789120135176) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 123151745466379) (lf 101166881570864) (lf 1433739)) (node (lf 783720904639398026) (lf 8043735284817523802176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514207752328) (lf 1103500666699710496) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130791) (lf 7969714092754625363980) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 837755299711893532) (lf 118754235842640) (lf 10671546515)) (node (lf 864788446912544912) (lf 8486511196778003169364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 134703329247300) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 8043681230626878980140) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 1130511267736879112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 745551) (lf 7305577260705321746440) (lf 745551) (lf 745551)) (node (lf 774704900767711243) (lf 7010483408616565243930) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 319495) (lf 1116994971498381370) (lf 882795692287361060) (lf 319495)) (node (lf 6778363941) (lf 9150611981338590085174) (lf 6778363941) (lf 6778363941)) (node (lf 954873085387358340) (lf 1103489670912180246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927759) (lf 972852293282758664) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 119853881704459) (lf 104465953325118) (lf 5435957257)) (node (lf 97318390292621) (lf 9150566950839874437184) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436432453) (lf 1103490771363348516) (lf 5436432453) (lf 5436432453)) (node (lf 2056411) (lf 8781415867995595816972) (lf 2056411) (lf 2056411))) (node (node (lf 14563942549) (lf 8043735265026314502172) (lf 14563942549) (lf 14563942549)) (node (lf 30239992635415) (lf 1117015860944044118) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 1130522266477199422) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326241) (lf 882786897804951572) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615890572) (lf 94565114232876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341807) (lf 1130488178260787212) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 7453178234893030866952) (lf 7181475939) (lf 7181475939)) (node (lf 1008892087766876188) (lf 855785094605422618) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 286739) (lf 1035922479140667399) (lf 765699902952259616) (lf 286739)) (node (lf 53330676293661) (lf 8412553067204515938358) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738289045536) (lf 1130522263121756172) (lf 35738289045536) (lf 35738289045536)) (node (lf 9003074083391570215076) (lf 828753600028393480) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 954873081225707592) (lf 101166210678822) (lf 1400971)) (node (lf 1035923583015338118) (lf 954865381355978810) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 138001058578458) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007267) (lf 6124994649384040972300) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1117018059967332363) (lf 7453367415764194721854) (lf 14161191059)) (node (lf 3154468903) (lf 1035937872303800392) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103500667102363686) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 972854492306014220) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 1026906484061798428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925158) (lf 1035951066711900256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 138002265931850) (lf 16711885001) (lf 16711885001)) (node (lf 3227975) (lf 6272631657866327261206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 1008906381149601846) (lf 87967910199328) (lf 1335443)) (node (lf 12953329809) (lf 8265042165009354391606) (lf 12953329809) (lf 12953329809)) (node (lf 4765294659) (lf 1130500273425743892) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 855785093397463048) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647185) (lf 1008922871206674443) (lf 855777393057972266) (lf 647185)) (node (lf 57177155076104) (lf 9150611983537613340730) (lf 57177155076104) (lf 57177155076104)) (node (lf 57730333745221) (lf 1130496975696117792) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007253) (lf 7969687071156861091852) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 7379517370382741323804) (lf 1071964470836330564) (lf 117108525670547)) (node (lf 1450033) (lf 1117002666804592712) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1130534359763107882) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 6051252713483388846100) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 8264979109117012951084) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820228122) (lf 1103472077786349576) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832853205) (lf 5534653800828964536328) (lf 14832853205) (lf 14832853205)) (node (lf 3244383) (lf 7969849206241004863510) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 981886979388424203) (lf 828759099465662500) (lf 11074084997)) (node (lf 11476983971) (lf 1116992771199778870) (lf 11476983971) (lf 11476983971)) (node (lf 5704851525) (lf 1130488178931875862) (lf 5704851525) (lf 5704851525)) (node (lf 58830516477995) (lf 7969876220142187741192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695879) (lf 126452897726550) (lf 891809488611885104) (lf 1695879)) (node (lf 1417261) (lf 954868681233039424) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1130534359092019232) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 828752500785184780) (lf 2039929) (lf 2039929))) (node (node (lf 10805764245) (lf 8265006121918684200988) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 1026937270387376212) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 765693307493105684) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 9150485875051465343020) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559213) (lf 134699301863432) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 6272568599774962565128) (lf 6510288929) (lf 6510288929)) (node (lf 837755301926486044) (lf 7969714100451206758426) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1368199) (lf 954868679756480519) (lf 891802893152731172) (lf 1368199)) (node (lf 94569074278532) (lf 7822284280641524072506) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276696404100) (lf 134700241387542) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407076245678) (lf 5903624713299868942348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1117012563684425818) (lf 891820490707484740) (lf 9731940489)) (node (lf 97318390243469) (lf 9150593972437638709312) (lf 97318390243469) (lf 97318390243469)) (node (lf 5369315396) (lf 134701180911652) (lf 5369315396) (lf 5369315396)) (node (lf 2056381) (lf 882806691430170636) (lf 2056381) (lf 2056381))) (node (node (lf 12416458889) (lf 954848890023739420) (lf 12416458889) (lf 12416458889)) (node (lf 531458844581576726) (lf 126450951569494) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426882121) (lf 1103490773510832196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 909808493958610964) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 9150566939844758159404) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 1130493675819008012) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 6493974564656153624584) (lf 15504023779) (lf 15504023779)) (node (lf 85771235967004) (lf 101165405372442) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 882806692772347936) (lf 1106053)) (node (lf 10625756967207516225552) (lf 7379562420672666271798) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 1130534357749841932) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 747672310303211528) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3020038157) (lf 1008916276754251848) (lf 7969849215037097885734) (lf 3020038157)) (node (lf 3288653861) (lf 1008908577555529786) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964805) (lf 1130514567479771162) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 675616915288408076) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 909831583702794302) (lf 12013756563)) (node (lf 7449468967) (lf 8412697192288196706376) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1130534359494672422) (lf 6510223433) (lf 6510223433)) (node (lf 3285391) (lf 6051225691885624573972) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 1116978477548781596) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 1117018059967381604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 138002266128458) (lf 6107521051) (lf 6107521051)) (node (lf 3195211) (lf 828755799991205910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 1035927979182309430) (lf 828753601907441700) (lf 1089541)) (node (lf 1335331) (lf 954863182332723254) (lf 1335331) (lf 1335331)) (node (lf 6644392003) (lf 1103489670777962516) (lf 6644392003) (lf 6644392003)) (node (lf 66527500755045) (lf 101164197216264) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 1035944471856726100) (lf 909820588586516522) (lf 647215)) (node (lf 58827831877675) (lf 900825484362317888) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1103486373048336416) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147479) (lf 6125039685380314759180) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 8264961085922410414108) (lf 909835983359918150) (lf 117108525670533)) (node (lf 11215908654132681342992) (lf 1035944469373567060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1130514568956166192) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 7010483405318030360596) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 1103475376321282056) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 7305541231908302716936) (lf 14832803997) (lf 14832803997)) (node (lf 3178857) (lf 909809595080851478) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221601413) (lf 1008908580441292858) (lf 792723701350400036) (lf 13221601413)) (node (lf 15235113123) (lf 981884781439172662) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 1130493676490096662) (lf 117111478853827) (lf 117111478853827)) (node (lf 58830449360938) (lf 7969885227341442498568) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 909823888732012592) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 1026926274868330560) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979639883) (lf 1130496975964553252) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121139288) (lf 7010510422517748121612) (lf 8121139288) (lf 8121139288))) (node (node (lf 10805764233) (lf 9150449837458353291292) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 1008926169741606998) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 16443179112) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244315) (lf 891813891221798932) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682637) (lf 8412670155297269645356) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 134699302060040) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 7453160220494521352200) (lf 123709890961569) (lf 123709890961569)) (node (lf 900805696709787676) (lf 828753601236353050) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 9740205138888510980100) (lf 105558888153099) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 1026915284114751620) (lf 8412580091001303466042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 134700241584150) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973843120) (lf 6493920523659648335884) (lf 15973843120) (lf 15973843120))) (node (node (lf 11879456905) (lf 1035951066443415563) (lf 909835988728627270) (lf 11879456905)) (node (lf 130303739076749) (lf 9150620994035402981440) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 134701181108260) (lf 1695823) (lf 1695823)) (node (lf 1941725) (lf 7453340366678639755276) (lf 1941725) (lf 1941725))) (node (node (lf 828750302433935496) (lf 1026906483659030556) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 134703328395332) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260715) (lf 1071938082557263892) (lf 3260715) (lf 3260715))) (node (node (lf 253979) (lf 9150593961442522431532) (lf 253979) (lf 253979)) (node (lf 106115691372703) (lf 134702523580428) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 720650714149552136) (lf 15504007331) (lf 15504007331)) (node (lf 819749699509993516) (lf 891797395594592282) (lf 819749699509993516) (lf 819749699509993516)))))) (node (node (node (node (node (lf 90117) (lf 954857688331354156) (lf 6272631663363885400096) (lf 90117)) (node (lf 10805829783) (lf 9150620983040286703660) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299262110) (lf 1103490769752735756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531914428452) (lf 7010501413119470108680) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1138699) (lf 1008911878976176192) (lf 792724800862027814) (lf 1138699)) (node (lf 6912598055) (lf 900822185827434554) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 1103472078994309146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 111063023091786) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 8412670170690432434248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 7986864191) (lf 891789699013197836) (lf 7986864191) (lf 7986864191))) (node (node (lf 972878685320413320) (lf 981870487788011548) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642841255) (lf 9150612001129799385178) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 138001997496390) (lf 15101272277) (lf 15101272277)) (node (lf 3309873) (lf 7010456384819777716246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 864791188308672523) (lf 7969849211738563002400) (lf 1138823)) (node (lf 15100813471) (lf 8412580088802280210486) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 1130491477332590612) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 7305676339897124077576) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 1117002667811340360) (lf 8781559997477323096102) (lf 95118293049477)) (node (lf 7046750217) (lf 8412697184591615311930) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453641) (lf 134700510019610) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 6493947545257412608012) (lf 2056371) (lf 2056371))) (node (node (lf 5704425491) (lf 774704903586414620) (lf 972881980096708670) (lf 5704425491)) (node (lf 16040468655) (lf 8486511190180933402696) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1130512369530224682) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7231817312605183361044) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820755) (lf 8264961094718503436332) (lf 120407194820755) (lf 120407194820755)) (node (lf 136352328261814) (lf 1130484879457419272) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 16845176912) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342673) (lf 882806692101259286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 864793392365174842) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 6644097059) (lf 954863183674900534) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 134700107169812) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 855758701360300040) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433745) (lf 119852807929867) (lf 855785096081817648) (lf 1433745)) (node (lf 102816082665643) (lf 900825485704495168) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 1130514567882424352) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238822162438) (lf 7084387479601361141788) (lf 1071965570348154950) (lf 10256777044238822162438)) (node (lf 12953460909) (lf 8486484175180238897236) (lf 12953460909) (lf 12953460909)) (node (lf 48384216432660) (lf 1130534360165761072) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 15944663597068) (lf 9150449846254446313516) (lf 15944663597068) (lf 15944663597068)) (node (lf 9224227824150620029082) (lf 1103486371437723656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510272543) (lf 6124985639985762959368) (lf 6510272543) (lf 6510272543)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 102261695397899) (lf 972878685588357156) (lf 1105927)) (node (lf 368677) (lf 9150593966940080570422) (lf 368677) (lf 368677)) (node (lf 125907571875973) (lf 134702523662358) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 909801898499457032) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957261) (lf 1026940571136852058) (lf 882809992917844030) (lf 5435957261)) (node (lf 26391299260428) (lf 8412697187890150195264) (lf 26391299260428) (lf 26391299260428)) (node (lf 119860593516682) (lf 1130507971080994852) (lf 119860593516682) (lf 119860593516682)) (node (lf 1121531563521802424) (lf 7010528436916257636364) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139159) (lf 8486403079600620503068) (lf 14564139159) (lf 14564139159)) (node (lf 3355738132) (lf 1026943867054456918) (lf 3355738132) (lf 3355738132)) (node (lf 7986667543) (lf 1130514569895690302) (lf 7986667543) (lf 7986667543)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 1008900880974135340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576148527) (lf 1103464381473275916) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 6272586614173472079880) (lf 123709823844512) (lf 123709823844512)) (node (lf 981870486713761803) (lf 7453250302382673575962) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 155659) (lf 1008900883859898412) (lf 7305658338692754096160) (lf 155659)) (node (lf 12819095703) (lf 837769592020877366) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 134699570298892) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 738665112659066888) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 614411) (lf 105560230330379) (lf 909828290939273254) (lf 614411)) (node (lf 127005875298467) (lf 8486403096093294919738) (lf 127005875298467) (lf 127005875298467)) (node (lf 927851487757353094) (lf 1130496975293464602) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 64877763379250) (lf 8781316788803793485836) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 130854232637520) (lf 10134659219)) (node (lf 3288719399) (lf 981894675970048072) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130512369261789222) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 8781559983183671934988) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 1008892085552283676) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322647) (lf 8486529217773582450784) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 1103512763877933126) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 100064886964278) (lf 909815091028377632) (lf 1204363)) (node (lf 106113677893777) (lf 7822320307239519846454) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194036617376) (lf 1130494775867523092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143297191) (lf 7453277314084833198088) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907479523466) (lf 116557561380948) (lf 855785095679164458) (lf 774704907479523466)) (node (lf 7046832137) (lf 8486511182484352008250) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852101) (lf 1130493677161185312) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224480056518695862450) (lf 7305604284502109274124) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046450943836164) (lf 9150359765465805717532) (lf 909834883848290372) (lf 10182981046450943836164)) (node (lf 12819226791) (lf 1026930673317609544) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1130522265135022122) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 7084387488397454164012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1130534362850115672) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342681) (lf 7305766419586253045782) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 102263641784378) (lf 7231889378995314442276) (lf 4630814725)) (node (lf 11476967587) (lf 1026920777310191670) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 137998642249748) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 7305793433487435923464) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695883) (lf 123154631229526) (lf 101166881767472) (lf 1695883)) (node (lf 837765199746654346) (lf 8265096213702441074752) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 972888033719779464) (lf 1130522264463933472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130743) (lf 720652913172807692) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 9150422815860589019164) (lf 130849266532432) (lf 12282159251)) (node (lf 1466419) (lf 1008922871877861460) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 134703463465030) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 7305658332095684329492) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682651) (lf 8412616112101741101100) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559227) (lf 1103490769484300296) (lf 12953559227) (lf 12953559227)) (node (lf 12913153246644708950046) (lf 666607517010395144) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 774704907143184412) (lf 7231844337501482516506) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 882795693897973796) (lf 581639)) (node (lf 6778298373) (lf 9150620988537844842550) (lf 6778298373) (lf 6778298373)) (node (lf 1026930679425286276) (lf 1103490770423824406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 1071931485487693832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 119856096428122) (lf 972881985465417790) (lf 3288604689)) (node (lf 95119232770189) (lf 8412724209487914467392) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436432397) (lf 1130512369127571492) (lf 5436432397) (lf 5436432397)) (node (lf 2056379) (lf 828759097855049740) (lf 2056379) (lf 2056379))) (node (node (lf 12416360585) (lf 8265096193911231774748) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 1035953265466703958) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 134702925938750) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 891794095449096212) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1116987273641639980) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 1103469879031496716) (lf 4228309039) (lf 4228309039)) (node (lf 7181492323) (lf 693629114774667272) (lf 7181492323) (lf 7181492323)) (node (lf 1026906486276390940) (lf 882806692369694746) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 548883) (lf 1035922481624170540) (lf 828759099197227040) (lf 548883)) (node (lf 10625612834976808796176) (lf 8486340043499488362550) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362469408) (lf 134699570495500) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820014244) (lf 7010510420318724866056) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1663115) (lf 109960223178824) (lf 1071957877524906022) (lf 1663115)) (node (lf 1035927981061849222) (lf 8265096210403906191418) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1130507970409906202) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007251) (lf 6272568601973985820684) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 891817185193279550) (lf 10403111059)) (node (lf 4228243499) (lf 109958277021768) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1130522264866586662) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 9150621011627589025888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554312) (lf 1103500669518282826) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260743) (lf 828753600967917590) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 1008906378532012043) (lf 972865487422292000) (lf 1597587)) (node (lf 15100813457) (lf 8412616117599299239990) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 134702523645972) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 882806691161735176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253963) (lf 1008922874092453972) (lf 882798992432857130) (lf 253963)) (node (lf 1400875) (lf 9150620990736868098106) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1130500274231050272) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 693631315408535564) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 7822239228152575868956) (lf 972885278631592004) (lf 10537312389)) (node (lf 4362477615) (lf 981901273039814740) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 138001058758704) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 6125039689778361270292) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 837764095804915756) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 1130493675550572552) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832853149) (lf 5682227753418909384712) (lf 14832853149) (lf 14832853149)) (node (lf 3277151) (lf 891795194960723990) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 12013854883) (lf 8265123229802647207990) (lf 12013854883) (lf 12013854883)) (node (lf 6778593349) (lf 1103469879702585366) (lf 6778593349) (lf 6778593349)) (node (lf 60480320979018) (lf 882780300735184904) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433759) (lf 126450683002891) (lf 891809490222497840) (lf 1433759)) (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107521091) (lf 1103473179177041956) (lf 6107521091) (lf 6107521091)) (node (lf 66528440295513) (lf 7010501415318493364236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10134659209) (lf 8412580074508629049372) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 9150611997831264501844) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 16443179088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326231) (lf 792714903646765076) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 954857684774584364) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559197) (lf 137997836746760) (lf 12953559197) (lf 12953559197)) (node (lf 6510223393) (lf 828744803935240200) (lf 6510223393) (lf 6510223393)) (node (lf 864776894657298443) (lf 6272631660065350516762) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1630343) (lf 954868679756480523) (lf 909817290051633188) (lf 1630343)) (node (lf 125355869642914) (lf 864793388808405050) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 137998776270870) (lf 1630279) (lf 1630279)) (node (lf 16040960177) (lf 6051198665889813790732) (lf 16040960177) (lf 16040960177))) (node (node (lf 10805715085) (lf 1026943869403299936) (lf 909834889216999492) (lf 10805715085)) (node (lf 130304007577765) (lf 8486529200181396406336) (lf 130304007577765) (lf 130304007577765)) (node (lf 5369315340) (lf 137999715794980) (lf 5369315340) (lf 5369315340)) (node (lf 2007277) (lf 909828289194442764) (lf 2007277) (lf 2007277))) (node (node (lf 14563942537) (lf 9150539909450900865052) (lf 14563942537) (lf 14563942537)) (node (lf 531454995955236886) (lf 1117019159478976598) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332287332425) (lf 1130512371275055172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162411) (lf 909808495569223700) (lf 3162411) (lf 3162411))) (node (node (lf 270367) (lf 8412724198492798189612) (lf 270367) (lf 270367)) (node (lf 106115691405487) (lf 1130494775330652172) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 828750301493461000) (lf 15369789635) (lf 15369789635)) (node (lf 1116978477548142603) (lf 7453340374375221149722) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 891813892027105312) (lf 1138821)) (node (lf 10805829789) (lf 7822284278442500816950) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389089) (lf 1103464382010146836) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 747672311913824264) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1946263557) (lf 1008916277022687304) (lf 7453376409769309945894) (lf 1946263557)) (node (lf 2617548809) (lf 1035930175722405946) (lf 2617548809) (lf 2617548809)) (node (lf 57729259987013) (lf 134700509823002) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 675616916899020812) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 909831585313407038) (lf 14161240211)) (node (lf 7449600047) (lf 8486484168583169130568) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 1130500274902138922) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293443) (lf 6125012668180596998164) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 7379517379178834346028) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 1117019159479009382) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 1130534361910591562) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178833) (lf 765694405394120726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 100064887128118) (lf 7305658340891777351716) (lf 872488965)) (node (lf 2617548835) (lf 8043735279319965663286) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1103490770289606676) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 972878683709308936) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 116557561544788) (lf 909820590197129258) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 8043681241621995257920) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 1130507970812559392) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147447) (lf 6272613637970259607564) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 8412535038512355262492) (lf 8781560015069509140550) (lf 954848892909928580)) (node (lf 106114751783085) (lf 116555346788436) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216547396) (lf 138000521101360) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 18143888187405) (lf 8043645201829859950636) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1130496974085505032) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008927827197329564) (lf 630578719991365640) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 972859988790345750) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1026922976333217803) (lf 855785095276511268) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 9150566945342316298294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1103473178237517846) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941733) (lf 891787499989942280) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 136348770959446) (lf 972874282441506864) (lf 1187857)) (node (lf 216197523944275980) (lf 1035933474257289280) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 58829979607107) (lf 1130500274499485732) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121024600) (lf 7305658327697637818380) (lf 8121024600) (lf 8121024600))) (node (node (lf 12416458903) (lf 7822320292945868685340) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 1026940568519524438) (lf 12550824083) (lf 12550824083)) (node (lf 5973401671) (lf 16845832296) (lf 5973401671) (lf 5973401671)) (node (lf 3277083) (lf 101165002522644) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 8486457131592242069548) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244535) (lf 137997836943368) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101296856) (lf 675614716265152520) (lf 15101296856) (lf 15101296856)) (node (lf 954848892238331932) (lf 7010510430214329516058) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9731907717) (lf 981890277923356683) (lf 7010528451209908797478) (lf 9731907717)) (node (lf 125355869642884) (lf 8486367067296275890234) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687948871) (lf 137998776467478) (lf 56630687948871) (lf 56630687948871)) (node (lf 1949872) (lf 828743704692031500) (lf 1949872) (lf 1949872))) (node (node (lf 11879587985) (lf 123154362876000) (lf 108863999836230) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1116998268758081600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 137999715991588) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 855760900383555596) (lf 1941693) (lf 1941693))) (node (node (lf 972865490509791368) (lf 85769021210652) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015777091735) (lf 1008926170412744794) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565960) (lf 1103500669115629636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3309867) (lf 972858890352525332) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 8486529189186280128556) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 138001058463756) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069)) (node (lf 837764098019508268) (lf 972862187813601306) (lf 837764098019508268) (lf 837764098019508268)))))) (node (node (node (node (node (lf 155653) (lf 94567328825388) (lf 738678306798600224) (lf 155653)) (node (lf 12819112095) (lf 1116987273641803820) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 1130512367516958732) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57181383196708) (lf 7305649318299359805448) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 106507) (lf 1026926277485690944) (lf 855785095410728998) (lf 106507)) (node (lf 6912663591) (lf 8043681238323460374586) (lf 6912663591) (lf 6912663591)) (node (lf 127007083520195) (lf 1130493676758532122) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 666609716033650700) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1117015860944044043) (lf 111063023288394) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 8486457146985404858440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647243) (lf 138001058676774) (lf 647243) (lf 647243)) (node (lf 974911) (lf 909804095912099852) (lf 974911) (lf 974911))) (node (node (lf 1269787) (lf 9150566931048665137180) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1035947768177016922) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 1103500669249847366) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244351) (lf 693636811356061718) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 900819990092513334) (lf 855771897110446112) (lf 1204359)) (node (lf 10805813393) (lf 8486367065097252634678) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118384) (lf 1103472078591655956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526567) (lf 765686710423339016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 91266445082662) (lf 6346382602072256233604)) (node (lf 3288637449) (lf 981886980462428218) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 137999044902938) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 8412490002516081475612) (lf 891820483728162884) (lf 46731190509573)) (node (lf 11745452199) (lf 1008916274808094792) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 1130514568553513002) (lf 5704933443) (lf 5704933443)) (node (lf 3227913) (lf 7305604288900155785236) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 8412535047308448284716) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 1103464381204840456) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 138004682096720) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178841) (lf 909828289865531414) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 900822189384204346) (lf 6494019616045590200356) (lf 2483134469)) (node (lf 3422904355) (lf 9150539923744552026166) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 137998642053140) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 7969849198544423469064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 119856096297046) (lf 882806693846089776) (lf 1695889)) (node (lf 102815948431523) (lf 9150485886046581620800) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502109321) (lf 134700912476192) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798647) (lf 7453205258689818394636) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044239291965446) (lf 8043618171436002656284) (lf 111057654382666) (lf 10256777044239291965446)) (node (lf 11879686289) (lf 9150566961834990714964) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 134702926594110) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195157) (lf 720657311219318804) (lf 3195157) (lf 3195157))) (node (node (lf 17594132365324) (lf 7822320301741961707564) (lf 17594132365324) (lf 17594132365324)) (node (lf 9224227824150619963546) (lf 1130507969201946632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794655) (lf 828743704423596040) (lf 794655) (lf 794655)) (node (lf 3219847) (lf 6272613645666841002010) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 102263910383674) (lf 101166076461092) (lf 73735)) (node (lf 6778363941) (lf 8486529194683838267446) (lf 6778363941) (lf 6778363941)) (node (lf 125908377182341) (lf 138001058545686) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833871) (lf 972852292208951304) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731785) (lf 1035947767908483083) (lf 891817192172601406) (lf 2214731785)) (node (lf 97318390292645) (lf 8486484164185122619456) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860392116362) (lf 1103489671851704356) (lf 119860392116362) (lf 119860392116362)) (node (lf 1121531563521802424) (lf 7305676342096147333132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805747849) (lf 9150485866255372320796) (lf 10805747849) (lf 10805747849)) (node (lf 294932) (lf 1035951066443415638) (lf 294932) (lf 294932)) (node (lf 1777753) (lf 138001460625470) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7453367392674450538516) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 1026915279752052780) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576148511) (lf 1130485979237498892) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 7010456377123196321800) (lf 1859683) (lf 1859683)) (node (lf 981870490002604060) (lf 765696606027989018) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 286731) (lf 1026915279751708683) (lf 747685506053357600) (lf 286731)) (node (lf 855771900802187414) (lf 8043618185729653817398) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362584112) (lf 137998105182220) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260004) (lf 6272640657369000624136) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155211) (lf 1116998268757737483) (lf 101166210482214) (lf 1155211)) (node (lf 127005875364007) (lf 900822187169611834) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 1130500273828397082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 5682272791614206427148) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 125351439925259) (lf 118759604682840) (lf 10403094675)) (node (lf 4228259887) (lf 1008916274136924232) (lf 4228259887) (lf 4228259887)) (node (lf 909391) (lf 1130514568285077542) (lf 909391) (lf 909391)) (node (lf 3187075) (lf 972854491232206860) (lf 3187075) (lf 3187075))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 1026943867457142880) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 1130534361642156102) (lf 15101272265) (lf 15101272265)) (node (lf 3162439) (lf 720658409120333846) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 981884783653765174) (lf 909815092638990368) (lf 1335435)) (node (lf 123705863938193) (lf 900819986804178998) (lf 123705863938193) (lf 123705863938193)) (node (lf 869298094524989600) (lf 1103475377126588436) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108016365720846534) (lf 792708306576998408) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774704907278172292) (lf 981901276328181844) (lf 909828291207708714) (lf 774704907278172292)) (node (lf 26390829498376) (lf 9150593969139103825978) (lf 26390829498376) (lf 26390829498376)) (node (lf 57729796874309) (lf 1103473178908606496) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040053) (lf 7453178237092054122508) (lf 2040053) (lf 2040053))) (node (node (lf 10537312403) (lf 6863008536317934354460) (lf 972885277557784644) (lf 10537312403)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 134701583761450) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 693635713455046676) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539944263818) (lf 7379535393577343860780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820293674) (lf 1103469878763061256) (lf 34088820293674) (lf 34088820293674)) (node (lf 1126020317460381850) (lf 138004682096744) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162463) (lf 7453340372176197894166) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 102260353220619) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 12013838499) (lf 1035927976699150390) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1130534358286712852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757368004680) (lf 7453367386077380771848) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1302663) (lf 125353386082390) (lf 855780691592855600) (lf 1302663)) (node (lf 837764100167843978) (lf 8412670166292385923136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118760746303624) (lf 134700912672800) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781943) (lf 6125057699778824273932) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 7822284264148849655836) (lf 1071975465952804952) (lf 12282224791)) (node (lf 450611) (lf 9150593983432754987092) (lf 450611) (lf 450611)) (node (lf 121510330671253) (lf 138001998348358) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 747678908983590932) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 8486403088396713525292) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 1130512367248523272) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7969660047360073564168) (lf 1843297) (lf 1843297)) (node (lf 819740903416971292) (lf 7305631313796454940698) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1122439) (lf 900825483422728203) (lf 8781532974780047196196) (lf 1122439)) (node (lf 125905692565667) (lf 1116992771199942710) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1130512368188047382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911055) (lf 5534689831825006821388) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 1117012562409111559) (lf 104465953521726) (lf 5436088337)) (node (lf 103915460059277) (lf 8486511185782886891584) (lf 103915460059277) (lf 103915460059277)) (node (lf 5033730061) (lf 1103492970386636836) (lf 5033730061) (lf 5033730061)) (node (lf 2056429) (lf 7453277316283856453644) (lf 2056429) (lf 2056429))) (node (node (lf 14563844233) (lf 8412670146501176623132) (lf 14563844233) (lf 14563844233)) (node (lf 65424633159703) (lf 125351439925334) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 138001460822078) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 7969885233938512265236) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 8265123224305089069100) (lf 2214846491) (lf 2214846491)) (node (lf 4228309023) (lf 1130491476795719692) (lf 4228309023) (lf 4228309023)) (node (lf 7181459523) (lf 6051252706886319079432) (lf 7181459523) (lf 7181459523)) (node (lf 1035913683047514123) (lf 909828290133966874) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548899) (lf 94565113888779) (lf 792721500716531744) (lf 548899)) (node (lf 10625756950164884652048) (lf 837769593363054646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691421881) (lf 137998105378828) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 7305658325498614562824) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 981894678989979720) (lf 7305766428382346068006) (lf 1155085)) (node (lf 1035927981531652230) (lf 9150539925943575281722) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 1130511268944838682) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 828744804203675660) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 126450951569419) (lf 7969885257028256448574) (lf 12013723795)) (node (lf 7449468971) (lf 1117002666804428872) (lf 7449468971) (lf 7449468971)) (node (lf 130855776895174) (lf 137999850209318) (lf 130855776895174) (lf 130855776895174)) (node (lf 3252619) (lf 675621313334919188) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 1035913683316555804) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 1117015860944126048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1130522267282505802) (lf 1794139) (lf 1794139)) (node (lf 3293511) (lf 7010510428015306260502) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 1008906381418037302) (lf 6272640672762163413028) (lf 1597603)) (node (lf 15101075617) (lf 8486403093894271664182) (lf 15101075617) (lf 15101075617)) (node (lf 5033746499) (lf 1103486372243030036) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 891813890416492552) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385035) (lf 1026937272601968724) (lf 891806190077001770) (lf 385035)) (node (lf 58827026571307) (lf 1116994970223198266) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259970569) (lf 134702523744288) (lf 57729259970569) (lf 57729259970569)) (node (lf 991351) (lf 8781343810401557757964) (lf 991351) (lf 991351))) (node (node (lf 14295474325) (lf 819740899860201500) (lf 1071964470836527172) (lf 14295474325)) (node (lf 4362477613) (lf 1008922871206690900) (lf 4362477613) (lf 4362477613)) (node (lf 981901281160872082) (lf 1130507971886301232) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 6272613642368306118676) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 9150422824656682041388) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559979) (lf 1103473177297993736) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 5903588682303826657288) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 891795196571336726) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1008908577555300359) (lf 7453277329477995986980) (lf 10000375941)) (node (lf 15235080355) (lf 8412697182392592056374) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 1130491477466808342) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320978986) (lf 7453376393276635529224) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695903) (lf 7114244107) (lf 909823887121399856) (lf 1695903)) (node (lf 26941055131661) (lf 981890277923536960) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181262915) (lf 1130494776941264932) (lf 7181262915) (lf 7181262915)) (node (lf 66528373178456) (lf 7453223273088327909388) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12416376981) (lf 8486367050803601473564) (lf 12416376981) (lf 12416376981)) (node (lf 12282388643) (lf 9150621005030519259220) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 16845832272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 792714905257377812) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682645) (lf 8043735273822407524396) (lf 121506840682645) (lf 121506840682645)) (node (lf 12684992669) (lf 1103500665089097736) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 7010438362724686807048) (lf 53332287299617) (lf 53332287299617)) (node (lf 864776899690758172) (lf 6493992588950267789338) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1122313) (lf 954868683447631936) (lf 90166933454884) (lf 1122313)) (node (lf 1026915284114751620) (lf 8043645209526441345082) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655337027) (lf 1103500666028621846) (lf 47833655337027) (lf 47833655337027)) (node (lf 1949932) (lf 6124985642184786214924) (lf 1949932) (lf 1949932))) (node (node (lf 11879456909) (lf 1026943867054456843) (lf 107764488208452) (lf 11879456909)) (node (lf 103915728511117) (lf 1026926275271098432) (lf 103915728511117) (lf 103915728511117)) (node (lf 4966613004) (lf 1103500666968145956) (lf 4966613004) (lf 4966613004)) (node (lf 2007261) (lf 101164465651724) (lf 2007261) (lf 2007261))) (node (node (lf 14564139169) (lf 981870486714236956) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091763) (lf 136347495776342) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1103492972534120516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 972858889278717972) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 8486511174787770613804) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 1103475376589717516) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 7305631303900850290696) (lf 15369789603) (lf 15369789603)) (node (lf 1116978478823964700) (lf 855768596964950042) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1204357) (lf 837769595309211702) (lf 101165807829024) (lf 1204357)) (node (lf 106113677910173) (lf 864791189785149494) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1103466581033435156) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 8781397851398063046664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3020136461) (lf 1026930675263766600) (lf 891803991053746214) (lf 3020136461)) (node (lf 7046750245) (lf 102261695627322) (lf 7046750245) (lf 7046750245)) (node (lf 40136939708425) (lf 137999044706330) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 6051225687487578062860) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 136347495776267) (lf 972881979022901310) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 981894677043822664) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 134702523826218) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 6272586620770541846548) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 7822239236948668891180) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 1103458883646619656) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033282596890) (lf 134704670638160) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211601) (lf 765694407004733462) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 1116992771199516683) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 2885984291) (lf 8265096208204882935862) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1130512368053829652) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 101164197412872) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187979) (lf 1117009263874179083) (lf 972870983906623530) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8265042170506912530496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 1103489671583268896) (lf 57730333745161) (lf 57730333745161)) (node (lf 974951) (lf 828750301761896460) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 8486322014807327686684) (lf 972886377069412422) (lf 1237015)) (node (lf 11879702701) (lf 1117009263874195540) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547348) (lf 1130522265537675312) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 144131132739452940) (lf 8265006130714777223212) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105015911211163) (lf 1130500272620437512) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510305367) (lf 630578721601978376) (lf 6510305367) (lf 6510305367)) (node (lf 3309935) (lf 82470352060438) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 1026922978950807610) (lf 882806693040783396) (lf 13221666949)) (node (lf 1351717) (lf 8412724203990356328502) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1130494776001740822) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941677) (lf 8781541966586139164680) (lf 1941677) (lf 1941677))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 96764003221552) (lf 1140957193)) (node (lf 26391299309604) (lf 105560230510656) (lf 26391299309604) (lf 26391299309604)) (node (lf 99740291233317385788735498) (lf 134702523777060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905775325369) (lf 7453232280287582666764) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563942551) (lf 900805693153017884) (lf 14563942551) (lf 14563942551)) (node (lf 837769598262853778) (lf 1035947767908483158) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973401623) (lf 138004682702958) (lf 5973401623) (lf 5973401623)) (node (lf 3293467) (lf 101165002719252) (lf 3293467) (lf 3293467))) (node (node (lf 121506572181645) (lf 954857686116761644) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592315) (lf 1130534357481406472) (lf 4362592315) (lf 4362592315)) (node (lf 123709823844512) (lf 675614717875765256) (lf 123709823844512) (lf 123709823844512)) (node (lf 85770967367708) (lf 7305658335394219212826) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13490004101) (lf 981890281211904064) (lf 7453250308979743342630) (lf 13490004101)) (node (lf 1368103) (lf 864793390150582330) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1130534358420930582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1933488) (lf 7010429357724455305228) (lf 1933488) (lf 1933488))) (node (node (lf 792721505079361672) (lf 123152416636939) (lf 972886383511928902) (lf 792721505079361672)) (node (lf 8707709976289488486564) (lf 954873077937373256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 1130534359360454692) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 855760901994168332) (lf 1810621) (lf 1810621))) (node (node (lf 972878685320429716) (lf 1116978477548617756) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802505339063) (lf 9150593986731289870426) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 134703328591940) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326251) (lf 5903651740395191353366) (lf 3326251) (lf 3326251))) (node (node (lf 253975) (lf 1026915280154820652) (lf 253975) (lf 253975)) (node (lf 7084410014100092207262) (lf 1103486371706159116) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139018789) (lf 6272631650169745866760) (lf 57731139018789) (lf 57731139018789)) (node (lf 864785690750451723) (lf 84669375315994) (lf 864785690750451723) (lf 864785690750451723)))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 6494001599448057430048) (lf 286725)) (node (lf 10671579287) (lf 7379535399074901999670) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 1103492968776024076) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909316706469) (lf 7453223270889304653832) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 1035933476740448320) (lf 882806693175001126) (lf 221195)) (node (lf 30239724199971) (lf 8265042167208377647162) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486189767) (lf 1103473178505953306) (lf 127007486189767) (lf 127007486189767)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 1117015862219309152) (lf 118759604551760) (lf 3422773267)) (node (lf 1433647) (lf 954873079279550536) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130507971215212582) (lf 7449731147) (lf 7449731147)) (node (lf 909375) (lf 7969903243938975268876) (lf 909375) (lf 909375))) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 9150621008329054142554) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 134703462809670) (lf 14564368585) (lf 14564368585)) (node (lf 3277119) (lf 693636812966674454) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 954863185889493046) (lf 891800692518862880) (lf 1335431)) (node (lf 12953329821) (lf 864791191127326774) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118368) (lf 1130493676355878932) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 702640716170477700) (lf 116557292945492) (lf 972868785957175334) (lf 702640716170477700)) (node (lf 7046832165) (lf 9150566947541339553850) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 1130534358689366042) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 5704491029) (lf 8486276978811053899804) (lf 7969885260326791331908) (lf 5704491029)) (node (lf 12819226795) (lf 9150593976835685220424) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 138000118448170) (lf 5704933395) (lf 5704933395)) (node (lf 3260681) (lf 7453178241490100633620) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 8486322023603420708908) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115755) (lf 1130485978969063432) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126020867820241050) (lf 134704670769240) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227993) (lf 101165136740374) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483200005) (lf 954865384644313146) (lf 828755800930730020) (lf 2483200005)) (node (lf 6644129827) (lf 981884780365398070) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 1103500665894404116) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 855758702970912776) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 123154362794070) (lf 891813893100847152) (lf 1302667)) (node (lf 6862972516324592599178) (lf 954868679890862144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760746303684) (lf 137999447359520) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986667575) (lf 720652911562194956) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 8264979100320919928860) (lf 972888577166475338) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 8412724220483030745172) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 138001461477438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 8781370836397368541204) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 900814489246040108) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224218816401005428890) (lf 1103489669972656136) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 745559) (lf 7231790284410349322248) (lf 745559) (lf 745559)) (node (lf 100064886702087) (lf 828750302701420570) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 188423) (lf 1116994970222805003) (lf 7305793448880598712356) (lf 188423)) (node (lf 827429) (lf 1026920777712959542) (lf 827429) (lf 827429)) (node (lf 1026937276696404162) (lf 1130507970141470742) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960495) (lf 74773770665992) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473609) (lf 1035947770391609434) (lf 909831590682116158) (lf 3288473609)) (node (lf 103915728511147) (lf 981890278997311552) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982089117834) (lf 1130511269615927332) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905573990584) (lf 7453250294686092181516) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12416458901) (lf 954848888681562140) (lf 12416458901) (lf 12416458901)) (node (lf 1499191) (lf 123152416637014) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1103500668712976446) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 882786896194338836) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1035922479141011500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341815) (lf 1103466580496564236) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 7305604282303086018568) (lf 6913040483) (lf 6913040483)) (node (lf 1008892084880637963) (lf 792718202181648410) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 548875) (lf 1026915282369413164) (lf 7453250305681208459296) (lf 548875)) (node (lf 1318945) (lf 8264979114614571089974) (lf 1318945) (lf 1318945)) (node (lf 4362584096) (lf 1103500665357533196) (lf 4362584096) (lf 4362584096)) (node (lf 1099004218327990436) (lf 6494001586253917896712) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 972878685722574886) (lf 1269899)) (node (lf 819750800901554310) (lf 9150485882748046737466) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 134702523695130) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056437) (lf 6051207673089068548108) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 125353654567012) (lf 130854232637544) (lf 12013707411)) (node (lf 7449485359) (lf 1026930672914841672) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 137999850012710) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 76972793921548) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 9150612004428334268512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 134703731048522) (lf 16711950553) (lf 16711950553)) (node (lf 3211591) (lf 720658410730946582) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 1008906378532012039) (lf 972865486348484640) (lf 1597579)) (node (lf 123708011454621) (lf 8043681236124437119030) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 1130496974890811412) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 792708308187611144) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 1008922873824018516) (lf 101166479114282) (lf 253969)) (node (lf 57177826181156) (lf 8486529196882861523002) (lf 57177826181156) (lf 57177826181156)) (node (lf 44535120437257) (lf 1130494776672829472) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 693631313797922828) (lf 2007269) (lf 2007269))) (node (node (lf 14295408787) (lf 7084369465202851627036) (lf 107759119499332) (lf 14295408787)) (node (lf 16040583343) (lf 9150620998433449492552) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 138000118644778) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 8781343814799604269076) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 8043618180232095678508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34088820293658) (lf 1130491476527284232) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 3211615) (lf 855766397941694486) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 102263910219834) (lf 765702101975515172) (lf 10000343173)) (node (lf 15235063971) (lf 100062672371766) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1103466581167652886) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 882780299124572168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 125353654517846) (lf 855780693203468336) (lf 1433735)) (node (lf 837765199679471754) (lf 8486457142587358347328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118760746287240) (lf 137999447556128) (lf 118760746287240) (lf 118760746287240)) (node (lf 136356019617974) (lf 6272631652368769122316) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 819742003734659206) (lf 8043645193033766928412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 483379) (lf 8486529211176512684116) (lf 483379) (lf 483379)) (node (lf 9003002018649834406084) (lf 134703731900490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 765693305882492948) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230805) (lf 900814490588217388) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 1130514566271811592) (lf 12685107357) (lf 12685107357)) (node (lf 6510288977) (lf 666607518621007880) (lf 6510288977) (lf 6510288977)) (node (lf 837755296490422283) (lf 720660608143589402) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1237127) (lf 900825487919087680) (lf 891802891542118436) (lf 1237127)) (node (lf 125905692565637) (lf 7379562422871689527354) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1130514567211335702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1117012562409111563) (lf 1071961177267748926) (lf 5436219409)) (node (lf 103915728511141) (lf 1008911876761583680) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436383245) (lf 1130514568150859812) (lf 5436383245) (lf 5436383245)) (node (lf 2056413) (lf 855785093665898508) (lf 2056413) (lf 2056413))) (node (node (lf 14564139157) (lf 8486457122796149047324) (lf 14564139157) (lf 14564139157)) (node (lf 531458844581576742) (lf 1117018059967332438) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526963769431) (lf 1130534361105285182) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 891794097059708948) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 1103472078054785036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181459491) (lf 6125039683181291503624) (lf 7181459491) (lf 7181459491)) (node (lf 1035913685531148316) (lf 101165405175834) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 792721502327144480) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 9150422830154240180278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 1103512759985618956) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 7453232278088559411208) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 24740957921293) (lf 981894679258415176) (lf 7453340380972290916390) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 981886979388653626) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1130512368456482842) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 7453160222693544607756) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 126453166194790) (lf 891817186803892286) (lf 14161207443)) (node (lf 4228243495) (lf 8265123239698251857992) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 1103512761730449446) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 675621314945531924) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 9150620974244193681436) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 9150621013826612281444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586635) (lf 134703731245130) (lf 6107586635) (lf 6107586635)) (node (lf 3342663) (lf 747680008495218710) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 1026920779927552054) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 9150485880549023481910) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5570650179) (lf 1130507970007253012) (lf 5570650179) (lf 5570650179)) (node (lf 9076870067985174806694) (lf 909828288926007304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385031) (lf 1035944469373550603) (lf 891806191687614506) (lf 385031)) (node (lf 32438613270563) (lf 7822320312737077985344) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333810761) (lf 138001058627616) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147495) (lf 6051252709085342334988) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408773) (lf 8043600157037493141532) (lf 909835981749305414) (lf 14295408773)) (node (lf 4362477585) (lf 1026937269984608340) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 828750302298767380) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 7822284272944942678060) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1130494775062216712) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 7010393326728413020168) (lf 15101304989) (lf 15101304989)) (node (lf 3342687) (lf 909809593470238742) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 1008908580172857402) (lf 792723699739787300) (lf 11074117765)) (node (lf 12013887651) (lf 8486484158687564480566) (lf 12013887651) (lf 12013887651)) (node (lf 6778691653) (lf 1103472078725873686) (lf 6778691653) (lf 6778691653)) (node (lf 60480320782378) (lf 891787498379329544) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695919) (lf 9329000534) (lf 7969903263730184568880) (lf 1695919)) (node (lf 24741897609229) (lf 1008911876090413120) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181393995) (lf 1103475378200330276) (lf 7181393995) (lf 7181393995)) (node (lf 8121139304) (lf 828753600296828940) (lf 8121139304) (lf 8121139304))) (node (node (lf 14563860629) (lf 864776897476165660) (lf 14563860629) (lf 14563860629)) (node (lf 12282388627) (lf 1117009263874359380) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 134704671424600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 8265096202707324796972) (lf 103914654638221) (lf 103914654638221)) (node (lf 864795044787617948) (lf 1130522262853320712) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332220182560) (lf 7305586267904576503816) (lf 53332220182560) (lf 53332220182560)) (node (lf 900805696441352220) (lf 6272640667264605274138) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 4899086345) (lf 105562176667712) (lf 972867686445547556) (lf 4899086345)) (node (lf 125355399856260) (lf 8265006138411358617658) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834058006599) (lf 1130522263792844822) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973843120) (lf 6272559594774731063308) (lf 15973843120) (lf 15973843120))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 107764488405060) (lf 10805715081)) (node (lf 130304007577741) (lf 9150611986836148224064) (lf 130304007577741) (lf 130304007577741)) (node (lf 5369266188) (lf 1130522264732368932) (lf 5369266188) (lf 5369266188)) (node (lf 2007229) (lf 101164465848332) (lf 2007229) (lf 2007229))) (node (node (lf 14564139145) (lf 1008892084881113116) (lf 14564139145) (lf 14564139145)) (node (lf 101717107957927) (lf 8412724223781565628506) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1130514570298343492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 81370840432660) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1008900881645305900) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 1130496974353940492) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 720650712538939400) (lf 15504007363) (lf 15504007363)) (node (lf 819749693805658123) (lf 891797393983979546) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 101165808025632) (lf 1335429)) (node (lf 123705863954589) (lf 8043645207327418089526) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 1130488178797658132) (lf 106115557171377) (lf 106115557171377)) (node (lf 4353927054535982596166) (lf 6494019600652427411464) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 80999653353768227677749252) (lf 1035937874518523976) (lf 891803992664358950) (lf 80999653353768227677749252)) (node (lf 3288653833) (lf 1116994970223034426) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852103) (lf 1103500666297057306) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056419) (lf 6125012663782550487052) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 136348770959466) (lf 104460584615998) (lf 1220629)) (node (lf 11879702695) (lf 9150566955237920948296) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 138001058709546) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 819749695953223724) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1130480481410842632) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 138003205521488) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244369) (lf 792716003158392854) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 1116992772475125814) (lf 747687703466000420) (lf 2483101701)) (node (lf 2886000675) (lf 8412670160794827784246) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1103492969312894996) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187975) (lf 1117009265149542484) (lf 93465468338218) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8412616123096857378880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 1130512368859136032) (lf 119310502125765) (lf 119310502125765)) (node (lf 974935) (lf 7010483400919983849484) (lf 974935) (lf 974935))) (node (node (lf 10256632915856606773254) (lf 819740901202378780) (lf 108858631127110) (lf 10256632915856606773254)) (node (lf 12953460911) (lf 8265123246295321624660) (lf 12953460911) (lf 12953460911)) (node (lf 396363501956268052) (lf 134701986414640) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455))) (node (node (lf 17594132414484) (lf 8412580083304722071596) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816351084699) (lf 134702523547656) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 5682263782215928414216) (lf 794715) (lf 794715)) (node (lf 3342703) (lf 1071939182069088278) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 1035930175722176523) (lf 891813892295540772) (lf 13221798021)) (node (lf 3020202019) (lf 8486511180285328752694) (lf 3020202019) (lf 3020202019)) (node (lf 125908377215173) (lf 1130496975025029142) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 909801896888844296) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 1071953475720052784) (lf 2214731789)) (node (lf 26391299309580) (lf 1116998268757917760) (lf 26391299309580) (lf 26391299309580)) (node (lf 120410416439491) (lf 138001058660388) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905708437720) (lf 747674510937079820) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12416376969) (lf 8265042150715703230492) (lf 12416376969) (lf 12416376969)) (node (lf 409636) (lf 119853881704534) (lf 409636) (lf 409636)) (node (lf 48934106488855) (lf 1130511271360757822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326235) (lf 855765298430066708) (lf 3326235) (lf 3326235))) (node (node (lf 6936696433977169445004) (lf 9150539918246993887276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356211759) (lf 1103463281961631756) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101296800) (lf 5903651732698609958920) (lf 15101296800) (lf 15101296800)) (node (lf 85767678558219) (lf 7453232287984164061210) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 13490069641) (lf 1008911878707740736) (lf 828759099599880230) (lf 13490069641)) (node (lf 3691307043) (lf 9150449853951027707962) (lf 3691307043) (lf 3691307043)) (node (lf 98531217785703672605851654) (lf 1103469879971020826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 123154631311456) (lf 108864000032838) (lf 1204243)) (node (lf 8707655931444491223180) (lf 8043735289215570313288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 663631) (lf 1130496976098770982) (lf 663631) (lf 663631)) (node (lf 1126034063100707004) (lf 7453376395475658784780) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 101717107859607) (lf 8486529214475047567450) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 1130514570432561222) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 6125012669280108625942) (lf 3178801) (lf 3178801))) (node (node (lf 516127) (lf 9150611975841031946284) (lf 516127) (lf 516127)) (node (lf 864796144299327662) (lf 1130507969470382092) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57181383442500) (lf 6493992579054663139336) (lf 57181383442500) (lf 57181383442500)) (node (lf 864785695783780396) (lf 972862188887408666) (lf 864785695783780396) (lf 864785695783780396)))))))
set_option maxRecDepth 524288 in
private def p41528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324c35186970dd631441cc836b142a289e1f383dd144d4a5e1f08a14a527023c3759292a52b08242035293859a0b2c01880d3237d4a4693a8c50a51f080490751df840e477a944c08f0dd21bac944528d811e1ba4375803b007a2ffc61b9289821a07340d751d986a20f9c1d749b99916193c64c4805a392476419886f10d461a5c375832f1372101c201842d100a0e54682829f02b22f0291cd15f17552016375832f1372100c20391d923aa479c1c488050ce20a4427c803123da489c91486eb080e0e24201840918ca019c68f8d55061203bc38e48058de20cc421687830cda03dc37480d9100e171c40249b9865e47648f383310de21bac06a81eb0412082c1028671244e10b491c862b07fe0d9c4dc8d4d0a120ccc19b8c6519221584082926293731ba44dd85c713714996284850524c94a0e375820b06f6101a924c0f124914a0608691eca3b34a0c8e4832f0e220f6437886ef250249fc10491d903c604cc0b591c925124a341528bdaa51b3454197927f019a0de4147824919f54a2615382ab176e2ecc943c24904e1476633091d912561ad438451d98182031c943816b23b24a2494681b7175e0aac667528d97564a2e1558ca4a5132e7c1558c14a3b3030406391d8a50f02ac942d285250e2f840da8be8a50f06ec0db8c1ea50b308c64081b917d94a0e9409282a4ff1bac93f52838dd60a64941927b13694a0e1508400a5031bac1d0839f07fd49fe203839b080549f666181ef18dd49ee1a7835ea4f3495c62881ed18a949de0f58cb103da07bc64591df18bd49d609f81050202307a935c0690e7a1dbc05d866905112fc69358bf117ed49ce3748d252306348a938c7c10ed949be07380e1173d49b614c829f176549ae16c82d519b149a63b287258f821c92933c6e9179e460c5e652659a1a460c685526380ce02ec9158146a4c30354203525f8dd2497604984e2a4b703ac0738baea4b30234054525783de07d46404bf185a62fc292ac6eb0d461a5c1028711072a101a929cd0d0c3a35fa928c7c50e59493e3748c89193218748c18c96a49b015c052524b8f8a1dd2924c08d009a0292923c15303c5491637886ef009a013c0f3471f8f2e02ec38f8740a4871cec05d5241817611fc39d923f8f821e4291ec06900d6342a91dc6e909c548e637886eb0d461a5c1ca842d07fd48de21a8561090548d601882cea4671ba4283850b1a72460c69b51df811e477a918c74d027d48be91580ba8e331c6405d522d8f821d32915c74d0f821cea38cc7190e791e0e5e082ab1ab51c7605d873f06721c743c1522983f207f46285227810e0224645522580ae09c2911c7c30e91477605d91dd0e414886195807106f20a3a3adc7bb0eb534ce69982a51781487e376867899cf339c5d9849d19d548763758251059d486e2048212a433099c5b152178dd610641bc83fea42b1dbc38cc7190e9e04fa909c08d014d48460fa813ea41f07248f8476b8f861daa906c7c50ead482e2cc818ea4131bc437686eb06020c140488327240f092c16752058f861e32901c75724031f1439c51ff840a1bac19091fd883a100a8fdc76104291c3608280670e1947e6375840301b2102427c91f7842647d605d91f3a3ba1d828f8c6eb0dd2476e04781ac9833476c0db808d183147be203832108594756351869700de01c41ca91d48e2b03041a447118dd6081420d84028e1b1cdc39c873b0e1a1c4438a87610eae1d3410a818f0b7a05028f6c209237d47ae3a787bb0edd47a63a487c30e411d163e28744a3cf1bac13dc09104f51dc638e8770a3cb16642718d9aa3c71dc405d871d0e7d477e37586e923bd09ee19382ca84e709cc00f827aa3c3023c8efc113036147763e18736a3b706cc0da81b7189a30648ecc0550149475e37485090a0a36366c691831b35475637580cd019e101a8e9c6eb23a303040618406a39f01c419591cd84920a3a8e5c053010147263768674a38f01cc21d848ea38b00848e1c03504e1470635e8708a37f1bac37491bd811e06c2200c6b50dad0ffe20080d307fd46ee06a840284ab094c12a86aaa3731ab41d086e0a36f1ab42c286dea36b0cc420651b38d9646c6356839f0dc146be356839f0dc546b636586ad073a1b8a8d5d171006d46a62c8919ca34f1be433a51a5844a04d40f151a38ade27928d0c34d050a0dba8cfc0fb0691467635686dea3371bac1e183c506b20b228ccc347067e03628cbc25906520b228cac3d30dfd464e19282c8a3231abc30586f90a9d463e36083e106dd46362b4918b8a4214ea8c4c01d006611a28c3c24d049645fa8c2c3c322fe024412583270591460e049850f0886139a8c0d1811cca128472c5181a2f6399c2528e56878f1bac1e683c6a2ff1bac1e3517d87a21bfa8bdc4b7093e396a8bcc073091500060048005000213f424f855f08fa05048bbc79322eb1eec3a751738196034401b5171849a093c355516f80e6143c24546e58d921b928b6c03302751eb63e187aca2d702fc06682368dcf162c37351698d5a1b9a8b3c0d3046d459603680f90101458e3c691618f861e6a8afc599179d45761ea86fea2b70944163515989ae16728abc11b03554556352869b0c6618b4196828ea2a71aec36c452d8a5a14bc01b5151a2a215bc2b88abca2a32ae42bc8ad6a29f453c51685791491453e2b785711461) (q (ReplayFast.packedGroup 6 0x21462f930317c94c5e37485050a1231bc8c18c6ca62b06cc0d753138a0a02ea95bcd3506d6318290dc1b30402477c0f58c5918aa486c95b531183d6030406986f10dda0c0c655921b06914c3e188823f01121cf43b780bb05121854332867123ad4a563758321252929f69168758944f289c53e5201802e02ec900870ea40f1ed43bd4cdb8dd6336c68d8091240d4c361bd92c4a6170c8c3385309a612329a979c24b25e54c261d48d30a60f139c69c53058e8212043cbc78b0f2d4c0e04686eb05d20b2a980c24b04e14bfe39c80baa4070ea405d92030319458605d851d22c21cda97ec3230ce94bee07280dd195e4a3c5f952f98206040464491df18b949d637486eb24ea04fc04780ff035d4bde04892b8a5eb06cc0db92d717f54bce375809105ca0b32978c32d0ced488612492209863019406e92f0984f00ec01e8c2717c24b5c61852f1813e01e4392872ea5df041409f52eb87520af2561c0fb15854b6e37592daa5d301c496352db84124b4e1908402958708048df80250062477c04786a30d2e47fc9758398951b022415e49b38d461a5c52c877323be26cc96992e925e24b6c9778a8d0732082495d92f305463402546ca590ee626cc96992e925e24b6c03a929907364b9413b868f0dda1a7c30586b523be023c37580710802192c36c856502f6043401b845b151a4b6456152f393664b4c52c877325d24bc420092daa5e3477c04786f10d461a5c3768201237e483c01292a307324ae418080fb25d70c7c06c829125c319b48e452d393661dcc04792d3040246fc907803125c14b4e3b991df1366023c52c80750de21a8c34b86ed25b64a6435a92d307324ae4181928902f64b8e2b286d8a5a71bc4376820924fe0c9c19082fc936726cc3b98a5900ea4bac96992e325320e6c9788379041249fc66a8321053e336a978d1df0d461a5c1cc81ad19b64bbe1558400835b023c37886ef0dd21bac18f8349018203d40d692eda37e04340f452e38ee6477c4d992eb2526023c52c86e90d461a5c3758201035a483c66f8227044a4bb41cc8ce325362fc49718cdaa5db47fc1bc8cdb053e3352969d2eb1366337c3b992db011e1ba43758201035a29641cf822725a54bae3b98a5925ca09c4974d1df0d461a5c018824923da0e62973c33508254b9604786f10dde1ba4375801d00b6015c0d781b1040207a2971c31f069126ce4d982a9080134ce1ee840c936709743b991df011e296403a86eb25b608048df920f006234cc13192e11366281496c839d13814b8637886ed0dd60c1418192dd863a0b3a699c6a30d2e0e4c8ff8d32a5b729643b9807525320e7c1cd86eb25a72bec96c8ab4a5731bac9695299a3be1a8c34b817925020e4a945c06501ca07bc109813f183f48b43b2477f8aca17723b9c77f183e1dcc94c8baa8ee71dcc9458c8ca53305ac64847738efe307c3b9816d02ca054c6508c8118a2487637792b88ee72eac3b9877f183e05bc6484773994248743b9448b8876122a3b9c77319491cce3bd87b50e65495e642894981ea0bc41a4477380ca1dfc60f8a5906ce0aa41518c91190a322402d824906fe0de41388c511926059c16882f105ca495c6408be91916489c072803b062601e439087c30e921dcc09f8011057d1dfe52c8367023e32441cd877f02b605c40ba8c5117563284033803d1292324c94c81fb24ea1d243e187212516323407d831f0692487403c80dd17d20bc464282a91949487625e8ca492930de48ff92d08eff324452c8c810efe07c493c837b19251dfe3bf8c8d0de21bbc08f81e3192229641cd8949250a4b5c64280f5011a0d9c96e8c9325c20dfc18f8c51243a0d2403392751916489c168874f062608f43dd92daa5c32964648839b19124a6414d92df82be2eaa96ec77f191a1bc4377811f03c6324452c839b12924a1496b8c8501ea0d9c1bc837b06423224628834900d208ec93a82d105d21d3c64592270f760c4496dc779057d2526375895712924b661a783dd075d1dfe37886ef023e078c6408a5919220e6c375877f12ae2524205927b19260a641bc8c888eff320437886ef023e078c52c8c9107361a3c3509285011a1dfc2a892d90816324c1bd817b009a03c4053477f823e4a1464080eb14b232441b3816302ee314493c8bab00ce49d4152829f0e92321464487c300ae0de4124877f192609c4186840b05a20ce296cc12715a14b5e04680f505e2493296ac2350bc54b4e1288325059d4b46644829f19191c6e3bd80170f6a1c6a967c70718f94ace18f828e953b007402681e9035d29669598a9d07ce2962966c6f102ca05ac21352cb82a2109a964c6610c6d4b1e18f91cca5674acc54ec6e90dd62a7455252b78de21bbc06980c104024adc1a452c58dd610641ff4a9d8b8e2a72959d2b314b14b0e1a792ad84c60d7a52cc6e9255a2962960ca4f0b82298295fc25d06bd4af610291ff23da483c018801d241209c295dc08f0dd21bac0d881ad0de21bbc018801d021a4adc13852b98ba215742ee8b66a56f0bc40f452b58cc218ba959c351075d4ac61508d6ca55f1aec36b836f05421032956c5c7149d4aae19886610ced4aa61a783aea54f1cfc05d52a59926477c63352a3a3fe4822950cc65253f477c648529d869e0d8294bc4e71ac5289e20486eb144e4a5a94dc6eb13660f744e052999912) (ReplayFast.packedGroup 6 0x4c5498fccd50552345298ac3df1912021c20480e50182034c1998d0125ae0d245f982d125f300ec97c477987be1de497dc2a319491de60f5829f01ca019404392ef0e9e1eec39e876f0ef20a6c91847798ef24bea988c6150ce14bee14d82a3263d4be60db809ea5cb34c49798cfc8ef301940f592ef0e9e1eec3bc808701ca035406080d3047e0c441a482d1261e0afa918c1eb01aa034c66d823f062202ec14492330c2a482e3388d4289ab102410783df0de21bbc0f284d525ca021c37886ef041e0f7c0f2806503d64b94977874d0f821d6408281b3241648c2972c3df01a60a7c14d9256a463083c9185257a4ae3232918c6f10dde0f7c0f280d3053e0a6c9188cef129234e2918c0d5018e48ea26ac3df036607ac06a80c700ca1ba46448087020a4bbc3a687c10eb2063c2cc84e31a190f7e0f580d501a6031c37486a30d2e1bac8ef82090402135498a83df24620e6497d8d07195e4cd499b8cff25260b3c1688031006a06bc27381b31a1a022c972840b2646340499093030f762fcc398809ea5cb4cd497d821325161d9c97c87bb18561cc4944809f17e548c698a820101aa034c06386e925ee4adc9979230a56f1bbc044808b196249cc2b085df1a4e174c4645231a5ee0f7c98a8201041207ac03292e51a4232c4072931101761cec95b87c1000a48c2988d2f71962035406986ef0dd60c6c69886710c56177c6938d230ba615841f48a98a56f4c5410092f7196203941048d2107be07ac06080d3018e019437486eb0e6e1cec3e187c10e561d843a6813f256e03fc204840b035e346c0d9834926760b4404f52e5a6220f7c98a820903d601949728005251a04fc189922ea5cb4c441ef9315041207ac06a80d3019a031c03286e90dd64b940d78031006603fc273813f0e9e1eec39e879301760c4c18a82911ac635bc30a862b246e3582972c20100ea4b94994820925ca4d040d983df262a08040f5806501761cdc39d933b0f861f0499c87610e9a0b540a2933d19654d0618983091a694b960d99315030a26cc100820903d6035406980650dde1bac9729311267602ec1898315057632ec6b786710c56177c6b28d61267f174c2b08a98a6770f7c98a820103d6019439b873b0f861f043b0874d027e0514080933b267b170410a533b97da4a246115311840236b2972c1b325ee06144d9820103d6019404a80dd26720b4415a82d701761cdc3e18761262209249728270a67303741ef9315041207ac06a80cd00ca027c618872f0e5a12543e087c50e9a1ce40a280bb0ac20c4c18a8d611ade18ac2484ce78c5619c21efc4d5040208240f580d501a6031c03286e90dd6339c97d8d07195e499499a933719fe4a4c16782d1006200d412581af09ce33540d98d0d01160f7c3e2872d013e2fcc98182a51a010f7e39c876301760f7c109533789aa4cd493282091a0e4bec0f5806501120c4c05d87370f861c8468a80790976343a99ac03b007a2fcc9448c2aa667019402084b500f14996374926499cf035406980c70dd2339c997c5050a1a14248eb86710c5633ae2718d7e99cf08246758ce7055235b2673cceb25ee339c99751cd863634c2673cce70f221f0439d820103d601940448313017636b607280e9198d33ae67387910f821cec1b38201041207ac032932d266a338c65580890626039405d4ce786ce4c5406980cd1b5a4ccc8e680d5018e019403a86e919de460c2738ceb085e10f42b08ce708f94cd697b932d19b14cce6d6836701aa034c06680c70dd20a3c01a84e7055236626d6d2f706ce06144d98dad0c9e4cb4998ccd9265f0aa4697532d81a603348e64dad86ce4c5406980cd00ca0a3c14a82490c2a48dc9968cfd055236b2996c62b19d60aa46c4532b854a0aac67d5327893a11fa98bc61505214c568ef93170412319c26a8c5d25ee317c189820118aa03940f58065011202ec39b87c30f36034c066931518b20924148870718fa18ac63d8c6d18e612a498cc5d30a394c568ef82a918f51356100820923be07ac06a80d300ca135498a8c5518ce039418b9317264e4c6405d873b0f821db414d8c5925e6317c11f82890c2a19c49675327a3be4c5414f8c60a62b080403a9315264e4ca6072925b19654c9e98a84d523be0824351869704fa0e640c289b3040207ac06a80d300ca0a7c14d8d351966336c98787bb0e9e1d9c9909323256d4c9628691d6a62b08241518d6d262a034c100829b05464c6c26a91df04121a8c34b827d073206144d981eb01aa019498f930f0f764c8c1009321199d4c8e37486eb07ba2832990c7670e9e07ac06380650dd21bac09f814501fe16f40d781b304294c56100829b05464c6c98a931f99f64bcc697531d99624bcc655531b81ca333a98ac4d5030a26cc10081eb01aa034c032930f0f761d3c3b38ccf256f07ac06380650dd21bac09f821301fe4c5226ac20909aa0dac90dc2a31ad947ce05d91f30431135610491df09aa0a7c95b44d5a3be486c5f2803b262e082463383170402315407281eb00ca034c98c80bb0e721f1438787370f861d8439581851366030406386e90dd609fc26a81af0366084c04f840905a20d2226ad1df01aa031c374803301fe139c00b84d518dd486e8ef93170412319c18b820118aa03940f5806501a64c6405d87370f861d84944829b18b2486c96b53198112))) (q (ReplayFast.packedGroup 6 0x80c62f81050ac20fac0a34785841e019406380d503d6135497b83df244e034c3388615048e12a438183d9048a03341069319055233cc6aa837f258d1c0e374879f0f461f043c587910e8211fc05d842f086a0c4c2738d248b37489c6458c9d062614362e99160848f091426a83df048e324c90b8c90848f035406986710c2a07ac1238d6d1b46082c251850d18f5091e06a80d30ce218540f580650952166c3818cbb0406319c08282468e07091426a9217040a32da2cdc4a901aa034c338861503d60194381820b0b361436082850c8e07035406386e91aca174c28e879f0f821e4423f842f086a4a5a2cdc20f048a13541ef820d242e3192286c065048d091626a83df03d6035406980650a1a32341228d3504164724630867119ce041430a8d411a6e12a428482478ac205048bb8480848b135428680d501a6031c37482452466350c6738d370a06138c69c424589aa4bdc2868d1b06260f7c64683a9244e07ac06a80d300ca1ba437580bb0e721f143ba87851a6e460c69c8ce71a86193c55282c10e06166c12382450d15475e18983a9002600540c984db05811e161ef84d525ee489c2868d1b062607ac03280bb0e761f043c880d5018e1ba46a084a90f0a11fc2178435260d1e1606a80d30c2a185c905450d87be135497b922703d6035406980c700ca1ba48e486710c2a18ac3c2830d0a1a080c8eb80bb0e761f043c8924d055631ec91b85611b32120c21784e6a49b0f7c26a92f7244e0c340f5806501761ce43e2875701aa325c6918c6d075204140c9859923cb497c6bf51d781aa031c37485090a0a33aa3c2d1c909aa035406986710c5618543c283df25ee489c0f5806523ae32c465d8ccf197e0c2410584a90a12315405d85612609475e8e484d501aa034c338862b0c2a0f7c97b922703d60194101820518ce1e0c6b68d6109521584284871f090134062b0926299fb1cdc05d4785841e14323c1d341061a3482286c4d507be01d49958783265a0dfc1bc820c89ab1354101850d195e03941ef8c89010e1e140f5806524ca02ec39b87c30f3634546878cdb8ba612ec28e450d99b6143426a820307be0a7c14d82a3199e32946a080d501a619c437786e90d3e1a5c375863319f6177c6d1918325e6174c6cc8d2f0b32337e1d48aa099b71354105921a98331ba428285091ac6460c6b0478589aa082c3c2831724351e1626a820b1a0e0c4c1868cff1a024bcc98f450d89aa082c28687018e020c6418d8d068e03346418b8d6e8a1b1e1426a82030416034c06386eb0a1a34646688d6f0e0234c4167824b053633f2380c3df194e021c0f5806523ae02ec39c87c50eea1d5c06a80c1018e1ba41d4823f057a0b4460c91e50321143626a820b0a1a1c0466f80d3053e0a6c66d47018a1a0f7c38092d08a1b14343c283df03d6035406380650dd249344d98c8924aa489c64589b90176193c8c184e70e76493c64b842f087a1f0464a8791264d49561ef92f305363212926c4d504061c049268caf05364c72926c50d0f0a07ac032808701761c0439b87c30e5613541058707010e034c06386eb1a420b2c98182d125f22ffa66fc7071a0d1c06286878503d6019404380bb0e721f143cc84d50416035406386e909c6021c28686e90dd61c1c6b185990c9e2a9426e83ab086f1c0421b478589aa080c6d644d589aa1e1462e443981d231ca21bc43708721a2a3c2c2a318f51c3606980c70dd608e411f82cf18bd13563518697027a135438692f524aa0f641cc87848f0f1c1c698478587be0a8c65282a305360a7c1b5831703d603540698065010e337c659931b263a08fc1d483ef0f0a1e1c3e087bb0eda49ac144931119a1337e14d829f06d6034c92683a919b6337c2118cd5030e16fc497821f1441337e68f92f319bd493637486eb249a2832997c34323cd4bd697a92558e1a135409e80d3054635b492a8ccea64713ac6b152f58e1a04f4351869707b20e6497a5321847e0ea416882bca62b173428e52f586d64c8c1ee924d8dd6171c505470d89aa04f41ef80d501a6031c37486a30d2e1bac6448caf24aa0e64683870d24621664686918309ce342c01a8561059e33fc1d4923b87c2282a918c3e126451c3626a8caf24ca034c09e92551a0e1a8c34b839907be322404381eb01aa031c03286e90dd61c3467f82cf059600d416884e71a1a166466a83431a02039c186871c99ab1ba43758a1f07ce29d2386c4d5195e034c09e92551a0e0f7c64486e90dd60ea4386877994ea171c539470d81a604f426a8caf24aa341c1899265043a1c34680876f88463412386c3df1912021c0f580c1018e0194073871d05a20b541698bf3249a335226ac4d5262a1c343b7877906ce4b14682477989aa4c5438683df191203940f5806525de1d243e187610432174c687476fa62a135438693211a011c36386829f05463502386c76f06ce4b14386829b19bd1c361ef8c91010e03940f580d5018e019497992f51a3e1c3418880bb0a0a48ec6a8476f87be0a7c3b78c8d192210643bc476f83d60a7c0728065010e0414977928b0e9e06cc0db87bb0ef21cf43b7829b246210645fd92d719bd4ca61a18428a6430aac68a44d58dd6102426a836707fe4c56107813d07be083226ac40901ca0f7c0f5806509aa1de4644808725de1d243a787c30f761cac39e92650176) (q (ReplayFast.packedGroup 6 0x4d440a7839102aa01e40f1803f184d344e04381f700ca02ec39c87c50eae0eac0c2929725e6158462c829b18b92aee39d87c10f22032c25184fd00ca1ba4995443983ee13f40438065157610e49ac80bb062e15842ad8c5d02ba344a9acc439094613f439b87c326af1e6c2e0851c887314440fb84a309fa021c032843917e7019439c873b0f8a1f043ab8791269e11f255dc51103ee13f40438065157610e605d8313062e10e467f930309d62fca55dc51101a2128c27e84730756091403280750dd21a8c34b86eb0e721cec3e287c10eae1e449a7847d0e224d549a89353029e13341c8839b150a0f7455d5355a6aa186c2b08c5ca6ab158463d535381a21a8c34b9351029e058c1c8535183ee035c06580870dd600c407f810b059e064c0c783a924a94d3e0fb83ab010e004c21a8193075210e2915c0bb245605029a6c42f086a4d0c6c8534b865a458a9a4c1850dd607b493c8cbb268f0e24203534581ea4cf28b1c4fd0ce218548b153438dd2139e04984e6a2c712048b1851ca67b01c418f80d8a67730349818d2687d71a7c34b83ea99cf0cb46735335863e36b4673851d0976362297cc1f7010e4cd2972c2a31b454ae603292f887d70c8c1f54d319a62024495c8d1905364b9299bd3371afe4ce627d8d82a66f140c27e8d90a66b04141b59262a6070c74981532da42e3552941d28309cd4cae23e842f09c90eae1d591c8a62f056c6a853058a22497a1efc4fb00ca10d41ef471180ca0f7e251847e87570eac196832301ae03242cc86e909c634e414f8d0c87571ba41d5925d07561c441ef8599048a1bbc3758d631b22100c91991ff09aa177c66192cf8ba62162919c6ed0cf913568cc841923a90eae38883df075616640fc8087048a1bbc37584f90a2614446bf8d6324663644203931d01d20d9c08285610b7e498c54c83090bbe47fc69c43ab8b321ba41d5925d048a1bac6b18d250806024495c82cb1a1a0d0c14f8d3887571bac0658511075634921efc6e907be135418993170b3207e4388808700ca4c746c8810501d213fc05d87370e721cec3e187c50f821e6c3ab87750f221db40c692cf0ce218549938d7f19ce34341b5823f05114b3e6c884ff0196034406285131afe128c98292cf05794c5e38886e909aa0c4c1ef859903f2021c0328d9101d213fc05d87370e761f0c3e0879b0f224c5c3388615264e35fc6738d0d05463662993c4ff01d20194251851d0b7a120298bc0870b32364407481f900ca13fc05d873b0f821e4439c87c50eea1d5c39b87c30e4201bc06580c50a2635fc2519305057a4b3c0c69309800a01e2982c0650472005411f847f262e3432967c1b305a202ac04e8c0887574ae41d5528380520362388c6e907be1c428ebc2d310091c468eb85992506062c0c382450dd64c746b1832f080e100c1b384092516330c3888d50a50716648eb86e907be48ce6b1832f25063542912c6eb01220ca416780350dd2144427351d7875213562cc86e907be10e63758d2501224ae419483aa87d718cc33843df8126144427143ab859e3434125829b19dd09161ef824501d232748eb83eb01aa497c1d582050dd21bac9128aa508721c1c967443981a6035426a824501d210e46d68da4a44b0eac102824501d2475c1d48d64a3af034c06a84d5048a03a421c8dad0756081497b87869b5b339c6c14ceb9aca1e663838da489bb1c1c6cd44398756080c102824501d2135497b84391a4e0fac37486eb1aca0ea421bc561152d0fae12280d501d2031c374859907d50eae6d68244848f09241789224848b13541ef80d501a61ba41238245192e460c6739232848b091c1ef84d525ee489c0f580d501a601946758245040608146a0930901761ce43e287570eea1e6498f8ce70dd24c7c8c187871ade475c082819307520eac6b1843709b935be63e93051add4c7e6368d231ac24c1608283a9032506460c78191020a0ea463352f9801201e28ebcc6718de475c26e4245848a472266dd2f71a3d1e1e3c38d20848b1354123930907be4bdc91381eb01aa034c0328cdb048a1e8c105878b1a821d063a080ba99d7091c982820525ea33ac97c531d8b3231ba675c4d501a6035412380c70dd2339c2cc8ceaa63731f42838c6e9a83350418983151ac2339c6b74d41a5ee34846918ce71a814c1698291c9048b091426a83df041a485c12380d501a6339c6a6530589aa091c98492f726094c2606a80d3264a4c1e67384ff1b054c16968820b25ea0c4c1ef922703d6019405d87370f861e6c66d92f525f316643838d8d8dd2363266dc24709aa03540698ce7197e362466d8d82a5eb1ba46b091830b32358a968c59924e54b3e3278d62848f091c8e45297a44e4a5c0c98105259d4a5e3839308a4d7030406380aaa4ab32c40da8c2ea49f01940a0524d803e0a42919c4d525ee0f7c905c9b3137326e465344dd8c9e13728e6c0c1018e029a8b0c3db0425350618991cc8f0b0d9c147424781aa031c37482470a0613f41f5c4e31b21091e06a80d30ce2185426a83df25ee489c0f580c700ca1ba412383eb1a5e368c18984a301761cec3e0879109c611fc21a8d9887d7091c06a80d30ce218541ef84d525ee031c03286e909521e141f5848108fe1584217843509ce31bc1018cc287d7489c0f587910f261f043dd873b0e9e02ec1898cb11916) (ReplayFast.packedGroup 6 0x34bc04584fb062e12ec0ff8cfaa4630c8c06585111a26363290bc0dd01d24cea8f2c015048a1ba43758c971a82348a6c6c015048a1ba43758c991a4a350691a81b09a27005426b89b297f734949798cee87570194045871f07bd005600a80e701d234ec1d5801501ca2fea687c15b073133ae906878e8757005407480dd01ce34ec6b2933b075200541d586ef0dd21bac03b8a851ade336e2c685da99ab102c53a4bffa46233523ccc3a906d62832083c56118c100569198015063e041c27c81910f3236b49924799832213e4281925f1b21064627c84fd0a0213ec6c68ce723c9041e0fc8191002a0c7c97b82450dd6041c5ff840706ce0e243cc8dad23911e6604380651a4e1e6418a80bb0e761f043a6806525de31ca5ffc1070322005418f8bff1b5a33aa5ffc7990e0e35923cccda50a26360a083c191002a4cb40c88d65010e005497b831f0322041c3cc80650ce2349c30a8d65269a368c18984a92481041e0c8801525ee0eac03281071aca06443cc4107810e1ba437585111b2235940838d26832307e40c844398ba6237a0c8c43919b60054122831f0dd6100c8ff819107561bbc37485df1ade13541a188eb0572201a21cc08700ca064400a831f0872350405d87370f861e6c8e48191002a0c7c97b80710756091437486eb19ce4cd46b08d230ba60ea465f88531a2510e68e484a30322005418f92f700e20eac043824500ca10e42718cbb01f60364046809326462ffa271cce30a1910e600a831f032219c430a92f700e20eac043824500ca1ba437584e301f60364049885308720fa405d44e389460eac04380650dde1ba437585df1a1e333c65880bb075210e442984e29a1f1ba42e9931911be1c0a0c8c0150322485c68791c90a26353290dcc1f0431343e68791c899b7005490b8cda9a1f064400a8245063e1bac203838923fe1bbc2ef83d926924bdc1d5808700ca1ba45528d0f017635bc15d8dab96f635ce2e08b5e9adf1ba43758aa10b822a5a687c51103220054122831f0dd6101c1c483d923fe4d24032873b0f821d346878c6f020a34c62b081409a1f1cec3e087910946064400a8245063e1bac203838908060314065807100ca10d41ef847d0c2a1584275924d17ca2fce1a180a8954b1bbc2ef86e91962317c2e9856116b106468e4801525ee0eac04380650dd21bac288851303f206446b08d231afe041e1d48313154a02ec32887050e721f143ab810703250646043806517e602ec0c88d0f0626351a687c01525ee064468f4ce38dde083c2e985df1a1d2fce0c884a30e6e1f0c3cd851d0a22128c6a385c117e5064628880c5002a0c7c97b8071010e01940c880bb0cda0a441249331062635b41548ce2999f32ec1898cb08323333c00a84a3063e4bdc03883ab010e091403287370e721cec21c87c30f8a1f0430a879b0eae1d3414a836706fe14742e68d31084608dc0d992ef0322317a698ccbb18aa15845f94ccf802a4bdc1d5808700ca1bbc10785df199e02ec2e98d0f8dd21bac5508b7b05760fa46904ccf89461cdc3e1879b263110e639d87c10f221ce43e2875707be1c449a78d62802b005427f8d0e802b10e400a86eb0642091420184191aa932be1f591c8802b005437584390642091420191ff07561bbc37485df199e32bc2e988df09a9333e3758321048a100c20c83ab0d1e1ba434b84d50dc223c4151840097f7091419086eb080610648ff8cb6802b4724122843906421bac20184191aaa10e40fc85130dd60c8412284030832353421c86eb0642091420184191a0a10e428886eb064209142018419010e00541888d510dd60c841228403083213ac68f930317f50056251824506421bac203836700ca02ec39b873b0f861f043cd87910eda333c38880150511333e8ff861b2632333a687d32509f21ba41f591830a0a364221cc43925ca343a084c1930ca21c14083c109020e1a2a68ac79b0a39309e048831d01b130561d48852887313fc21c921b1a0d10e621c8c150e02309a689c0fb01b1309e04381f700ca02ec68a84b91a261c1c0fb808707561ce43e28757184e35bc0ae8daa9a2b1ce43e287570e6e1f0c39081f70756021c0328d1307524c240c94d138e0e34c260ac1f70756021c12280650dd21bac1f5832300e6460c66f8c151a2a33fc25d8313075202ec39b87c326ae2a5a60ac1f70756021c12286e90dd60c5c67d84bb1b3234bc27583a9182a214c07a80d899f7019405d87370f861e6c151829b1b32356c67d84eb2632305466784231291337e375809105962aee1a280d8887310e455d8d610a264722668c4eb17fd31366908c2b89d64c0c5ff4abb887201948e481f709f2021c28885131afe342c18b80bb0e721f143ba8317018a032c04384e909d635cc602930300b2348c99080a88873021c032847309fa128c21c83eb0e0207e405d87370e761f0c3e0879b0f2214742e08aba984f1bbc2ef83ab0dd21bac6688d310ba6337a55dc47308fa120421784352686494c6cd44398872341c0fc91c909fa021c03285111ac62aec1ef861b1ad92aee3c887c10e7602ec275831117fe4c0c6904439894613f42398331010e01940fb84390e02145405d87370e721cec3e187c50f821c843ab87911576344c613815100f2002401e8711189a18746154c2781a20eac0c2824500ca1bc437786a30d2e)))) (q (q (ReplayFast.packedGroup 6 0x2f146b28cbb01f2174c46f80d8952f0ad412280a90f0e2a5c5f8cd9101da330a54bc3a90dde26ce2ef88058b3235ba28dc51b08f91e1e6b280ed1975135600a8baf01da2f4a15ac2b50f0d10e692380a6856b00545dd81591a4e0c8c00a8bbb01f2322c692806f048a1bbc3748cb101da02a406c85df0b3210e2122c24506260c446834245a5ca3482054c513247a13e491380bb0152091426a8367056a1dcc6498c990f0b135c5ff459b8b32354215ac4f90a2648f405d87390f8a1dd43ab87370f861e6c062832306920b4415a83a91aca32ec6b08d6d09b7128498c44d589f2144c91e80bb0e761f043b684d51912325c11f8c2f0511135627c8513247a02ec39d87c10eda1ce43e287750eae144c91e80c506460d2416882b50752341c6b08d6d047e186c14442b5857a004411f81930b323432122c6ef0bbe0054378842725be005412280150752057c91c8d6e848b057c5e240a98e7a1eec3d987390f8a1d5c27c8d211a4a322c6918d27196216642e985cb0ab64d4c6954015815231f412286eb0656101c1bc840325ee1bc468982b5085a483c9048015100a4af45f8401598fa02a415a824506561bac2038389002a07f463042b59a2602a48ff91df002a07f40f98c54802b005498291c8802b48c40548c7d048a1bac195840707120de420192f70de2136c00a91f1056a089c21642b58dd6005412280a9080e01d48ff9298802b1bac0548245080600544d9859b19160c2415d82b5191a47fc3c284d506861fea3c2cc9d1902314437786eb0a26177c99f8c9689b702a463e82450dd60cac2038379080601c403286f10dd2344c04791f1036203fc26d842d0456036427c8785017602240458d8c8f0b02a412286eb0656101c1b380650e761f043a6813f01520914375832b080e0de400a92a089b71ba4375808f048a06c407f803123e206cc054832b080e0e241b3840308124bdc038806523fe2a5c26d80c509f202248fc80bb0f0a3152689c0a918fa0914375832b080e0de400a8c909a174b6c94a8419072931f691980a9002a091435186970dd60c84201840708324a7c1ca478580ca1cec3e0874d0f0a04fa1d5c3ab18f9325669c8d1b0c9e350a2cbc5970d1502a605492328f074d043c18d1a952f1bc437786e90dd6344a2cdc0152415136e62f928b19610fa62758be8815302a48e443ab8c9e317a054c015048a1bc437786e90dd60c8c91880a91926359404791f1036200940868cfb002a4a94649928d00ca13e428885131ac6358421a924c81530c8c00a82450de21bbc37486eb0152497c054801507be0eac1f48015048a01c4673933d2332325c07d834503590fa605484db002a0914351869707d601cc8cc8bff0732477c97d8c88875711cc27e84a307560faa1efc08f011a024c5f484eb19310eae00a81ff25ee01c4918824500ca4cf48cc80fb068a06b42cd8c808153136c9188015048a1ba437580cb09f214440ff83df015232746c891df0362022c63980ff0ac22a5c1f483aa87bf00540ff851309f2034406592310646091403286e90dd6479464b80890626477c0d880bb18da03fc39d87c10e9a04fc939836b1a1502a600a81ff0a2213e406584db24620c8c12286e90dd602a46c68c9901120c4c8ef81b118de03fc2b08a9707570f9c93140a9a42e4bdc0ff84f901a2032c9188323048a019437486eb0152477c0d8803101fe0a4430a83df07561e4c18987bb18be1d3c69840a9802a03140658323066213a42758c9517d201640548343194a0aa492b5217802a07fc28884f9019648c419182450dd21bac9298d0d1b1a326418b8089242d494e0ff84f901960c8c12286e90dd6494c8ef81b100620b3c94b831325cb0c5c67f5297886a022c251923100ca0eac05d873b0f821e449aa847ca4a700540ff84f92462322418b83ab185f186c65244dba4620c8c00a82450de21bbc37486eb09b6324c6b2808f23e206c4012810d19f600549528c93251a26cc03284f90a22144c6b192531ac1136e9188323002a091437886ef0dd21bac26d8c2f24bf3274689c08f23e206c4012810d19f7497c06c4c2fa462136c00a82450de21bbc37486eb252e30bc6738c97011e47c40d8933d021a497a617c6e92462136c1f59183064630bc189808903fe13fc6898d0d1b3212ec67d5297864648c426d86710c2a30bc189808900ca13f40ff80bb0e6e1cec3e187c10f361e449935231802a091407280dd01d2331c606920f1939136e0ff85130a2213e406880cb185e0c4c044806501761cec3e0874d09b648c4939c015048a019437486eb192e477c0d88c6d006203fc09f8367256548c600a824500ca1ba43758d131932477c0d88c6f01fe34c226dcc2f01120c4c0ff84f900ca02ec39c87c50e1e144c28880cb2462022400a89b3048a019437486eb192e342c6bf81b1047e136c07f810d002e00f461e5231802a07fc28884f90196091437486eb1a2632646869217a3be06c463780ff1a030dac6804c2f8646005412286f10dde1ba4375921724624bdc6938c8b0322023c8f881b1021a30bc99e925f81ea03ec0f44c2f802a322c8ef8c5f0dd21bac047824503620434617803d1366019428885131b1a4794929c4db249b128c2b0807908fa48d690287209a83023c6a05231a42e0c8c12286e924620fac03984732306337c9398d2719fe) (q (ReplayFast.packedGroup 6 0x1ce43e287750eae1cdc3e1879b0b3230bc6588d2309b634ba402c31f01f20d2416892f7182a215437785df03f2201405d87390f8a1d5c3ba8aa51a4e1664617c3a925d600440c94aa583f24bdc2cc8bff06fe4c7c6b783a915490af697b8c1517f6289c42a8805057930561898ccf1a4e16646714bfb863e13e42819306900b1bbc2ef92f717f620146934bfba5ee03b44028cb090ab1bbc2ef86eb00d6348c6c18cbf0752174c42a4a278a26339a15ec6f1084e289c0fc92f7244e1a3c374869f0dda1bac05d87390f8a1dd43068bfb1a4e33cc2cc82bc97f71a7c34786ed0c1a02ec39c87c50eea1cdc3e1879b0dde177c97b8bfb0dd21bac2cc8c15057b0ea411e82bd04ca2a8a60ac6e9196234bc2e993190c922dda5fdc6e90dd6336465583a90b3230ba513c07107364b1a245c01509162eea160cc91002a05c45d540a981520b046448c8d054232923bcc01502e22f12160c2c101521de46834a0b865219c2496c06d00a202023bcd2b11a691c1637583a90e090b063bc82c1002a282a160c2c10ef202a435186970b3224b46878bfe858302a4378842505821de40b885968ef30b0426e80a905821bc42148c150b2d0b0600a87790582282e5138bce858302a4160877918fa282c375832901220b3c1258c4c8ef30b04375832901220b3c12580a90ef2343469c829919dd1de605482c101220ca437582cf04961bc4214877917f6313600a926d176d1de637786e90dd632cc2cc85df1a76174c57083dd15410b06054801505822f3c3bc8a2782e235423bccd25075234e437884291986102c37486eb0ef10b060548a27189a282c1604caf8de205c421242c181520054160923902b624b263ec01514162ef2626c599125a00540b88bba98571cf405d4a278de202a42148c15144d2fee2cc86f108521a8c34b8bfa982b1a8c34b859917f724b45ff8be982be0e62513c0150dd21bac5dd8bbd175e48e41d48cd4941716640b8892d8de21a8c34b8391084a2ffa271c4fb017603bc0768cb289170ea462640a98152122c6498c9909c6042498183e889c7322465284e325e60a7464244e39932327427d80d301aa19c430a808b191200545d581eb09c6038c0768be914163202271cc8b047e0c5c0348015175602ec39d8c910f821db40af828906d63142245c48b09c602a4496820c9417086c4a1c04d239924b600a8799978a05c46a344e38916358c6b284fb015235b45058473010e080c65d878725ea30ac6838069002a2f140f580c1019a138c24a84ad2396357a382c64f144d122e8e48a0b010e02a40f580d501a619c430a87051a1a36640348317091631bc082836b0f3208fc90a82888f330a745fd448b9b2207ac06a80cd0406330c5f884ff01761cdc3e1879b26321254256848b1aed1c1605480d3018e1a8c34b86eb182a0e6449687048edf16342f147058d461a5c60a8399015208343828943043a0d0c93547058f322a5c1d4876f0b320dac3824c158152034c06386a30d2e1bac60a930305960d0c28d815f0722250a60ac0a90dde080c2ef8a0b08e6305440286ef0bbe1ba43758d2719624b442e98a5307ce2a82626c6ef0bbe005437486eb24722f4c5d78c2f8ba62a823b7c6e90dd61dba60ac14d015120161d48804952f349c2758bf69417282c0544a1582d6078a505c0d5195d250e2cc8bfe8edf285426b8a0c8e0b1dbc5ff40a9815247222cbc01507bf1c1c5ee40a981524c0c1ef8c9907d30fa464e43df8152165c28982b307be358c6268d648b2f1bac048831d059e009c66f43df810e0f7c0548091063a1bac1679303266e1c142cb89431a1a31bc6bf8d9118120c5c1b5810513731584071926292871a5c35183990dd6024418e892d859616641a18bfe8f3331cc2758be48e0b005428d8bce8b2f00c401386a30d2e057c1c8814e8a3700545e984eb173d02a605483df83f207fc64940a98152472215ac92d07c2250a054c6a30d2e02a41cc801506460ad46498c991756322c64e806d01f2146c28983de8a373224628836b0ee6194437486eb192e15845058a47074f1c141d38596856b02a415a851b00e6144c19186a30d2e0e6416080f901b202343cc8d6319a235923ccc6e90dd60ea440f885310ca4c7426b836b1a19146e35186970732091491386e907d6146c6b18d071ac2319c2b08599148e0a143368b5c8a370fac37583a90a361e6498e85991a1a35fc1b5856114151e665ff82351add146e27c86ef0bbe35bc98e8599020a34346bf8bf11a010b0635186970732005437486eb176e2e9c5e292390f310ad619186a30d2e0e6400a86e9177634846928cff18be01b407c836b056a144c06c883b09ae20b215acc5f0dd2348c2b08599148d04264dc87728153472415a806f002a0c8c05480fb021203640ac8bab002a1ba43759239182a2f12084c0a9002a04240ac8baa821302a498b8513247a13e405482b5048a489c08487c50e721e3c05d81590b32144c91e84f9002a1bbc37486eb178a2f4c5e683a9086a0b04550815d0bb50b062e0851a821305643ba87570b3200545db8bc5047e0ea408482c081530c8c0378245002a2a5c5d58c9d190203e407680a907bf0f7c06c4a97856a2a5c1f586ef0bbe11cc191806f002a1bac617923925ea166407c83a91b22330c96780d8985f1bbc2ef832300de00543748d6f0752) (ReplayFast.packedGroup 6 0x19c3c8874d08fe04fc0808c3c86db31cc62a80ed06d9136e04786e90dd606c421bc03308dd0f7e8ef86f10dde07a43d991f101aa0db4033922f24e90db66398c5518ee31b42e8806b0ab6458a1b4c245015200545e783df04b700545d781f101160c7c97b8071011e1ba43758a2709b61854338829101aa00c40d842458152023c37486eb04b608040d88031048a0af637592dc848b02a412d91df0d461a5c1cc8015048a1e6437486eb011e08040d880ff23e203ec907818514b2477c15e822706d20db426a87851a4a366c6378d91181202240fd813f0a02038c917436d8dd21bac04781b101fe00940c28a5923be0c8c06c84f90a2607fc3c28d2518de36446048d7f011226e21b4c6df18c90b0600a8bc0857b108c0b88bff002a135c5e7425b8152096c6b18015178a023c37886ef0dd21bac15e9303063a0b3c01881af03d205ac6a342bd811632ec0c292a503de341c8ef84d50d461a5c1cc8a59048a34843288d650f0e13ec05d873b0f821d346a381ef002a2f140b58177186e35a4080813f02820da41b685590d15096e05491df0d461a5c1cc82bd030a296404786f10dde1ba4375825b26060c74160425b8152477c35186970732096c38086f1086e109c26e444d809e113226ec1850b2e2962226c08f0de21bbc37486eb153910de15e817702d61a5c21b851b01f201340478bf2886f1bc437781e923e207ac0c28a5923be023c37886ef0dd21bac3d981e9035e03fc26e84d501160eac28380bb0e761f043a6813f06d633fc3278d1887d71cfc3a880bb027e040461180ed1889096e19180a923be1a8c34b8399057a061452c808f0de21bbc37486eb04b64c0c160c2cf006206bc0f492cd02d6165a12dc3230152477c351869707320af407c806d09aa061452c86f10d3e1bb435082450582022421b825b0b36109c1a48bff06064a24026817d01021314261844d03fe0fac8b984f901fe1c1436f813f0e9e1eec39e80bb09ae2fc236fc36b1a09166e15e868f0d2e05dc2cd86df0745166e15e817702d6477c26a84090b36343493e8cc317e231bc6c88c411b2a0dac08085d5243604fa2cdc2bd01f2023c2cd804d17e51c1662e8c59053a31ea2cdc6ef057a05dc2f183230582061452c86f10dda0c0c2cd82b909ae35ba2cdc6e90dd6135c4d783e7134110de05491df0d461a5c1cc818514b21bc421b84270b2f1e146a84437857a1a5c0bb84370a3746741d144d580ce01a462e443780a24594347869f0dda4aec06a83eb09820d0c30582728583477c6928cff196249dc62f8d27011601a41b584fb01da02ec39d87c10e9a1db409f806901fe00448df828901aa4c4215ed1df011e00545db8bcf175e2e9c18b81f106d60f7c084c08b00d20054375832317a6135427d80bb0e761f043b68109051208e411f82cf1775042619180150c2a19c42898bdb0c362f32054c0a925ee0af464c8109144e325c2818435086e0b0497b9227192632040f88a27192e01ac6458313191a03ac05d873b0f821d343c887370f861d84205832d002a2eac03886a30d2e165c124851b051e0a441c986150432058423f84830ada32822cbcc8d190a0a9c652451b944e325c035832d002a2eac0388249051e05ac0af8367252110de15e8c9901524bdc0848a27192e140c6498c8b062600545d59227193a3294250843717f6320221bc06b03e203b428642bd886e351c21b8779057910de15e84370a3605c40ac86a30d2e0e4c2cd8bfe8a370af421b851b195d10de55283a90a3602a497b80150de21ba437686eb177a165c3828aa314ea0cd44d78bc105fa092421b4aa3802a457a382c0a90de2109497b8015177a1bc437486ed0dd610dc1248bb305fa0b4c91c89ae886f00545138bcd065a01c437486eb051e0dfc5d39239086d146e15e86a30d2e146c552859702b205c41c98d5d15461c146a84aa381520af428d92f70b2e1bc455186ed182a0c0c02680fb011a089c0534c1581f60c7c60a8348954705c45514c15884603ec18f80710d461a5c0ac839304424acc14a802d25c24cf228dc2bd0152005428d8bfb179d146e05482bd154a146c5fdc17101f60c7c03886a30d2e2fec00f801b25660a441c992e1181b080c06c4bfb8d3e1a3c3768aa30c1a289c07d80710dde1a8c34b86a102b202041c9817302ca4acc2a884c7006a11ba551c0710d461a5c96381590725146e5138775002a2f3428d8435144e00545e68bd317b6128403583a9062603ec18f92f7244e1a3c374869f0dda1bac5fd834912920b445d9860d047a4bac3bb87c10f2211fc91c863d15452fee00a842317812a9605482bd002a4bdc5dd81711a3d2a86124827690ab052c08e450789f6141c6d242bd857a48ca402c64716e51ece3c68cc701c62fb23c6c0ed01be30323bac50326711d5e51392f71962349c99b8d2f1a4603b4250806b086a11fc3c687c30f3614742ea81771a55136e00a8bbb09aa2f4c5e68bdb062613ec03584350917128492042bd81524bdc91381f9057a358c2cc91c90a0a00545e28cbb25ee289c6b287871ac2338c2e9806b01761cf43dd87b30b9615842ad8c6702c235a215ec0a925ee0af469283a919861bbc37486eb0bbe36442e98aa10b8e2a6215ed1c903f202a418f92f7244e122c07c8a2710aa2fec60a82bd06920b444028d5509b603b465b44db8176))) (q (ReplayFast.packedGroup 6 0x54c05d42458d2e1a8c1ca80a901f2023402691ff0de21bbc21c41b187d21bc437780a923fe07940c886970d46029c1ca86e9036216643f28153250906c605491ff048a07e42cc80a90d2e1a8c053839504160c848ea819101f2036437886ef23fe079404586e90dd6347c8e485130f6648f40a99285128a0aec8fc4191814e0b0205dd2850b32260a053c36701761bac05483210832100c06080c723fe1bc43778191036201340b581e3014d06c6054841923fe0cc41ec86f10dde07940b59285081a255a0c8c367017602a4190841923fe00545db9239020e00544a48bb3053a2f6a083c015175e1dcc37886ef0dd207945cf81b7130502ee08380a923fe4c3493c84d501161bc437780bb25e64c0c8f381e505a206440b59275250a1d343e0875907d2022c08284d7031d064600a8bab175e48e45d98b9f020a01140db80df013e063c39581098f861d5205dc0a90dd60c8420c8403018e47fc98692790dde042405d819106220aec4d98c88832306c454b40bb8dd602a41908419080647fc9869279018e0424083808b032206c405d8245998e13ac5f641b18dd602a41908419080647fc37886ef142a250a05dc0d524f2135437886ef03ca1e340b592750e9e1eec39e930f24ca02ea0c8c6f10dde1ba46458cb10b3205dc0b585dd1a56078c92a85d112fd042600a8bb717760c44327810917b9041e05486eb0642106420180d523fe4c3493c84d506620f643748c5d18a23154386931d0a0a0644083840d15cd0646054930d0832314498e91ff18aa0cc41ec86f10dde1ba498181e517ca06dc206894e820f022c62f83ab062219c4639861501da478c14440a9820e35440548191020e0614351869723be0e4c52c86f1084a1e146a34107832202a400a810702e22f3c5e2808b040247c40e381b3241e477c00a8bbd174e49bc5cf8ba3061a019c0fd80430362027c39687c50e724c4a0d8c01505a20b549498bba820f06440548185002a0da497b8783020e4a945e28d63197634d403381ef02d6022c0758c37020205dc6b4850506d9041e3788191085202a48ef80150dde041c5e78d39198631bc20581771b2a17742ae85d115ad041e0c8836925ee1e0c378842901520e9c0b58177048a019c0fd810701a614140d88c23199604042ae84d883631bbc2ee81fb04b603ac20580670116023c37486eb036206bc0d991f684b71bac69e855d0ba22b5c1ee8a988363019c038803101fe0a3c1b3825b027d041e05481910de210a497b8783074e09140fd8067011e1bbc37486eb23e206c40f480ff01e20fac083844d09b3050412dc74f0f761cf412d444d8aba332a1f5c07109f203641968506820f02a48f881b303224bdc3c1824503f6019c045810701d6102c8fb410781521ba4375808f036203fc018808b03224bdc3c191df1a7a041c64a921c820f01c41968a27051e34dc1b381071a7603b493142458116064497b87830de210a405491df18aa318420583eb048a140c98d8a2718d90fae97b806b111231b451383aa874f022c8ef8015177a496c5d38baf00ce07ec20583a71746040428280bb0e6e1cec3e187c10ec21d3410c813f02820d9c2de8bfe874f00545dd8bbd0de21ba437686eb25122e7c18082d5253626ec4d58651074d0da60c880a923be061400a84d506d24a945e28d631a0e32ec69a81ef02d6022c075830b186e04040bb8d6918320db62ae922a86d302a48ef84d5032200541b48bcf1a1a34e493e8cc318de05ac1b580eb081631040d681770e9236543e18761043217546c84369815206448ef86a30d2e0e64378842917fe061426b8a5884b7022c27180bb1a7603ac6634245a3be315463081f101d6102c05d87370f861d8410c85d118ed06b6080813e8323091403880a9011e1ba43758191040206c40188ac32565064612280a90322358c6a38185254a00545e2844d00e203e40b58c37020205dc6b48081092a32ec0f780671aca1e1c27d85d5035a4acc01891c9237e289c06a8d610ac24d2a0d6c06706ce04fc3a487c31a290646122831f25ee01c405491df030a1bc435186970dda06442138393035a296496392b3052a0c0c12d801f0062185494480f5010246fc0be849501aa07ac2618d51030a29645ff808f011613641b48067196e35546a680ed0e064c621b4d1df011e31cc62a8c6d01da4c640358702832302a4122807103224acc01891bf030a296412d801f018205dc0b58035258e472437786a10d1e154403880810d3e1bb451384c70c1a11ba12dc24525ee02a400a8bcf1776096c3278bdc8323091497b80a923be0d9c1b4816b06da49f46928c6f18820c4c0338101027e1d3c3dd873d23be31bc03392f71a4a022493e8bf11b22064405d43df8bfa2d8a1b6c6ed0cea0da4054844d048a01c407c81770dde178c045831f073606b4168816b0d1e1a842a88081092a0d9c8ef869f0dda289c3ba84c703fe146c1ef84dd1292183426d80d50ce20db430a806707d61d5c3da877b057e08f4655921d19ed146e05491df06d209140bb839f25ee0c4c6678c5f1a5e34ac3ab85d10aba19045b444dd8dde477c3508a270eea022c18f868f0aa21a7c37683df1292183426d80d50ce218541b6806708de10bc26e87c10e761ec405d85591996331c2ae85cf0a351566513877501da36b46cf85610ba2146e26b85ca89bb) (q (ReplayFast.packedGroup 6 0x22da469c85f19421fb242fc85f11a5343e1ec84269a1b0c9c20249098a56153a42fc85f0b661ba4484485f810e02241e783b310bd242663e89190d5a242437f4d0b8cb619f2683c65b0dfd3406356847187aa197437f446788ce00842384cff80be11c267ec43d08d133de8ce86990c1933ce1a6835e99df083c2ee48d391ca171c4694ce78b6214ac2a84ce38a5615521d8c3dd076132860438085190131f663e88f90d6a328436c4cdf8aea1b6263ecc6d19a231f466a87ec99b3117c2ab4cd58452178a668c6b525c531f663685e3010e021463e4ccf8d4a1834305805f087e11a2665c56b0a7932fe2d98cb69977113c2a74cb7833e169a659c45f232132c61a58360995f1ad436c4cab864e100a652c5f50be600da650c56f11a5327629585a495770cf455d4c95841e1dfa649c3cd0dfd08b635c86d8843f08b410f80d89923160c2ed4c8d841e177a642c1350aa1320609381c298fb083c0e04c778ad61b62636c087011616bc2da88e518a222da633c3d9081d31961a1867887670d3c1d94c6184960b2262ec08b0112315262cc087010a245610881c09213022c044865b1212245462ac5e90cb13146291859c989b023407980d8988300741384c3d887612fc8bc49458426251404f4c3780b2484a618c05b04ed30be0fc81ff03fa3e0a611c0670ac21d9c8bb8146983f010c03380df183206b4911872a983306ec04f43ef8d5e09da0c8d2a703220fba60ac5b703d1303691a807897ff081c08981a897f7185c3354bf38b1a17825f8c09f128a08525eec1fb06d604fa0ecc311047e07625edc05924b119ce33986fe97af13fc284913697a71bec33a4bcf85ea1bfa5e6c5b90dfd2f2622384450d552f16044831324052f068f5813e977b1104234442188421bfa5ddc1591f492ede19080fb083a0d225d9c4ff0e752ebe037820b01b12eae20c8348974f107c37f4ba3897201e45cfc72915cf1c5c28e4ac380aa4962552d22323f526ee2018405079e26ea551c32306912a760378c0c952f00649094a7580aa484a4d7c0f500ae26ba50ac3a903ee06324f0c40513770d4c8bf49b987aa197418149b387ea03624d7c2f124b126ae218847c9307042c0a7495780be11a24a2d2510ec50e2e1c583850d55250e1a783ac9113175410a47c5a2ea005a3e1c43b22f11f0621d84688f7f00d423547bd8d5a1bfa3ddc6fb0cf91ede2e8855d042a307c0a047b58282488c3a147b38ac2051a3d5c73b23f51ea629c812a8f4f06cc09d47a3887606c23ccc733013d1e4602b92128f1b144c21d848c8f17074c90942ff809a484a17dc2ff0df60bea3c4c0f324b11e1e21d846c83b3027c39982be83af075c0ec86fe8883110421f86aa8f0b07e439d4783a3d21c0217cc05705f249623bdc52308a214ea1cbc159071f0e3c34e83968ef301748b6477581124baa3b9c4ff26311db618b92f88ecf141491b4757810a30c23aac6eb230906b60f781ac8e9f07bc927471189fa1c423a6c01524711d2602d82708e8f12e48bd46e78d5a1b9a03cc06500f10636043818c857f022415f418f810e063a0c9c087032511fe035847e813f021404f447d80d611f2241c06b090512060358480851301a4144414780ce051a0a0c0670281050e0338142828b019c0a2413f80ce04fa385c7c10e151cfe3e087a68e7b1f043a3473b8f8633f2381c7c30e051ce63c587be8e6f1e2c3db472d8f161eaa38bc78b0f451c4e3da87bc8e1f1eec3d4470d8f761d9a382c7c50e09005e38b80168e171c4c00b47058e1e005a381c70b002d1c0608286e580ce4842371c5b923491b8603892b28dbf1b248db46a18122465a347c0912325194635686e4815b0234056460d8d5e1832147c071051d138604984e089cb024c272429780e20a5a149c07105250a460388290852b01c414a42cf81220b3a163c091058d0b2604882c88597024416546138122456a166c09105990f0e37583c28aa31ac42a845a78dd2169a2d4c6e90b5116ae37485aa8b4b1ba42d2448d80e612320a7c06f029d029604680a481570234055460b8d5e182a308c6af0c25183e357860e8b5b1abc30845578d62155a2a9c6b10aa5153e358854e8aab1ac42aa408180da02022cdc6ad0dc1165e35686e287931bac1e443c58dd60f121e0c6eb0781156604791568357023c0d541a9811e06a20d7c08f035d146e37485ac891f01cc247449180e61242053c4d1014d0af604882bc8a0f005493344e38d92467226ec44322dd136e028916489b300545ee44d5802a2f5a249c01517a5113600a8bce887300545e643eb802a2f221f4c01517790eae00a8bba874f00545db436d802a2eca1b4c015174d0aee00a8bc484b700545ed41e185a209c20efc1e10dfa077a122c245036e06d474142459d8a06e479f41b180e6124a0c8c7b50f11041e37e8424814f02a43518697014e477c68540a781521bac05383ff265e029c08380a9258a06c4160410783221dcc05491ff0de21bbc37481e5020e16644c1928502da17746d54107802a48e408341b1809a02a419086eb080e031c1ff91d317e5064605480a7258a324405386ef015247fc2cc92c50dd60ffc68f85df06861ba46b782b913da02ee2e089e0814f02a419086a30d2e1bac05383950416100c997819101521a5c35180a7072a09140d891ff0ee61bc437781e50dd2) (ReplayFast.packedGroup 6 0xae4049808f056e23aa090d1850b5e024c04781208f8b03240638091080e42aa04bc4d310b2025c20a881b0fea02743e282b9123d1f1604680911dc1134e04b841501260244269881b0f8a479c4788f1f123d3e0636285eb0d151fe616c8ee08f8b105404b84d3103602443fc87c50cb6247c33e82b9066242bc16e829d20f11f1645f881b005e006c016891308de09d422b826520b9134e20a84d30f8a3ce646285bf11953c86049808f0b6616a2746c6c90b351f163e288358b8e170446f482b886a48023fcc0c90f8f00b414747c5882a134e2cd83e58126023c34d851a875f024c04783af106a0f9441691e7104e20ac63685a90b66049c3e643e587ca20d21d7c097107e10541d788590f9a061c79087f8875f1054049808f105a0ade2d781218b561a6c083c58f0b2d025e20a91a50126023c1d780971f02041c3e688351e72048441681258b5e16a2090c8270f8e02340418091011e061c628809d09a63a8474681c303820adc09281210f8a06b279cd1e7105a3cd60c38f21811a023c04e8ea49d1f08d42164107875e041c1a88e8e820f0ebc04b84151f02041c7908093011a023c04e8ea50b523ce2790c3510fe23a3e1f38d9e820f10541d780971f02024c0488f350b5e3c8415c81071d1e1f92083c3510572367c1ec81069e430ebc04b84151f023cd42d78f391e413cd620a87e9013a0234048808f1dc23cd47524f8190b23e0441a4f1f85723a3e26b90ac812f023404780971e3e3e641e98e8e9f33025c78f91e70fca16f43f04f1f9e3e3e0478f86bb19be1f6a7c0c351011a023c11381df1e6f047c1b04f1f8b9a023404787cd07a63c7c8af8827044e07940ef85b3023e47c278fc3d3011a023c747c5b923a9025e7478097104e479c41683e58b7a20aa04bd1a5082a025c1d74107820e027419882de812f1aec049808d0106024404786d90ade235c1a882b91b3e3f847cc8ee1215a0f941f180970a0a360a747c57522a615d436c86b910550ebe20a87f9075e200c74787cb0d760234015801b011e337c405813b024e08d479b8f1f036e39ea790c093011a023c7528fed09d63fba747c6bb10b2337c40543af8ff210548d280c9011a00b404791e7100e0a3c1d78e8f0ff2469406480c7011e061c7c08fd906d6101c7f443afa3ce201c1a8808f0b721f2c0c38f811fb20dac1d74e8f8f960f4c74744158742472c20a8fd51f8a1fe479087cb06a2412440191e7100e061c8ec5049a3ca1f2a790c7f90d760f4c42c8ed31016337c4014f139d763c841d48f129fab10543fd8fc587a2023404883431f893e461a68360882b0e848e58fd5234a032401692c3103e0a3c20a8859083d3b4e046808f0b723a3e09a81e690b30f4c046808f2091105620a841f90b2454c2b7884e882b1f4435d8415109231dc427441585a2023400d802d0d62479c2da885322ca1bfc20a841f04e2098c7c88ed3013a3a3c1b58ecca2cb0b44049808d003600b432d886510ba09d4132809d09ae3b52829cf31036e39ca7c8c091011e3f4c8fb841b1f213c4e046808f1e263c8279ac2b910763ce435d85b10b5e459436c4ed39da60b548294f1d8bd2180275dc0911e3a3aec0db81b91e693aee78e808d012239dc0da8ebaa3ef02340488ecf036e400a7eac0c9018e024c20380a89d470234048808f030e02747ea8ea305a63a8279ccf390fe141262db822f03c940d626b86529f2341247c8836b206947c629e85231059479e049808f0b62478a8e5d1cb10d1479609383609fab0234048808f1d3a3f4c16a8fd4a3c714ac2d551d5844e07928e5d2c32395473600d802d04e1472e8e5881a9e27464c1b58f131efa06ec74651cb87a20234048927b04ba099c181865f12254696063802b029d465e0c38fe8a32702340478fc31e3606ec74f519187de0c0a7e2c65d06013c760468091011e3a847e281bb1e3946161f3882ca2f70c0c89bc01b005a09da79cc18711d53c86046808f1d7f3c8489b8f3903723afa790cf211f9145be015801b0d6204ea8b6c8ad0aea237a8b2c8bb0aea23fa8b1c227084d457e41385751069456e046808f0b6e08a40f2515787b6103a757c1bb036a3aba790cf2103763a9a89bc1b5036e39f2764c1b91d913d5e7f48eef03723d5a7d2c32504a20a4279fd3331b5b47a409f4dab863e36626d2c6632381367e15c83ac9b37095c12c86aa9b3309241484d9180d208ec3814d8d81f6108c1a44d83820a34da6bbc2ab212135be18b81ff248535b607d8d69840a03626b2c5130921358e18e82c89ac30c74172824b058d357e2f486029abb13ac2748e7e981b303423e473385aa027c3998a8c8f5301243d44d5181220c9c06c4d4d86560a3a6a1c5b303cd34f608081051cdd34ee08c91bc9a6f019c9154a7d83ea063453e81409a6b017c01b4d31847a0b5c5464d2f8bee34ae36686aa9a4f142c30b847e9a4b035c0628291003e0202691c2070226053a690c209077a0c9c1fe4d1f8caa0f6415983c09a370bdc07a92589a330fc41a983c09a27163c8b44c7d8bce1802636c5210ace14f248cc58f11f316dc2ee48e58b6a1bfa469c5b50a9d22de365859a90bf04340d447ed810a217c3f680870382083c48c88b711f231b42f148b7810e021442f87ed0386047c46985bf116e339c4724919810a217c3f68087038631f448c8589024e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed4711451781da01b4039806f1bae07bc0808141245a1d943a5924b00e23854066802501120c4411f8d37151a145c1d28215035206d46f347b5817e0064052807100e601b470a87b505d2381414c8e288f6b02fc00c82eb014902be039806d015e05d472c40af80da01cc24a8029003202bc29b853908d2392a057c06d00e601bc2b2811f019a00946e980af1b721ed46f381ab039205ea3dac06d00e6047c6e980af1b7202fc00c921300da01cc0378dd7020207d40a0874b0e8a02bc6dc8565023e06cc09580471c0a05ec05f82f900da01cc5e5843903ad02be036807300de375c08080af1bce07d43da8dca815f010c036807300de375c08080711c2a033c0668025035646f40d9812b0e861cf4911872f17ba050471f80af03de0ef404f8df51c460b4416a8d8d1c51374e2b28ce7114d158e03680731cae158c3a38e589b9b339c2344dcb808606e409545638ac6160c24a8029003211a46e4456380da01cc71a806f1bae157472c81751bea125401480191cae174c2b186dd0b120e7c6e4846d242e489a2b1c06d00e6395c71a806f1bae157472c81751bea174c2b189030c961b526e4c07300da37247258e57095a396a6e4cf631ca6125c7334dc79ba6372c039806d1b8e4a5c71a4dc79ba63734039806d1b8e05bc6e44e1f8616387a7b1c4a12509371e6e58dd31b8e37321b4c0d1019a01bc0368029004a1ba41b49343237e15843a688c09c3f0c4470f4dc79ec601b424d8dc69ec701b40b78dce9b8f05bc6e34dd39ec612d46e990f1253201cc7b750f19b9601cc93c4f639ba6372c6e6807321e205bc7b1526b8cb63cd27b4c5cb0e6e1d4a6e9c4a9093a372c6e6807324f205bc7b44dcb9b9a125401480191ba611a42a58dcb094612a47bb4dcb80da1254014801908d2152c9358dca979f033c05f8ba7179e0d226e9c0731ba63dac039806d25163722953c1c92425374e6e9929982de373293ec3cf0355374e03692991ba638e425491089ba74a6493e806d1b9a128c6e281691be6174c2ef806d00de4aec6e9529980e643ec0368073253238d293ec4951b9a3db601480190a9211a26e6c07324fa37347b6816725664ae27b6c1670bc137360398dcd254e3db425c8f6aa54f129c2518f749b9b01cc0368dcd1b9149f6039927d254d4ace039806d25624604959849f1ccd4ae694692b8a577158446352b980e601bc0368df51cb217446eb855d118d4ace039806d230239a2958c4a70952128c8a452a780e601b471a8e3b093e38e2952c1ef04314a8601480190d621abc23651d7a3ae0eaa94fc0a708994a6e0cf835307854a6603984a3097643fa94bce3d093638ca94ac29b20c14a463418360a51b4a3425c84bb22814a3689e84bd227d4a2e25d8f6e8487160c2344241848609043454dcd9b9a127c6e552898f2648fc8ba924300160502942c49b1c9d38be2f8860c8c6b38bc70d46318c6a1a64318527da4fa12f425390fea4fb43f4254910ca4f349e425a849d21fd49e687884a921ed3f3624e90f49d8704ac29b8592952f02fc54b4eab9d563f340dc8ec29d5706ec0da8eaaa4ef1abc6834ddf81a200a42704d8383ea360a6e0c26724f536fe6da8dc11b5e06dc6df4db5a4ee36d40dc8ddea4ef06ec0da8db2a4eb09a43025273a4aa38d2936c07300da38d42508e3ca4d701cc0368dcf09423722933c07300de01b46ee84a11bad489e47b924d244d49961a4867ca48f0f3c923525f8cb6182a92bc3d1068610b292ac4a3095e43c2929c6cb073a166a927c65f0dfd4936418828511ed47ae14491eb028d38be14c8e2ea48f16cc0cf81e2a483186c6e152398dfe16e4234523780e601c425482a3213937fe1508dfe9be337bc1508df0a46b01c4036923523e237e291ac07100da401c6f7829d1bd9401e15182ab200d48c61728348a07f16cc37f4e09a07e0a8c704522fa14a0a6c83a522b853e0a6c828522780e601c43218479213d487632f8610a4370a6c733521780e601c490ac5f10c65464637b9190a4231c9c3c984a3257211f2907c2cf0592482e1a99207879a0f0a901c431093211f28fdc9790ade261a8fcc021005200bc01a852d0aa547de289848ca3e3405c14f900ca3ab0cac9a351cb818a030c338475d887a139a399c255051d001e1d482d5000e063400280110e65001e3ae875b240e1cc43ba8007013d46162cc81928e670c24399516583ea04140a3515f80ce07f495350ad88961aaa3bec31105111ce60788080857f0afc3be87390cd54126288844b09c134661e58d189fdb1bac1e586fe9fd317a42ff4fe18d0214f27eac5b70bbd3e6637d86f903ca2b0e56181e29e6b17c43054f1f8c76179c2ff4cfd8c1a182c02f8cfc9dc3027427b4e9588b6118c01b4437803a10da42cc265066a0b8a40bc3e1081d1fee2c18ce68f8b016405644d3a0f2422c3279092883f3f1404b44158b12165a090c45f0995025e04b812110d2207c20f8097103e0324016828f082a1fec8d280c7011a21643e8809d1d2a3b5c1b584071ddd0f962bc86d8875f42bc77b82d521950ade27490868243025c20a81210b360f9441a884e8243163c20a9168812f10541d784d3012e04842c78597102e032c06480c70d92204c33884070cc60f9c8774121882a216406480c7012204843f882b9080e0f9c8554121882a3cd420a81210f8a) (q (ReplayFast.packedGroup 6 0x4bee1cd838ea5f315cc2ba8b2ca5eb05f42628178a5e7049c2a147d780c61f5a977c06311214bae10881bea5cb02040bc52dd865219da95ec251064a0b3a94cc5730aea159c58a5211840208da8c8c5cf232147c629e91d58d120d828c8c5d3199146161d18d56a17314847c0504f8ade1b622ebc2110bad001e186800697e3037c5f847b783e61eda5e2c1f717891ade31c86b6a09b1bcc8c8503d81d24842803d00723e13c7e2298f1e9adf01a46b7500f81ca0852611c1fd18452fee2858bfa8d431a9c3504f6381f64a62776c4a91ec535b60fc9184923308a448c4ca7864235b253ec10514f930660218c188eeb0c4c3ba477381da1dca3b3c06b0ecd1d5e01d8756993316cc8274c978b624af2645c20b23a906b603381ac9913021c374808b1932460c64b808919164bdc6449225194e1a7c34b92dc9dab1ba437581af0066476c06a84e7041202a21b4c06d00e60da421c4739809a1ce2309c3250c253b3e90980591dd902b632e87ed015a031405592592006008427240ad8cba1fb492e84e12006008405647ed9c5623d492c427f84fe1fb4042808b0cba196c76782731da93b3e32d865d25c9381e92e84e10a5610f42aa4cb7a4ba138401a8449196e0b323f6c7ed04fe0214044865d0cb609cc9728ece91eb007c01088b18592205606b84e08fdb197434788151162035c19484e108861fb2458c68f059200d427085110a1e1fb604580890c624b7c3f6427f9162381c37c80f30bbe03d440a865d0116022432d827f2172403c2e98c5d11e909fe061868f0592092c13f459d8d0a1672703c65d0cb6496402b808b0112381c972904c9c0f496402b804d003e1a3c164831d25ca022c82a8e07053e40f2827c19f0b5122c637c904f018a49742708035004210f422485a70cba38ac05681cd0aaa02b432d82791161413e37c865d17b602ac92c801f0042015c77684e101ae0b2445850038df61be47e9c19f121b169c354917e91631be404380890cb624349728fd3209e07242ef90030ba623d422b88b0a5cb099c131880c921b022c04284f4902b021404488150cb6243413482e0a103021c04483b29ddb008402a8ce309c938ae06180c5059200d4270427f81160214715827f1dda3b52715c0f11c553bb614c8eec9c57022c8408e2b1c0e0a7c82a4e2b85320a6c7155081a07a42041528e16a5bf17ac32c52dd8c3a18dc3f652db8a564b4609a8554902b197440a52cf823e0d92966c57f0bb54b1e1178fd4a57b067c7b652bb84920a3a95cc35307214ace31e8c7d84ca31f2958c31f05294a86018801d04ed1a861e183c9079a1a8294cc423046d4a5e1248292a51b1a9c319528b8d520e528f4d1e900f14a1e02892869307260c0c1477d847e1df2942c05b02753f46882910f0c9e42ba764c4571abd3ac67588ec91fa149fe2da8550a4f303ec2f0526789462a32913c6cd0be218b28c0d227230148de8bf82e50ea91d1e9138e670e8e39a2917cb03024e2582913d2b12519480622b8b5485ff03c417f50f193e6115c4eb506f849609d27b6c52b0b4d397e35584411c5b17e401b4dcb880e10141e5917e8d1f09443474dc784c6099c4924dbb8cba0d22238c5b708e12f3e5e78acb0ad62bc25e7c5670ade2b4a4a2c31f05211ade35b86d688ef11d4457856f114d11d62ba856b118d02961a6868a80c701bc0368063014a11d46ed806324cd11d603784a309523ef2143c5230a75090e20c867c815f13ac7314063a0de11d424a80290032090c6e380a51b9641bc05784751bbe018c28c92ba80c705d4080849500e201b403180290032251404280431cbe38646fb8503086a07bc0dd80df08d214dc2c18589025611dc3a192230e060a1c0d64945892a05d40368df71b7643c47168f6d128a4a8400c8d1b179d43c60368e5f0a06022c0388e1902020c2c2b08ec383de03ac69b4dc984e216b24a2c0cf019a49fc054447782021cec3a18ec288eb02bc6e4428181be251213fc08501163b72057c0a50952128c6e3906f1b9605d40389227246e09fc852922f053e125424e84a321e212a400a80bf05f2437417880ae84ff128c254922f1e1e12a42518071214a06ec04280e5007a018c00c802704fe1d2c92881e1013d09fe0f780e5007a04040d6874f050209fc23a8477240148be25484a300e248ba936c72124461ed291bc4a3095240c2913d06f092a3db4052849d094612a489750f1a54235e284ec5350d553ac60dd81b51d6141be95980a49cb31a6c8ce4de789aa1bfa6e9c2c10dfd372e6e5806d24da38e26e5c0a50952128c8844db980de05fa3dac1fd0e7b15840a040a5814a01cc39e90ff097643ea39ec73d0f6a029254bc1fd027d2a3654684af096a44fa546d125097644a23dac07302ea4a3239ec0a50e7a01c4039900b054640a239eca8d0a32029425d84af0f6a371c072803d092a01cc0148019152e04040f782150eca1cf4095853708d244a254bc07300de3ed2546c0a500e648dc89f47b5814a371c0398071036606ec3da909d1e022a3496b829b20dd2a360398071213a0a7c86847b59b8e06cc05284bb037601cc54b8f028ac701bc03681788a2f494404f40af819e02fc5d38348814b01b4039806f1bae371c71a8563015e37d40f78101028248b43b28e5701da146410a81b3037636e40368073017e006405282d10a2e) (ReplayFast.packedGroup 6 0x64620483a51fda1a4c61d8c2917be169c0358509010a06141de81bf186a3e440f980df062e06429d5c9fd013a2f7c7f681c509e616bc2e98b8ca753049c1598c550cb21a1429e85650aea4d9c2d792d4a7331044715939909c200d49d3c2c9063a4b729cdca0526ca2e629ccc0d7272f0d2498f536584d24c4e04e82e0916300c401988b0a613027427a467f91ea19fc01a8dc9889610f46e4467f89c24d4c8b94411879a1bac989867f08221ef42d083c522fe1a9c1ac835326124f049df8404a613030406a84e1004210f490983030c1609da981c56f12cd17fe108840e882317fc2088bcf96ae1ad436c93971675104698985ff082225cc35a86d90aca259c2b7939912d510462ff867f277e4e3c2688bcf15a610445a693650d1a1a443578b5326fe1984331862d16a92f3e9c784d126062f3c9b2868d0d221abc566937f0cc2198c3168ace979f1ad436c8bcf158d4c0e1e6930326124e6c2088a3d255f0d341f092ae88230f34108841108260d2c19893a706bd4e6e1e68353078e0f040d383d9081a1044198840105fa1904136939b16914c261e6930906960d4c1af825d05fa0cc4206841304220f8451e530988222d1c646c647080117fe33f9313275617fc9848c8d13324d1c6575309a6264efc57785af26ca1abc57a84572612176a646c3cd191a4c0e9b2869507820f6464ad1b50cf932365ca8127269a4e522ffd3ab262619fc9df84d1191a32544ac895126ca1abc4a985e908ae191c2ff4c95879a4c0c2d793650d2a1abc1e083d9275e32bc64a840ea6074ec44c64c8d879a19fc646930327564efc5788127272a2f3c56b5303879a19fc9818c8d8b5e24340c28127191a06fa981d3ab0cfe4efc2689303024e4ea41b083650d0e09743298e2f0cc62e4a9d4c1270d6a1b642b593a91f2229229d4c3cd06a60f1c1e0818507b232049d4840ca77b17044bd53aba6264efc9d593bca783030c06b833d09c20c040109212a77f0d0c33e53bda73a4eee2e0897ca75719fc9d5939d024e31b456f53b984ba1842208c211079a0f1c1e0818507b2245420893a9812a0cc418053038cfe4c4c268930327522e344c593b788ae4ed609393b386c24eb63448540a7530f349d693a9171d4eb69d693b1a70a32ba9d6c3cd024e0d941b0825d06960c0c1e38095030a3202981d313275a4e745cc8999024e115c9818542a75b19fc98983cd09a24e749d693afa752264a9d6c3cd27564ea457b53ab879a084409392eb038a061404a83c506020f649d553a988ae13d49d48d5ea7570cc420853a984ba025418153a784ba0bf29d2c66326fd4e7e271856523e119fe9cf867ea74713849d0c5110ce94e7e33e82e50c1a412433a4fe1824e337e2ba8fe119bd3d1e09393949e5f3cbc7a381b71d154e7635a8cdea73717c4306860b04de4e3621e917309c14d962d78c92a68314cc0d385a692f315ac4bc467f85664e3c1e686eb09a219fc9a08c5516764e349b293978aca15bc9cc8b4aa71b1afc36c936596ae1ef42d785c116954d065a88b3725be1afc5a786590cae1794330933516a61b642b2856f27322d1a33fc2b326260f3437584d10cfe1ef42d793410aca138c9b28c5508ae293c4c5856712f5293e2b28127273646743658f91149d4d969b292df16da159c5c653659716159c5b5534185664d0462a9397272625ea9a0d34116da17045c6534185664d044c385c112f14d0609393408cff0acc98984d10cfe31549b2938d13322dd40938457273714842a0538d8aca4e349ccc5af0bb54d9662a9365272f049c22b8542a6cb2664116897a8cff4c4c268867f0b5e4d949c5c5650bb54d969b28127132608b44bc5365a72a2dbc98bc5210a7919fe98b82b30cfe4e349b28b8ea62f2e645b69317132119fe159867f024e4e549c5467f8cfe261a9cacfe10db14e4e29084570a754e4637583531a5d4e3e221850f09c14e362ba856b16ce31545b1538ba7164c3e9878b94a7173154988d311171d4e26263805309994c4e2d9819f262527860d589e0a70f0f8451d53858ad625da9c1c6af19254e061978678a6ff17a4329537d812614b42a78551087a04c401b537b8d62324e3758c92a6f3035420253778b822d6a9bac43d0b12153a9b9c063114521ae031886a9143018c450504f8d72413a9b8c03100660b3c06b84e6a6a3034c06a9350a6df0824201536d8cc62dfa9b5c3d906dd4d660149358a6d315bc59b53678ad62d8a9b2c56716dd4d8e62a8b82a6c31a241af535f8d824d761f08708a6b7086c06c535981a2139a9abc51106524d422cec59d0cb14d56225843d0c154d4e12c824b0c194d46167803509cd4d3e2ba857716494d362b58b66a6970e4c9a4c207022606aa9a0d3410cb14d1e2b5897aa6831a1429e467f98aa19644c9867f19bd4cfe2f89334a677171c5b353398422071299bc28f0c614cd6364862ca02743242e99012a667164426353318b7e4cbe2e08b32a65b15bc2bc8afca303049c7c84747a3021d1a995c5c716c94c9e2df8b88a64b191c36b53178a424c5a991c02104ed4c8634686fea63f144433c531d8aea150a4c1c98303014c6e1ee8ab0a633033c01b5317824e332a989c5a70d261ba464953118b822dba987c5c116e94c3613785aca61315942a1853b024e14844bd53078cb21a1c1b0530584020362981c56716e9))) (q (ReplayFast.packedGroup 6 0x44c247ac5c716c5204640889f1262e1042408ccaf273215dc2ba8b168f334c7c92e471b995e4e642bb8b208ca727c42df89f888232e3c2df8b8285c309a478e42df850a410a0c8c09b0321070634686910c5906469d0925c815b06ac4f083c48137026c0c8865b0cba1bec37c84d1200602b44b889dd013a2d4413482e109e60acc48681850382083c2ef85d3169502b60c8865d2006026c056865b12da13449bf82df0cc625ba16fc65b12da1974490826909a24dfc3308cf3278224ca056c0ad0322197404d865b0df6134416f9347271e196c32e86fb09a2277c62a937f274a0acc33093350c624f04353827d133a0f041a686c126d50b7e4ec8b5311622d3c364859b05be0e8456642df84c6194a056c09b0322197432d8c8d271e13444ec86b51961026e0c8865b0cba1344801809b015a26444918928815b196c32e86f9015a104409389e8815b27f404e8127038a2db41078c6d2761026e268809b262e02b2135c59122d102b60c8865b0cba400c056809b09a222c44c7826b13261b242cd839f12760d346e3835e84d713444bc40ad8136064432e9003015a1bec37c809d024e4d046408185121a0acc34788f505be0b8409d82991ce9026e04d871b074a134422b937f18aa199c76484f509e209ac69880e30f311c6e9db809a84c3115c9d9409b83221974801809b0df2196c492812704c24e7c4ff4261979e1ad46e4409b84fe197426893c5013622c4493409b88ae19741d284d1024e13d404d845726fe3154333866310223b242a082611a621494293871aa78f0d4c68c83f10d960e743478390a78b196c32e88b113f5168e36686eb01264ebc68c85a311ea366c9c88036a7871b248dc50038df2137c80153c1a71e197431893c10d1e34629e0c6cd271e1974316863108960a3427093b9818a0d2433d4c67841e319a9d8c5df17194eb61a686c50d15194e1af86870696196432982b30cc20f0433d83d923694e964ec93a513b54eae9b48b46a5fb4bf433e530ba61619f29d4c35326cf1b341ca53658d12113c9dc8362a60f15ac2bb8b0ca3371a3c95c46d786ca0d8434486830a8217f436b4bcf824e3f849b393948fdb15dc32286da8b3f293c8cd4411813a4d92121c58b233906460c88fd30822167c1218971271e1344458896f0fda25b452784e10a2243c23f6c4d10fda25c2121c411179e10442cf824313ba02745a88269260e0b8a9ccc6b50db224fe2b284c6848710445e7859f03221044268938f273222c49d4893f048609a49bf86610cee0cc42d0c09d05c5090e1e586eb16a62d3c3de86c90b42166c12183c4927f134445893a9268e4e3c5a98b4f159a1ab449f84e10892112c9c89335273628fa9d4c4d10fda27629ccc6b5273232c604e84f51962113c36c86d70aca12c42638b02a73332344ec5347813a32c6134937f05c6265633083310cf5167e0c88fd3082232c42cf892912462f3c4c8492384d2115c49189990c061a142f3853b132a159427149238c061a149a3853a8b3f10445e7841103223f4c65884d112464e3c37584d127324ea468c83cb262e264c45886ad0f7a263c2cf85a10d9245fc1e286a707e61ccc31953a9a71e134498b8953132622c4356893f131e1384364844908964e44316893b273719849af539989a21fb449249239fa625e4491538b84d233ca4bcd31712f232ba491cfd30d6a1b642b58922a62f115c62a84f505ae3b227e9c5b3079e3f4a658c411179e10446588127271e13444f4809d26ca13d422784511656131c5b68565262d4d9622b84f4a15b112485649e993fa115c2a0852113d132c62088bcf196143c671786310cf6489c9744cb784ba38ba658c1910822049c65b90f10dfa1684658917ea1e343c404e8c81030a24342d383cb0892466e49f84e0a1e3049c26887ed13fe22c49cf89fa996f049c2688f91196e1bf42d785a122fe0d4c878919b14ba027427985d3038932de65b81272336027464081c5030a083c2d385df0a3e14f4964c56b0aea2d8a8cdc26906c943c63f689a4996f1ad465b8dc9a7161b6265bc1271fc20d8487893ac979f4e8c527c0350042372249fc0d7018a4e5a458c5eb0cc6194a3f6d37f0cff198433a44df916223d43f6868f012632dc1e7819f03ca035c06a84df22e6169c0f3919b04ae1a6c0a88167044e0e542024191882222c433f86eb032224fc52789710b660f3c3de8bce949f0acc2688a4f259231544b64a4f8566134462a87ed012625b456685b3196e0f3c0cf81e501ae083c20783d9233524fe0c88411116219fc1598a4f0d1e0acc9c784d1127d293e4ee936516a124fe62a92df0cae2d3c330863083231044458867f05664e3c37584d127320f2c0c892c9149e4e6c4cc892913221ef413485a1275e33cc49f539ba5924e6c62a86590cae4b7c2f28661266a263a9cdcc551325293e9cc92c903221044458867f0d1e0acc9c78a4f1252264413482dd260f0cc433e52c98b66067c7f686930b4d293e15984d1149e16bc2d98c55273a261a527cfed0d261a3434885a7033e315496f86572592263a0c8d399082222c433f88f50fda0acc0d9813b03224c1c09384d127364eac22b8a4f0a854c1e15984d1260d4c7628880d8a60f049c983419189a24ea409387ed0d1e4e3c26893ab032216bc2d084571f224ebc98e8a60a75f0f2c1a983f10785) (q (ReplayFast.packedGroup 6 0x27da2d1d04b24ba168c37c93a08b47412c04d85a309ca11249ba506d8b7e4dda825c09b0a5616c42d1938f26ea13842888a0120961624592504b8b0a339c8b4816b09992cee1cf92b8924f0c7c33b45a381362c1c2d184e5087a112404d90430b464974288892713460f34272803301aa035c59d84d1015a0acc8258c5520da4d8a825c5a324ba144449389a301aa139401980d7079a02b432e843d0896412a493c5a30136249c2728449087a410a493c5a316761394019925d01aa06ac01a80d70592112c288918309a2269c1e58d190c6e249a892ca5b07c22ba2836c5bf171d41a62948b72a0cf171c2df8b68a09716b41728678a08716e4968471b8d1e0f0231bcdc90d3a18dc38d868f06560f126e4d17f07860c9c1644b3b8b46026c59d8dc8a00716d411a85de9677139401a843d089200849ac90030b722cec9be5003a4ba14444d184e5006a035c164843d089200cc06a83cb035645fc1a58511234e3cdc2aa4dc98b46026c6e48e5f89ca10f422485b917f5372692e85110322269a658c3c5056619625fdc54f167715542b2811f17f52c1e2da8c9093bb084420949a789ca00d492e80d7059200cc06a80c5015a1bec9cb44a5896e12c425291248b47168c04d852b0b622c1c3588fed0cb6197464b84d1134e24ac4c982690bd231544ee82b3069a34644a049a78b46026c29585b1160e1ac47f6865d09a2269c2f48b3b18aa0acc68c89a9069a099c4ee4b3b81362c1c2d189a709a24d1a4eec3631676180a4d3c52b0b621ac47f6865b0cba13444ff809d134e161c2a7844f09e9269e2688b25165a160c5c7851909e5168e583809b0d6216c47f6865b1bbe19749a08c97134e1ad499286b50b6214ac35884d11162263c2d189dd1275269e583809b0d6216c47f6865b1bbe197429585a7030a4d0426886b51a62269c2d1932516a226924d3c6b11fda34c4458865b0cba32c462a82b31a324d1c4d34d318d6a27767c889dd0db132c65a889fa964b16c4295854f19ce10f402e846a960f026c2d88b25160d3196649859f8cb6167a5fdd2910db12c7632d859f0cb62c72592c65b0b3e196c9bd4b0798ca026c64b8b250a5616c45fd8b07125609a46af844f08a6153c2c38964960f026c29585b118ca2c945fd84d1160e270c04e84f5089e114c2a7858715892c1e04d852b0b6232446328b2517f6134458389f9013a13d422784530a9e161c5934c658136325c592852b0b62169c5fd89ff15ee264c0c28c91171e245604e891497f7026c64b85b119222fec63291fb195d2fee59284d1013614ac2d885a7030a32445fd8cb119a2153c2278d2784ce357a658cb51137d2fee04d8bfb18cb33442d8852b0a9e113c3238fe897f714ac2d885a7030a13445fd8b5113e52fee29585b10b4e0614975811f19a215425e7c0d727712d4604e84f503862cee227811f0aa92c9632e809b163b16c49bd4b07842217045b7937f0e0e103a527c5870aa1290e3668e5e93bb047c2b2855093b7084440b464580be016c2aa40a58ade2cea04dc09b09ca276c05282e18cb6293a052c0a505c2276c4ee809b09ca112c2248b5104d219145ab89fd19e6290a322c2e1014a026c272843d230619124edc09b014a0b84272843d0896112492e8511230619744ed860b16a1276e32e8c6515a219145ab89fd0cf2290c19889c987c21032322c401273219145834979866a1032170c9c9014a026c4bc918324ba139421e851108964cd499989a31402134417088b1169e192458242e191622d3c17089da9403196c33a49fd8d5a1bac1a986cb0d55272604d8979139227be32d925d09ca14446328a4e93d31a7431949cf87364ae24e4c979014a026c8c184d124ba139406b8511006a00cc22589a3059234644e48b5326fe198c99b8b54939314444d180d71a3203541e589c9258e06ac8bf869d0e36273c35d86d90aca08d42f049cf947e2674520863905c1272668c89cf0d760d342888d1901ae0f2c26889c90e361a741e083d906de09f431849c993464ab44e449cf947616fc51e49c99162276a4d1c65d18c925e604d925d01ae0314288893f8cea24866dd867a921b19bc10f481186a60f223f6c52916791e562908b608323197433a40a58136064437d865d24ba139406b803505921be405285df01aa08d40198229015902960c8865d0136497406b84e5006a0b24010865b04f210f4225842f0a22460c05293350fda204422b879514023c7c99989ce8f2b09a4836906720d2412c30284a1062a349c5fd87130f2920465c085bf17191fb604d819109ca112c92e85112306029499a865d0cb610f426887ed26664c5c40888b10b7e27d2408c9ef1e3e27223f6d333121a148c4588b8b165211442b9853a8823089c0f440a581360644272843d0cb6460c05289790a4616fc5ca8b8d08ae1fb429d893f16490296268809b2306064437d865d0cb6497428884e5087a00d406b82c901aa1bcc20888111a32029498b8652814b1ad449085230b7e4c5c2f480a5134524869ce931713d9204601a82c9089611248c18921272210141e0869d0e370a3c31b4411882220442df871a93c32e045c28f1f163925e65c4939d16f524365bb8b19121a2dfa490c4d11242249e49385bf11622e4a493c8b1170d2486268939d124222c499549238c821002490c8b116f1243633184510a32) (ReplayFast.packedGroup 6 0x144485684e6920316e40cf91e291db115c143478984d23b223bdc32d0e651d5630585ef80be09c20e7c7450f1d02665c683cf013223b40e7819f07ca2fec3aa43e58d3a46e2120c0df24a230620e7c2410ef6026447683cf07ca17bc1e786eb24a6348c5b681cf039631da1f2cb8d0f122e3404c88ed24a609041e78185120232dc2df83e513a932de99285c123721a745c88b5c98ef16441d0817c97f7164448a49018cb61b2493589011c5d1e261e792910eaa0d2c1b0835f023e0974306860f0df21e2402c81e691db02641e786eb11da16cc5b64755a52237243aa801f006a11a43074a479d2a182a476c099171a196c47686c909c649ac71785911203017c6678bfb04e123b604c88ed04822e348d985bf1202291c1a68c7715ca42e456a4c77a6be17043318b5c948f17045234b318c1a182c57fc05f238611a2480cb4315924e1c6d248ed84821dee2df8d728eb745fc68683c28ccf1af45884659806200d429a424184820f3c2f7d2910cb64c5c306834b257d090604c8b8d079e1bac0c2819f0bde4f1c4c58241030a4c9452986c107422db432c81cb1a1e1c2232cc661140117be0cf818501322e344c5824123664c9457085ed94a6149e1a683e119e6463c14c840c84832cfc8ac85291669026604c85b31709048e227925e813302648338b7d171a2d14091856716c1048e5c483cf0246296c3ca824084bf0cb41474241869a14ec7c0844f24d62e1a091c6eb06a62e445c38d2b0a3e048c29d4099813209049ce825e8a4b092c6b1425f971a097c12043e593ee28ea12fccaf0ade2cca120cb8d167e0dcc5ac40998132097c2df824086e71ae463b42418a4a149c291915903660e94657856b14fa456404381b3074a1ad4524834d06e60d7c1b080690482011c1f2452786a6149429183cf09ae45640c2917f0566196434385268b8b196c7174527879e372400f8361023e4cb498b4525a69a32ba12fc5bf04bd0f96345915903f217b4081875a84bf2e345a584d7116622bc1e788b11692196c9358e2f08c6116c12e8d07230e06149b0915881334c1c04c41298cb61842091c44f24d502665c683e502464e742df8b1f14b62e2447688ef13e215cc2288519069a14ec2a184f709e21a1429285270252026428285c506be097c16b870b0caa199c9214123971a0f940d983a50ef6298c5938905120247ec5be8b95266a0d3422886c10d16135c27a919b03f217bc2f6804302461d6e0c6875b002d1dee3bd8577269e44c458b84d7069a22c41af8b230cb632da3bdd15314621dec52943e5966216fc57f8b450d6a0f92598cb4d147a2c0459f8b4b09ae1aec36c840109622cc2996c6f90f114c1e983932ca66b47ec5be915917294cb65c6932d06a64cdc99a478983c61e240f353378b7e2c7c228918d16c14cd65c683cf23f62df45ca9159030a196c98b532d968a16fc5a653258a46456298fc01f006a11a298bd2910eaa1832695c6af0be234aa983cb8d259d1a0e1af86830db14b3e2b68caea53319043258b04a5231a9c2fa8dc88af315e456551fb96fa148c5a6519b8a822d322bcc579156d44c651e857714613c7e04780231d9d15b678f9299265a15b2825d1490ba640ca811c35b07813c7e81193071e3d408e59a8b4d0ae22c0278fcb270ad22da22b6cb3d0ada2c22371c5b9026a1b8c5ed81e69d9f0f0c1e2809106b5397e04780910789341e1e7835b006e066c6e44cbb8ba2173c8104c91a046174c88e435b86b20d6c01b4c65887a13825fdc6af0dd60d642fa86aa963b16e458e4b918bd6198c68f91c0971b16e45c2c3cf0d5e1bac6834b7b8b7204d42c3855696e3170456a4b6d8cb61ef24e7c3f1139d2d46319862f1677144c8bc4b31896e13c24e0c3d90d960d4c1e789c0963b16242eb4af5824e4baa4fbc26319e527862f8860e93830f043478b3a934f34641f8919a93230b641b24637887a13922d1c09b160e0d8c92e851103220d8c272843d0896497428891830b460b8431b898b264e4cd499989e10b7a2db45b88f1f1625262e99d8b7a8c6f168c1b184e505c200d492e80d70592112c019851101aa460c04d898b079634644c88e5f035618dc2df8b810d6e2e124c8c9f7171a4e2c530498b86c6026c72f89a68baf04d42ab4363813616c4648809b0bae0d8c494c589122b0e848b4436381361ac42d885d712f6325c2d184d1122a16c429585a7030a262c9de89910b6214ac57a8929138209a41b186870c06162465d4991a5d624a608f858919cd175e04d85a30bae16c429585a70d623fb432e8185192e13444c5892913322d4450249298b621ac47f6865b0cba325c58e899112521ad413486d90aca4b3c6734b1d8b6214ac2d3818509a232bc2b28ce70a9e047c22781bf0baa13c24bdc65d1925245632d8c648baf168c04d8c970b6214ac2d38185163a245432e897b13322bec5ca92eb023e339c2b285870bae1464598497b879a16c42959341192e024c5c88caf0aca15bc673854f00ba10f427080c522e63b3c1628301066225ec4ee8adc972316c429586b10dd62e3447d86b517f634c436c8a610aca1adc1a98ce71722017452149158136168c64b85b10a56169c0c284d11316412c4cc8afb122a2812825c4d10136168c29585b1192e169c0c2898b195e15942b78ce7023e25ec97581c3013a27024c5c98b16a2)))) (q (q (ReplayFast.packedGroup 6 0x502a86bc2b905b9428610491bc93674cb432d89b3026609c401a85f508d2182a4d9c5b31cc24cb442b81df188246f4060892d040e26ca620c0311881398699683d310ae196c04c834324ae0c042149221077a077c0b5816f0ada0d0c2d989ef195e4fe45ca8b7d09ae4284730829f21ad4cb61e988570cb61abc9968fed0dfe1a7c2d6822706d30da40f281e9011e500c086928100ba02a49fec43d006d4cb6113932c8ca7194c36d8b95155a50444fc4653995e194c2df93fca8232e4c5be92df85724b7a996c8572822280432d8e2f0b661834308867d0be6462419f84690ce2035402e932ca7fb2a9c9fe8b88a8272a9c1f38a5aa823196c42b83d3281a0262a07c101028150361a1830497af14145eb52df89ae4b7aa05c42928130c9c16751d784f6475aa03d3bf04e1501693d8aaca80700d401886e9237a47b406a9401a68602a2968c52d25a14ffe8338b6196c217045be53fd869e367a9fdd27b154d4fc69f883a2a7f317048338b60a24b4d6c89283e10b7e298a9fbc53b24f64dea9fac263208d4fce1c893f182c60e629f7c32b05214fb61978670a7d70e641d153e5832a078c101811ca7c715846c14857a7c6015c9f2885724d6196c92c93e981ea4f329f3c3dd081d4f9642b865b27be18429f1c857025145ce29985b3262e169c270819d22e51e5605d879516894f86200935aa7af1a7490b835a90af196c42b93d6a7bf0bc433e53dd96120a1c58f53db8d9a4d8e9e286aa94534d8c51453d987ba281a9ebcbdb01ea19f29dccaad0b822a7a915c03d00f12a169dc83dd1509389e7138e01245640e29eac52b262d4f4e56983dd15294f461ca81170d554f3e06180c108054f368e586789c6b128425d8e34a79727443218a02a793160c2f153c586aa4f1295fc071019e4afa9e3c3a3273b052c0bd4e27a73a389a8a6d14d0e0e448a9e2c357006d215e42b82f11a154f06338867a9bbb37742b08e5aa77b0cb414853b99a1e2af2998cab307ba2be2514ca7f07ce28a259fd331167d38ee8479063053638ea9d8c641113d4e9623485f30c19215e02c8856a7432ad43318ab2a217442c38390e896b314ec143852116b14e7e0e4811302f14e7615282991c2148e60cc821b03c5215e1ea865b0d5e183434f85f32471211e42388570ace212a9ccce3d272f432c14f9090a7270654096821b03bd4dfe2dc852d006e04c42a8537d83d2079c10d91bca6f72a542288a8ea6ef086c10653758d520e42542ca850b8e2a0a91dc3dd247528262ba8a088af315e45628ad30ae62bc22bcc5790aee15d455e5369845217821d6c3dd07592cfe59a85c7167d389e83f922b1c4d29c653883e714354d8e1f083dd142d4d6e57485bf15e14d662db87bca69f043c08886aa93db1ad44f653478b7215440ba81e8844b08940405341844a4d6a99dc20508054ad695a907f0546389a99bc1e502d2079a99ad1051dee13ac884532da37a077a993ce690eae3c4298bc5b30b49208632088f6903b01bc87690911f520dac40e83dd10414c1e1428b92a57f01bc0668403071d4ae629985a6a56b0a841558e10a52316dc37f49b38b2605ea0cbc3d5032e074406c832306010fce1f989b2a5072adc2b88ac691f3067c2d542598132096411488f9013147ee06180c10809478e1348a029f031a6c64242598132160c12c498b8a223e0212cccaf04b123b619084048f13148c2908ad484b309648f1835313164a0c8fd88ed0f1227c2941c9df271629128fdca05271629b28f1c0990b1e1a748ce51c38b1e138a26fc4bb176109668e191e309be23b412c51e3967a137c2e38b44a387246404c42438d96090a4f6c6bf0d8229423f6c6c9048509669c98b608177148c3f6409984b202644f680bb192e466e47a8b768177466c12c809913da02ec5c792c9168d466e12c809913da02ec5c7822d16c527b68cd8c9713da096404c904f0b7e2d6a8cdc9ed04b2026465792c926d142e68cc842c84b3323412c4e2d8bee38b212cd0b90176096464b906716f909666468258a31f1c5c3b450b9991a27b24e9c56f0aea274a6b9c2691a0f0d941af811f0d0e35cc2aa49ed8b7e096405d8c97139f17045b0425984b202ec04c931093831a3c4e74259817627044fc8269172a3b2412c49c18176341c4e085bf13e1270605d8d07264e1e2412c498b8d5232fa26fc19f079e137a12cc0bb169a09642df8b4484b302ec1e7819f13be09a45ab8cf3148a0d4c8bf8dc917220acc347825916aa32dc36692b48177026405d898b13e627049e389f714b9270605d8099131627cc57589ed066a270420649ed931602ec04c8a5d131602ec04c89f713e5262e05d89ed1a0e262a38dc3530e364ae24f6cd0701760f3c8c783530d962e444f685c713c609a47648d5f166a114c8db8b0c93db27b45bc82691d92138c6af8b3f0b0a42e28c7c0bb1a0e463c4f685c713c5463e05d8d0704d2463c67985c71491463e9c58a52a2630f8452950b988a62c5a7c0c09325051b1e1a686c70d150d8e1b18c9896bf0e848b140bb9a0e026483685bf01752cce36491b08177341c05d85c116be09a47648d5f1666113c58e4d73889e180a05dc5bf0175358e09a85890aa1343e2df8b709a1b099c6794d07833e0f3c65f86a909bf45fc2d9819f09be16a265bc5e90ca91886142862098ef05540ad81e2971b) (q (ReplayFast.packedGroup 6 0x13c4691817f0aca06749b9806322a620920cec0290b72087c1ea8857026a07a40f38ed30cb62074717826d24d6119422e8037033a2a14336866f26812a16014881d24d616e410f83d510ae04d40f4822509b2119432d8e2f04da3b4c27881e71a4605fc2b28c1507fe19ec974926f229a35843258a849ac3419ca0944f1874604d436684f1268d14be295852f237920766b0821f10ae0f5460a881d1f0209b40148ed304de16e49685125a5221ba41b492a31bcf1394054481d982a00a42dc821f07aa136442b881d1bce009406692bf27c204d48de852b268d379e26c821f07aa00a4769865b10ae16e422e8dd308ca305429680370262079c08993471bce035c19e8301141619ea6f3d36f05220e3a40ec4d9043e0f540148ed30cb6374c60a83a307fe0a4c6f3937300c64ec440e4de78cb6087c42b83d50b7211746e98465006e04c40f48225058216e4357865b22ba087a6e9c5f504da18326b0d37300c64ec491e4c15805216e49c14bcfa57a065c31747fba6a60b3a0cbc66f059d00a63fd85f10cb633f4935821f1c5e09bc234843b005200bc667918904da0f5426c88570d5e065c98b8c151ac20c0426d8dd3179e15b48eb41978ff617c432d926b043e38bc1378469087600a40178ccf231209b41ea84d910ae1abc37785b30b6e065c912833d09b62f3c6f392e91486489c1c3866d2682164c0c04de78c661b349679124979f0e8c3668a4306ee18ca0cbc029005e4e4433e83d5068a0b9497486330c621a743368197246d1fee32d867d043e0f5442b865b0d5e2f3c3fd92db262e305426d821f07aa196c6f352db8cb61abc6498f808ff71fec2d985b72782097496d865b043e4f04136826f179e1fec9b983d50c161a9c2f9932d25b94f060948bcf8ff64dcc10f83d50cb61abc8c48bcf04de09b426d8dab23da4a7c37f87fb043e0f5432d86af179e36ac26d937304da462413791ed253e4a44234843b089e16cc2c9856d278144961d183ff22492f3e10f83d510ae196c35793d519262f3a892d12524dd4f562db85b30dde196c22787fb0d5e183435386990be62ef402985930ada123c9e0c74727b94bb610281de9bcf1abc2c9856d1bcd1fee10f83d510ae196c35787fb278230549ea4d619ac20b3c194867a982b08a49488c1503ca4bb4374812d214203549fbd25d01514f5642b821f07aa1fec9e08bcf04da196c35785930ada4f5418084db1bcd4f566b09224a7831fec9c1c21f262f196c9c14bcf8cb60c0c1828bcf0c1949be93790eca5bf17d485452dd86b600dc0cd9236a50700dc0cd8ecea4df42141518e30a44b0c0496e82ce9f03196c18183050b5a2f3e19e85f5059d243609688548ff716dc96746e3a0ee39a414d90a68ca70c0c182833d059d175e11493c889e3485c296421f89e249ac2eb845d0cb638bc02f85f1043e489413882490aca3e045a845d795fe13c6912821f0aca3354278459f8c822c422bcd2830ad615dc55c44f189e215e410f8565026a339a2bcc56d043d13c604c84d9043e159491285790bae13c22bcc5790cb6136433e89b317a515e604c84d9043e489427885650dc615e43528c848af3196c3068c41237a034c06a8715278113c62bc926f262e194a10fc59f0be249ac32d8e2f00be09c412486af004e00b442b922509e21fec5e9866d043d1fee9e592910d2e4b841b4890d0c5d167e26c84f10b3e1abc32d93cb195e194c3fd931715f62be453f92df15d1167e27884d90cb61abc9e58caf0ca6167c9fc8bcea7971bac1e792908ff704d43fd421f8cb64bf410f5361823e1fea10fc21f0bbd2f3e54a826326c24fda2cfd2c314fd13c62cf84d90cb613c49358e2f04ba2f3c9ea8099195e4b6e9fd85bf280913c604c859f09b248942788caf0ca64f2c96d9317a7f22ad4553826309ae4c5a278c0990b3e13642278caf0ca64f2c27893d5179f31942888bce89e34fe455a8aad154e135c547851909e14f2e53f92c313854d6e1598942a65b023c048917ea62f4c5c458927b15654c5e9fc8ab48ca726d44e18a03140a0f746d2459f8cb6333c2cf84d9195e2bfc04c93170ca64d6c99693cb27f30f744bc50a98cb618322cfc4d90b3d1fe685487f9208d4cde8e5867aa3db024c9fe51d78de202a426a91ed266d0db61f480a923ae0db29f0c1e502ce079a9bdc0bd01920d228a6d14d02ea443c38390eca573067495c52ed8dfe4bb40f242e185c213823aac0d70ea92bfe32d8afea4df49bc2004affa4d62bfc717422580a60892329c65327c148969128d0a8ca7194c1ee8401265b2a549bd8287154d4a0602f860aa4df4a642ba85770c822c8a91ec40126e51c560698714a44b13642dc865b244a19d44d98aff24d5489632d8e2f09b228044d9d1cb15451d56062834889b3215c32d86af07a613642db822f252207940f4875525024ca226cc3d30812215c32d86af136616e47f686ff0dd24cb41688343281a4824180826f04da02a421492f7059e48949b8822509a2460c9a8923d060e13648de83e90576141c2858c8924de07fc38e532d8cb616e411387558d5e0f4c37f869f1fda0da43aa85ac93670f4c42b865b0d5e4cb44d98fed0dfe4fe41a19209044e10a29fcc2270ea9398612582cc8eab0f4c0f281e928061d22126c6a7049a1d524d9c227265a215c73089b307a6196c1a1830104da) (ReplayFast.packedGroup 6 0x507e35786b10c8e2cdaa0ec6b112ee049c59a47dd8d62229c09387dca8371b341cc46218d8a1882a0cd1e9256219daa0bd35509c150568488fa906d643b2a09c6b107aa2f32841d34f006d1efe00f87bea0b30e0c14750418cbe1832521d3c51485377e1428dde83af1abc0eb865f17b518d682086351c154106820829f05364162820d041054a420aa08c46f0afe11aa6ebc0651bad0db637886ed05fa0db26ebc06700d6375aa05c2a70532386aa02c5d3042d30ae03280e7061230aaa01c6f90df60792013c035005a009c00f83cf204530c61248c30a8031ac437485b10dfd4ff62d785b7035535860268d60a7bb500421e80a89f8f01742a74ea5a7ba3f1c75253fb8b7215529f0c6f70dea078a9eec1bb1d494f560dd81b51d3d4f26872861b21094dd634d93749fcb02240438fe494f729ec1f38a24a78309241c48d4ca763157c81e513b83e203b43a050a386520b3a84dcfcb20ca432c14c90909f973f2c153829d20fd3f2e82882a120713d0e2c0919c9e673ccc84d861721453cce30d861922753b067608c7f03762f9a760c1b9036a2faa754cea9037206d47604ea99d5206ec7e54f1b9e363a0275ecebd1ce93cae7438f2b036e3d0a792cf23036e3cea78dcf3d036e3c9275ecf1b036e3cca752cebd036a3a927e3c1b91f8d4e96133826313494e5e1f38ebe8f8f1f1c06c5383807e01e23c0c70d0f014e0614a8291070209529b7c10502814d8e082818ea6a70f4c0f253479b360b1a994cf7709463dba98cc5611edd4c5e2ca81aaa3e70c348f94f8383e23e0a985c55f0af54bee21a850308fd4b7601d8078a5b716d49e452d183520074968516b80be00dc22e916a9d4302240438ea0a5ab181c8b552d1806611aa966c05104ee09c4926c65f0c152226076888899774a840a74c919976324291ac251064a0a3a901cb8b169e15d45cb51fd8a1e110c0d851e9865a0a528b5c05f04f13efe14582709edb16d496648478dd2211a3d7c5cb031e48343d74e918736089c2154cdf87a24ca2527c05f23d923ee03a92b5272d23de0378ecf022600da479c5991fb1234630e861921fd005e219804b002d231e10291fc89b3063c26c80789183142490148af8a0610d423e487f8ba207cc80747b383fa1eca43bce9b1b620a8c748484b8b623db2423c5b30f791ade07281ad007a47a223bc47719a2034443f847701a2164447b44778d6e11dc65748318a16120408081fb10531e4c8ba814088ef1adc414847719ce230235bc6b71f7e467446c482981a2170441480d1023e1adc4538cdf106120a641488c09063467443f482981a2170429585b10b4e047c4188877149e3e4441448318b8214ac2d885a7030a0d841a792eb10951ade34d86b7115e358c35b88c10d3622bc2d985a7030a32fc06886cb106223cc8ec8846915f23ec479856500de01b48b5817b11f645ac06888c111e617442b2868d0d36033c06680bf004a0064013813b121216c42d380630352231c22f827712f60d2491a46b791f649348b580d111e622bc2b7856500de01b40bd86b7023e3e4446886cd1051493647988af0d3642662b28c8508ed23ce47d88f3249a034406780cd00e601c47df88d90d961b24202883111a20f8403188c70b22445484c861b224543f688690fd0c36423a926c0d10b8221da479c8c101a223cc2d885b3249a3f842e088a6a49b17043ee484b8fba32fc42548f38d3623ca642c5b91909293e066806f00da00941cd8a4f07e206a4113813502f1293e038806f25f523362dc8135149d1ade031889300e601b42b284770996018c449845f0d6e23327dfc5c101a123ee06885c111f61acc36c80d100c6231c460856508ee242422f8c8d1199377e1a8836e91f722bc47d80d09207127489748c181a217042df88c091f72fec47bc063118d23ce6ef85a4918f170444948af90fe034244cc45f24bd21fe2e088d890631704414482180e201bc3538699072903460688903236603444818063113246a4410887f1062034448188c7019e0334039807100de1b24202924d07c242542b08f9490430344481806317f6226223ac5610e9d034623a882111ee0344067807300de231c47d86710cc63efc2b0914288eb018c200889911e622bc23a8caea59f1b340ce86a7073123ce32388f32573196c951c45f1e69483e1948d9b241d4a4631593bc91f316cc47c4d638b72358a60cc0df18314a262d992b89ba7197c6e949098b62242291ec6eb2805041e365839f020d1c660338718a44b019c944503d83de503a606c4af008201e23a7d03d094645d43a78013000a30326c1c0871b0542e69e5809893232644209433b86820cec06c4679a33242e437d8678a3ff017423451d78b0649fa8aec321270145362c192d4a24b4c2c33a4f8186fa1aaa78fc66f0cf526ee1e7808f0122031c06489bb1e3d35860789258982b17cc22e860a800f03840034a85a74a184242bc0c9263120768ff80a889e31a9c34c839289b34834391421f8c521aaa0cec6cd0c6500a6014881d24d611742dc821f07aa215c32d86af182a44940ce4225832e0c020cec85709b2087c1ea8029103a49ac232865b1c5e09b476984f1182a11742f885b90d5e04d40f482250582067495f81e78d9a14b49b1419d903a49ac01485b9043e0f5442b813503d208940f384d908ca196c717826d1da6))) (q (ReplayFast.packedGroup 6 0x3240638023017a024404787c70c62198441c8dcb28864d7c44748398d3a4a32350c6310122023c1e486a113d120de41f80c9018e02340478407234a21a4a21888f27ce083c0ef8f130fe9122e06580c9018e008c05e802b0036024404780810f8e46a42c88bfb029e1a743649169080a0f240b58171091618f4046808f03be1fbc43093971071122e046808f03be20dc3f58f1310b9120e73985fd1cfd09d613c82750d9602f400d80810b2246ba13ac2791226006c048802d011e18f448d86cd123e120c245888f275e3f141cd886904ea206c132890b8572411a245c3d90192031c048808f0812100c1a983c712f2206a241c91f12260234048808f102221a4241888f07ba44dc24582fb10360cd413282b92089122e8da888e8907023c048881110d2006c0168fc504ea206c13184830662435a241cfc510360e6c0478091102221a40498e9108561fd40ac8ea31b620e4a13cc48b0906032406382791216246c43092530806221c1ee80c9003600b414882771c260a74701490b84f2122c2418e050c3618f406480c7005a244c42e9253080622141ee82911c2509e624584831c0a032400d8091005a023c1a983c704f2242c30d863d101e098c1488dfa9217006c0168091011e0d4c1e382791a32032405e890b102609a414883491b6737fc6fd448b8906381406480c71076210c30d890b123620e448b848b1b6646e42024db3a86e4e2c409448b8192031c203848a90cb0324065867090870324065867110c9207e1d4884307c2207a432c0c9005a0a5c0498e170122374470e8617122d20ee34e80c9005a0a5c0638091011e372c1e4848b1076245c432861b07ce384a245d1a5019200b414b80cb012219c42458db31ba2186c41c83e710c13746706864f1c3936ce710864f1c91122e064802d052e024c7208dd91c2e3ccc1b58838890703240638091011e120c245869d0d9a372a245c48b0906381406480c70122023c6d986a71b9646c42b088da9b67120c064802d0c66416431984832862166c6d9891311e2192445294110b7e241a6d9c4830126023c6d9851b0d361a9435486332862166c9f54db38126023c2d785ab0d361a943548633286250442cd89130c922292414c1b70429122e2458483018e00ac414814f01260dec71b4829890620a4063802b09ae053c366837b0b36247a414c0c7005620a40a74db18d52146c47848298126023c366837b07120674352851b0b3623c2245c0931bb202346d884eb1bb5120e30a8e05012602340418091011e378459991a51baa30bc2418db11ba237641898509086a376c03580e309151d9e91f847e89072ccc8d28dd50d921854049802f003614242b087671052120c2408431092a393423691e71e863ce2414c08f012637a4082879322ea1ed23b3c615011a023c3b3878f241a378c4148db3075204146b64de38ece1e4c8ba85610122023c6f1810522ca0f9c72a48298c2a1d9c91f850903f601ac041808f062620a492180e31bd5375630a8093011e39046f28dd5105307d4082856110521d9a6f0cdfd011e024440888691226006c0168de09bfb37f41d19443a61a107a6fec91300360244016808f288620444348de184ee099c7018de1075237f2a21c913003600b441f9443111e4c34434827707ce099c701544387c238c2986c091011e4c32a1bc091011e0f341e2530d87960f1272ac091011e378c6e88ceb8ece33ac6b64e05a61a381472a891ea86303240638091011e0de46e54e558126395448993eb282250c445284531c953816364859b073e0324016828f1c2a006c7025431805e006c23784d723ce23c2a08c02f00361334a0884c8a7d7241c2e088da9cbb397430c8e14a61b032400d802d05223854702c29d04ee3812711c0911c46024c72a8e5d0c9e247c99f891686bb00d4019835ca47319743de46c78a521b1a84cc3cd21320b148115099806e069c7674d3f8cbe11949864cfb8606236607a92128fbb469c2ed441b97b2106c6d04539894633a220dc4a31b0d086e0ae839281cf086c67d80e71ab1086ea1b86ad0d261f7484c88d881cf14e407384230662083c358821b08262b1a10dc53901ce108c198820f0d5a086c2ba841315bd086ea1b853901ce03ec0b8944928621594a0e88cb043648e49f540e78a7205c4a21943119f61ab45ec8c791a7e00f408080e708355126a1b9440883701e439092232852050c6b5836708360e8a9f5c68d0d2a1ab46538423267a4faaa21d4370d5a1ac4a215447a67a18baa22c1010285510e24a856ca8831ab4358856ca87f099c5a9543d87463562a1bc565284950c629c8cfb02b635624f9c26704c627ca29cd4310a7233ec35786ad286e15d45b7943b84ce1812a1bccfb286e1594a1cc6f50bc550de356840116d150d61788272a8671a1c1af543199f61ab43588401167950be35786b104ce2d1aa16c22f0bb950ae2b291910ba23312396c72d0ed125b635786ad12da264aa14c1fb281d509e0748c0ca83f1ab43588b09024e25923c3c6af0d621e1a4b6c6af0d6225b42ba8986a4731bcc33a8513099933eea0f8565023e1bd435786f70d5a1bcca1188db16de2364093863d12fa2dcca1292fd0cea19f43368cfb24724ffaa12c6f50bb5508e2b286f50d5e15d432385db16c5507e35686b1283e2cf267dc6f50dee33eaa10c66f0ced) (q (ReplayFast.packedGroup 6 0xd246dd883f06061fac1e6885d07fa0f748cb4125824a075431f81c48daf21242b5884e8c7f006c0158f2102750716092811f048a008c3e5801b005604940ea813b011e07140469403004638bc32088e683ab008c8f387cb024a047c0ea824584ba0d920eac65b23ce008c2e2861111ce117c31f41c5824a047c01181c50452075409a881f22da4e5445641c5824a047c06380bd0056006c09d916f23ce07147e2865d046e16d4649929d10a507163f2820f100e02740e24125848a1f34011820f23ce04943f78f210fb61b5c8f387e11e8e170445547e18b821f8236bc8b30fd21b5c40547ef818e02f47e2823707aa02340478d428fb71f6c2b5857511951f6e455856f11651f363e68b07106a23123e8c5b50bb51f36122820f115a1f343f287d10dae201a3e8c7e5024e3e4494e882d082e214a3e6c2450452008c8b68cae8daf027409381c4848b091401186d70f97191c47146d7848a008c36b87cb118a15c42b788971086237a3e5c08d011e077c3f288f10b06237c82788c48daf023404781df0fca23ac43e88ac8c7f18fc44b42458dae023404781df00461fbc12287f10fb6023404781df1f8a1f2c04891530f9a34641cd87d1069e367c1ec842b0662200e13190d6848b1fbc7e2865b23ce008c75d8245116a454c40181270a864d9429e48038122200c41382b91a32212245ad1e700463d1c45d42458fde479c01188b5048a22e445d48b59f8a006c0168127107222d243ec12704891fbe43e87ee8fb7479c3ed856b0fc11fbe011808d011e077c8f387ef116a049c9ca8245117315ac46b48b58046190445c47ef804619043f7487d8046023404781df23ce1b4400d802d0b8a097445a8271119e21f43ed48cf811a023c12281271d4a49ec1d18417109122d601191e70fe222ec7f08f4711fe15942d785e290fb0dcc3f046d7811a023c0ef802310fa479c01186d7024e22d236bd1e700461b5c45ac64711691b5e48986d7119d244e2908cca91f7135c62a48f19d623caa2bfc57f0bc521f632387ea848b091475d80cb01920234047864f1e5e0d9412e85c50ce10916049808d011e091479348438b6a15fc66c48138046191c320880f0b8a204a41fc08d012226e241cc2710b891a86017802b0a69008e01186a127d5207e049808f0b51008e01180cb005e207c0d8482b86261c6240fc0cb005e008c8bc87c78d9246a2350c023019600bc35091790fda06c238fc3cb26591a8646d81250b8e23c2092c093011e049220fc69d0d4e18b213ac58d099904862548a8c80470484011827487cb414c78c43519d6e3f040dc8f30804746cc01180c7019602f406487c706a2006c016840507ca50dc1a4827105590f960118093005a023c1f2851b0b52455437c8dd087cb0d4401180c7019602f406487c7054610140498091011e0f947eb907d20f61664429887d07b620b21f2c3510046031c06580bd01921f1c15191a5011e101461780650126023404183e51fbe3f7474f8f7f1fb6141425480dd0ac20c4c38f88ae87cb46941a880c9018e10141518023019602f43e38093103e425c7ca90950b3215844624351a4a6107c06380c924a60244047930d07ca372a156c2a305560aa481b42798a0620aa13ac12105520aac15180c9017a006c048802d011e09d44348279055a204420b834904e240dc1bc9050855b0484154827510d209e406580c9018e008c05e87c7074623ec1a48db1107250da13cc08f275e33cc41f427582420aa493d4121819200b413a8279055a0484148865b106e46cc48d886906a21a8440d909a86a309d413c82ad024246cc48d865b106e00b406482911086502c1a8483b86a64cb241bc0cb0122023c40893ed0ced048613c91b30241105e048808f106d048613c80c9017a0244047841706920484434883786a60f1a090c121055a032448d802d052220dc844829d24f520de049808d0c363b5c84587d989d64232090c2ad082e09d405e80c90692246c32188a50cb600b4148802b00361a8441b87d902de048409d4837811a02441ea83031037097493d47d9855a246c3fa87d902ea13323ecc08d011e36d492089e88d430234047817102d6077c3fa89e90c36464c75e81b5091706e475c4417923e09e404793af1f8a21a440d82b90736206c00d8091005a09c49fa42ad84ea171412e82790be2067420b833104fa0ab220bc6cd0b8a09748e6891323620d4693d886884f309d413c80cb0192031c01180bd0f8e485441c86c90d4220fc434883706a23cda13cc7d904ea09e406480bd00360244016808f0692196ca21841f082e45fc16fc2710d4e183213cc2750fb20b7c048808f04f2107ca1b83c70832122c34e859b123509e613a87d905be032c0648db104f220ec338848b1c4509e6046808f233a166c8d4816f02ea077c6df827885bf0b7c32f8dd1819644926d8c83f12360e8c36282851b620d349b5943685bf032405e801b01020d2416f94429b63032406383fd005a0a5c41f888f10d2246c1ed93c893d33aac78d42df805a006c13880c9052e032c5fd93ed107e247c40d891b04c6198c16f4913811a024432f8912908738a430d8e0e907303240638091011e20e46e547d99a1609d2245c0c9019619c401682971cba186c42142798fde190c3ec427584f209d42454913879a0c02245c48b122618f448d883f0196) (ReplayFast.packedGroup 6 0x204e025803f1025210e1548ccc902722ac34a8693029204741a186ad009601d4100817907460d9c0f5884301fe1bd435888870bbe164c24a881300f236b463848b9a52219d2409c8ab0d2a1a4c0a4811d0096080437b86f527ca0d1424a88129157210c02586af254200c419e88ab0296058c1478cdd115b0a6c68148ab81fe1abc950804b108600940158abb110e00cc00e865d115633c46128c57007a22e424a88ad00f249b467448b989f21abc35686b108da339425788b5181922ae0258843004a00ac55d888709f21ab4358803f115622cc00b8079116b1ca438b93150b2522ce02580750066007435786b10cba22b423784c89157012c07f8843004a00ac55d88870cba31c44558721244622b43da8d80915b144c33a48ab8096225e00b9382910f03a40728cc502ea354a421c84300961abc9508cf50552369a442c1fb0536359c1bc8d1091071ab48c2484380960d141a185650dea0b442ed884290df03a45d1484380ea1ab4358856d092a210c35792a10d2a1a4c437811d02b621f666e885d186521be90881b303921d5c5ef8bef10bb212407348438aca1abc95086ad108621249e38cdc909f210c4248c570abe33a2424c6af0d5a2124a17856b04ce2e3a424c6af0d5a1ac42b3856f287d210e35780e7184a310c61085fd8baa4862025c345003a012c04083430d5e4a84012802b0d5a0cf432e86750bfa19b406c81491092213c42183a319ba0a74681484f803a020433a8149109219b401886f50d1a1a5437b86930c561b84427942510de0e4c0b5817127ca217443a8d9d18ea311c8c88561283921d6a15855b10c121be01886e1004a00ac1bc8ca71aae50ac4308c630ac2352a430c6ad0d622cd4a118b68909f052434686950d2605dc0b6839304120472424c1eb0c2a125407f8da1105a31e41b3813f0ea61e5c421862b1b0e13f4240847f0abe10c46d384c51af9210e34686950d26506c1ca820902d604722fec343067a012c018868d0d2a0a442fe882d02960e5463c816b02ee31244298da68bfb17f419e803105220d0c025868d0d2a1974424884f1086052c0bb8394908719741a2801d00962124421485d98d6361461d88538aba039a427c6ad0746352c30d8d02909319d401988448bfb197433a80330bfa211628981b08bfb012c35792a10bfa21140bb8cdc8bfb0d140258845003a020435784c502ee05846a48c631a9617f42b08b6a908b0d1400e804b1087020435786b1086e131a41fc83f0c32186c6c5483f9a2e185c684404b80962f4241cc56b161d012e35886af086e0d0c41b814b174a019c1b386af25422ec407f80310cba2f1c0258bd90cea07f409f874b09de2e741748bb9011208f43828431053a2f2c9488bb4906f1ab41d18bbe906b052408e48138d5e4a8441a803f102520d607480790e521c5c019801d0d5e1ac43b9921308de2fac2778cbc903f13ac0dd8cc0902700f461248119f4a36ac1814017802e204424a86af0d62119c6bc401786860b44409807500ca12cc24e84b51b4e361c4168367106a058c0b78175103e31246668101035a307c8ba8c1305d20bc46968cf9271e022411e80171b2d20d640984b51ab1204e408881317a120b6356943c904f00d4010904c903f2e9425a8c789027204424a83450102014c6bc88111b4212c46ce81771aa5204640884ad095612bc6d38bd902ee35623c3c0590f0d204624a86af0d62119c6be84bb096e2f1c6bd81771a91203e35786b108cd202e6008d71271e13ac6ba48079a6e48943ffc01308f91fc63f8906521220a6c71e47f18fe20a8c14e8e008fe340e41548e108fdf0f1c10483c08fd7088c2f047e5a56a4e623f0d0071be237e23ead001054637b23e6c2a9053a37ba396c3dd07c2283a31ac11903510ab631a872d055a36ca3e5c3e127b11cb631a82a705520a7470746678d7e199a36bc3370cf918fe082872f0e561cc491681090e1a1c048b0818c8b93128c24b8e52866f03e416fc05301010716256913c831733f42334125803e00d42364023805a006c05e80c900461b440e2865b0c7e0b7c09282d10692062c19b829110c220dc13883a31f950cde09281c505a2006c016883883170b7c09282d1038a18fc00d802d031620e4443418ba7f2049601181c50c7e0b7c325812503160cdc422886124d6117c36b8cae866f03240638417080a50da0c5c01b005a09c44094125838a18fc09289170313206c2e24125874a0b7c06480c708060494011864b05be18fc0e286b50b921f2c0c381890ffe1f541ea915b0b7e220a0c4c023024a071431f82df0c96061c0c483370316024c04183dd081a4f9c1b982a106663b0c2cc8fad21ce425c1bf91a4866f1f341ee840d27ce32bc2e383370ba215ec39682148f974c943e587cd910e21bc95c88748f97024c04783dd07621c243278ff285bf3f140e2865b05be025c1cd863f0036024401682710b8a204c48b886104c6242a16fc01b005a0b7c38f463f8c82008a0e2c0230c8e07120eac5b704521dba0e2c01b012200b413b890f038a3f14407826303aa217404b82b90736411a0eacfc5101e1c7c1a592ac838b02440478885038a075442e84171022203c1fec3d912f1075600d802d04ee023404883dd12f2203c8da82fa838b2214011801b005a09dc09286d10192031c05e808d0122023c14783a32136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6c614475f9ec648440f58205183a051461a85c38e9610ce925877481470794356834302b605d41d1836701360ba40c6803f00ca0d14168885d1a5231d4044823d0202221409f874b24961c140518f632422081464f87751acd028e21786af0d62028c2378d7b086210cc6c2938f1b2514e600f921283cb06341548d588137063401f83450686005c0f280e900f21c84911809b17f21ab41d185c306ce2f7c29c817502c62fac0d68be28a73170c5ef86f5181e039c42485e304521ab41d1836702b614e45f1870117cd170e35683a306ce1bd40b7815502ce303c5f185e30f062faa04dc1e5002e012c168875709de13ac2e18343068a005c168875703660794074818d007e01e427787212446012c37a86ad0d620e8c1b3875f013604ec0b7815502ce01742f18cbd1af631a43c1c8490d2707bc0a2409b802e0b443ab81b303ca13ac277804b0dea1ac43498c39013630fa3afc1b30dea1ac434981bb03721d7c40f809b19791d7e0ba8539193e039ca1288488a7314e490845c383661bd435886931a92353c04dc43d0135079600b865d0dee063412e830300961ac41a2833d06860b442e1875f03ca04ec010805d0f061bd435886930136203a3c1c2a91825079601f86f50dee1ab40d981e50eae2fac07280790e421c9c911870d0f062ff40f8821517f217341d1816f02aa0d9c6078be3109205123c1c209077a100a3afc16902ce05443c1875f03661d5c60547838d1a1a541c9923511591d7e37a82050bb608da2e1cc43002e0d141a182d118161d5c0d981bb0372331464d92111aa614e637a81750bb506360c687830a7212bc40545398f06063429c82e5104e1d7c35786b111ae03a40328c0109d2303460387210e521c5c459920517ea022460b938f0a020c54601851d0e7610c42e1847c91671444270475f8f06063429c82e5104e012c37a86b10d260b4446f84eb09de1d7c6ba4783831a14e417288270d5e1ac446b8017031a302c0c6853905ca209c02582d10f06203e6c784ed1af11e0e37a86b10d261d7e04d81b30ead026e27084e501aa026c0d485a68a7333c40c68bef0076005c06e834300f21ca438b82d10eae06cc29c86af0d620d1427584ef19da339421e875f08de33a402e84fd184a14740dc85cd2422320a3afc18d17de00ec40784bf19ea136627f81d38b9e21ba0c6c2f1119e13640c68495095e1e1c672418d89b2233c3c182f105d2335c0448539068a0cf432e875f036607240e98c83184a00f40818073011a019433a851300f2313454e8ca70e4207ac62b8ce109fe488c084873b031a0f8c09f475f89b2233c178875f00b233949c788ca8ebf0d1490944d9919e1e0c178853900ea012c358834519d2128c67c84d909921d7c4598c2511c7015409d48b38d5e1ac4a0f8647245d1d7e1788ce9067a14e43c188cf09fa0ba466b80650d2a06cc0e481d319060f1c6128103178a1d7a26cc4a305e222cc6768c37036607240e98c83184a040c01e859903f21362459c0590d5e1ac445948cf85e233c23c1c2f101d233c23afc8c719c114e619e83430a72039406e8ca912922faa29cc7830ebe125440582f119ca33c43c38538901712544078d790946202a3afc7830d5e1ac419e83430ebe33c46bc894905ca017c413846e8ebf1e0c02586b105a21d7c46788e3197a30043ab81b303764a1461c48e385ca209c46fc6af0d62235e02f846e919f1ac46548ce517de1d5c0d981bb184a231602e813a8ebf1e0c35786b105e2339402c875f116710f4237475f8f060bc467280591952012c3588ced116601e4002803d184a04ec0e681b3190607b444b875f102716640c74783867a0d0c020878310260bc467884af00f2231439448cb89d233b2462c2f1112e33c245ac61b19a5204e1a1833d0f0601044098c0b095e01e4459c729112f1c5c3b9481380960b4440984af093a36049c784ed1b1d204e40984ef19e1204e3588757036606ec94284ef18851e0e6548cc5129213bc5f5446d983630645f1410b8d5e1bdc1a2865d1576309c046917a80971abc356834506860074950804b1026042c086846d0746059c09683670f06315c6418ca90e0203948ba8727002e4b749098bee8f071abc3588437009611b4409812d02ce00741a288970f060aa46be489781ca03749098bea8f070d0c356846d07460d9c409810d0216012c44b878291570aa463c48978552225a3c1c3430d5a11b41d18367102605bc086810b0096327c00b8c750f064e0a44bc4b327061c84911878b98f21c04651446d9026012c00e834508da039406e8cb50f162fe2236c8130216012c1a183450d5e4a8466e803f115600940158abb118a13e403a8033003a1ab435881811aa622cc2368d49112e12bc45a48c589f204b40b482371aae17344378d5291570354409810b18c6043464786af254233740258025005600c437a8693067a22ac65385a7196a03944658d49112e2314390823b2446340c38083670dc1232e35786b1086d2316025802500560cf4018881302161abc9508cdd021a323c4558ca7196a03946318087007e019407f88970e42488c38187b50866352c8c18d4e91571a3434a8393051e22b2409c04b00ea1abc95080ff0d2a1ab43498343115607ac0a4811d040205e41d183671026309462b8ca9007a04fc07288bba2ea1c9c443c01700f1) (q (ReplayFast.packedGroup 6 0x5c0008047175a012c0b3817502b62e845ea88531749012e00b8bbf008f011c000804b02e205dc0af8c211992214c629404b800232d402581731aad012e0238c33000232d407381590aba318a023c00102d6059465a4001802e012c35686b1068a0d0c0008367074620dc023804f02a6020409d816d18c612540d9888303de354c07685d511121da438b85c30a3a352c27d938f1a9d011e1a186ad00020d9c1d18c3305a2011c5fc8c190e621c340dd8017106e083c37a86af1aa6042c63181611106178c43e888903d632ea085cc190e621c340dd80430d5a0e8c35881ef17e222242e688830b2613140c6404786861ab40008367074630cc00b8837041e1bd41a282f10e72013466e876f10ba220c0b0823c8003083c00b834305a200040ec8047106e2f445d280ed03de042c0bc8ba106f2307c0808bc3173a0ba45dc84ff0ebd042e346869503b20d0c00b8047106e05540b78393174a2f44000804b0dee19740f288110516042c02d83ee821700041a18017008e20dc32e86f710220a2c038810a83cb07bc07686b111c607340d98ba90e0248b43b285d30429011e0aa816d000207940aa817703b21bdc32e83df246a1b846318cdd18660c0c68e823900ce04040d680470e7202243a584c3098a1c146a584311a910f7e00081e502aa05dc0ec80710d1a1a5437b8345067a19741c9823d003e0134148810b860619d4336819707f6042a11ec177041e1bd4040876f0986131466e8d59047a174c6a9423d8d5e318c6a58d490ac20f7a0f2c051014507660aa801702c207620aac20f0dea178c0f28155000208f40a98d57288201f4051887c847b079410786f50bc6355ca158c63047a35620aac20f02aa06020f2c001041e005c37a86af0d5a0d0c1d1837f03ca2f540bd8c311762178c5e888490bf907960b5800106861ab41d1837f08da311c10781e488db05ac356834300020e8c1bf820f05a211b463a8777035a1ce43a984950e2e1dcc6ce446d82d60d0c35683a306fe079632e86f50d5a1ac42f1856d00fa028c4278a270ce9028e3578aa08003005c0008bb501463444681816b02be30a44298c5a814705dc6814001802e0004051815503b3058c5df415580de0d0c00b8837029a042c27c820f0d5a1ac41688bd5287215b424a8bd101da175428e8bbf0f3a05549288ba1183221745ce82f11761028e000815302be30cc10780010686054c0b0943902be0cf46ab820f0dea1bdc168885d19ba252417281e917f2347406f81bb1832010c0ec896d0e5e49c43be863d1e39000616880a30f1600040f2817718c6307c0b68177186507960bb8bf880031e2c0f280a300960d0c168880b00021dd42368c0318d6307c61d446d81da170c3cf879d245a4944236880f83de157c0a240018d6205ac027813b03662fe46318d4b1aa607bc2ea800117e1202e346869511061ddc0b583948f17079405180170d1a1a541a182d1106e2e945e58b9d072a07bc06f8c1f174205bc5ea855f028a1d4c38b8bd10b8713f42ea849f0a390796051820f002e1bd416881e50b862e945ce8c1f174205bc5ea85e317a217545ea823d17b1170e34a868d06861ab405181e507460e640b581770b851e0e010848c8b870b443bb820f0dea1bdc0f486ad0d62178c3ba85d50b862f8c60d81bb01ce25ac2b5898c8b871754076820f0dea178c039865d0cea144c08582090b851dde6078c75183e311a3bacc0b1886307c63845c3841e170c0808ec10f6d170e624823d8aba21820f2c0170d1a1a541a2834305a20e5441b8bf918c6307c619804f010213046a9818d89de3522051c20f0d1a1a541a182f103ca063434a868d0d5a0d0c32e83a3073219d400b82f1047a01cc289810b0412028c0b593e105fd08f65d88c570e72130c0b58cf510a630920f2c2f105d2083c00b86f50686079411e829d176233a439c81770ede21d467a423d97b234b463c8da11b0e05ac044831103de03b427e809b189107963468695031b0e54416829d19b9028e14e8bd88137040438c4017814603940f283430d5a0e8c11e837b06f20d9c04d818d0096005c9c1872124460a6c3588c5b035a1c046148c87039a238a051c1e506861ab41d1823d06f2028c0c6829b195908f6051818d1086079411e81630b8622ac0c645c3831a079411e816f0b860aa462445c381ca06341a186ad03ca0e8c1b3803f117606b211ec09b05d2063411e82a91a5908f604d80750d5a0d0c0f280a3031a0e8c405878302f61ac402588e3039a0d9c168823d0b8603943ba45c39972314c2e18c7e8eeb1ab41a181e5031a0e8c40587830eea0aa46b54775831a08f404d80750d5a0d0c0f280a302f61ac402588e3039a0e8c1b382d10eea31d464f85c38b861c023bac18d047a026c03a80a302f61ac402588e3039a00fc168878b189e1dd43bb8725110d1e2e0f8809b00ea1ab41a181e5014605ec358804b11c607340d983a306ce0634407900f0eca0aa4916878a901f07c40c683430d5a07941d18367007e173442488bb02891e0e0aa837f0f05202e05183430d5a07941d1818d00ea1bd408f817b06fe202c2f1885c90170a6c68840a383ca1bd40ba85db01451d7e044882a81470794356834302b605d40b383a306ce026c174818d068a0b440518c47185a306c424823d0ebe06cc0e48c1d14fa0ea461a83790f07) (ReplayFast.packedGroup 6 0x3a2c2888e830a263a0421a80251d0a0c4473b830b1cf20c5c73e80b9016e02d407f8033003a00ac1d2835b077a0ed47378d6d0eb248fc91b8e7304761c2c01f8daf10fa1cc25c6c1f30a192b9e366828b0c5d29de2808e848e5f0c4c73b400983f6019c39e800914ee1c843929205244604fc0058013112e3a2c5138e8109fa1c4445686150e5d29de39e88f180f212ec744400983f6019c39e80030012001401f813f1ce61d4c9168dab0f2e18543888e810c563a2c44bc5010636490a430c47f247e1e7c3b9485d892a1dca3bac51300220c8c3ba88ca8eef039403c4483a44a11f2128c011060e0c3c4658e78802323c46d78011092a3a140608e7b02ee3a1c16f84ab1cfd080e26184dc80233a1400884831d0213ec42e40119d0a07ac1018e71002239f410582091cda34f41288e870aba050444b875284a323c43bb40119d0a1cf453b88f11b5e00441018e7104a239d403481eb062e1432008ce850e7a120c74082511cea03540458087016a3a0c7378443040e08247368e7d002215748bc84c31d0d080e742873d04a239d40f58203040208144308e6c8e7b03a4076873c94ef18542418e8111e236bc53b84c11cfe120c74091fd008d29de2418e8101aa12424f0cd5d1d05120e74282511cea01a40f584831cda082c10382031cfa39bc7388317010e03b44f08daf094614324f0c4831cda27840b08a769357125c4d54a779d0a120c73682031ce2174c74385e1093e156c58649e19d0a120c73682071cde021c0f582511cea01a41018e7101da082c73e8317092a1432241c5610905218673e8e6f1a7a0c5c1b58a768edb1e7c28e44839d0a1db473884fd01da1d3c6d784830f151db674284fd04a239d440f8201040a36bc7378e7d01d215843b644839d0a13f41288e750abe120c738881f040208146d78e6f1cfa03a43b644839d0a03b44f082511cea203c2418860951b1c146d748f19d1209441518e7490c30dac73e482b8df219f239ece71103e36ba241c1eb041608247368d3d0e790aae4158e7c84a309447368705055509461288483055521263a987970901094691a8e770112034c1478035003e0a5403380c10556207c0408e71092a2184315884904a23a2c7438e851cfa0c5428080ed0baa2b9c89d486181a60a3c00f80c10556020424a881f1ce248d473b8089052a18540f58e811cf605dc743855f1d0a03b427e8481100e1e4c18991751cfa05041048d3c89072184060828b06ce04f440f8e711d12120c73c82a71cf639cc028892d04ee05dc2f88e87259a13044784861903e39c406080d31b320a4414a8e7306ce3a241538e7b1cf205dc1cd83491d0e2184478ce8114e23a12155ce891b5e07ac0698be117be0aa41558e731cf639e495d837f06f20ddc1b383811cda39f44788e71040236347378d3d05ca1c0473b874b075248346b681930e0e3a0c2ca8b8d1d1529ee2b0848094ef021c38c48f19b5e29ec74582a91ce629dc4788e8094f71c1c73e4a7781a618ac6cc48f181ca1584284874f1d0921d61b3828e90bb4e3c74142518c5609447448daf049229da128c249065600d4016801f103e02041288e811092121c7448baf02fa21d45d5885c84a3007c040849504a239dc7458315051600c430a850b11e2120453d8a791cd929ee40f8e7103de48940768e8491e300c453c88f08eef1ddc6d74a798416053a53bc2a91ce522e60fd88ac890739b440f8e71121e03e418f8367052218542418081092a22e40be92f5098639fc7428e81086213f423f879322ea15840a248b981f20c7c1b3839b02ee36ec743881f1ce23a1453888b91d0129c6076880f13c3170c38b87528907207c7388e8900a2014c24189e11cfe39ec74284ad02ee01f474385d50bc22c82509c0fb1539282603883870d56110408b852d0a6926e621a847e92db102c10c491b865a245e3838e8a802307ec033836b1226490c931927100220a22489c00b001a47aa487c1ef03e239b41c48e7c92173a2406280c1018602f447f8daf1196214a47fc2a91d1123c62b08e6c8a1b13fc28648eb9b5e239e1558e8891bf0ef495e48cf9cf6488473948cb80da03e406c48bb83e20c3439d48ad81120c4c92148ab9cea221e1518e88910b110469a48838f361dca43ec49f0f151cc623f861b1d1110ce128824905f63a1427e806b05a2207c73880ed10fa0f4418186f903d210cc20c8e7a8867094473b808904a608e40188e7d07821cc418981a925fe10cc737487d84a2092417d80f91d0a007c0408495063e39dc0448dbb06060f3420187731cfa1c5c189913a90eb094412482fb1cf605c4430841919bd2186128824905f603e418f8dbb144e2f4c181485d9ce6214e1538e78909f03e473c82a71d1121262618843a2f20314040483781de1472398c1f103f61cc2416c37f1cf50afe18a82be90570de473d482789820b7a40fc1711cf5202e1508e888fdf1e7c91f855b09011e2e743877782ee39ea3bac0231d111cc673681591ce11cbe7d28e768e0b057c73d45fd8aa2321442f446da6362bda1f7c3df14460f9c53c43df87c20f74508423d94f60f841ee8a1283cb07941ee872d07c228220f2ca710aea076651083e714ed06366788ce509de2fba0aac3cd0fdd042e569812712b1039e0dd8756809735747b34047802e3dc42768e84802f13bc2748e828003))) (q (ReplayFast.packedGroup 6 0x174c6fc4731a4364292397c5910d96165a382c65d277d19fe1ea81e28c3b08cc5f945efa4fa0f02286c65d0cf9130e0498071065a4c72241cb5d0b822de223fc3cb084d11d634d86a907250c6603883188893117c2a986a524bd111e168809888671974a004429879e1bac3588bcc876b1a9c34c839084ab13fc12a438d865e35a21c4c3d308510dfe10492ec864b03b45d9431d849236ac13985ef24d5094602c91ec8023039423a4009802236bc45582511cf200240088daf25d223fc73942bf81860a3a004c2bf1cea00446d78e8500120e2218cc2491109002600880091b5d0afe00883b4855715bc2ba8ac6852f125426e425583fe1cea128c01111d502de32782be807f0c749184025a46a4ba4181401784aa0a42008c01100da3a2401180171d160944012803f1cf20c8c33680d8807f3a1401282510c2a00fc74080171d163a24011806d002213f42508297065a036428880b71d061e7c21a8766804b094400b8e8b1d12008c036802517c22f7c06180f91cf23a141558e750c520a9c7398e7b00a24aec1248377006e087c442844913c10aae74480c50186008c1554251807e3a0474482511cea186c00b8e8b0046207c7388011052e39e418c8e851d0613f4250843510c10a5e4058e7484a300fc74080171d163a24011881f1ce201b4008832d23d23e949de8d99121e39dc00f8e73109e036404084950866207c7388e850ba61cf427c8089007e3a04035851d0a1a1e84184870d1cf208642048754807f094400b8e8b007e144c03f849084a33a2400b8e8b0eea39e4315873083e30144980403f802e3a2c3ba8e790a263a24011806d002203641968730802f3a24011806d004a07c430c86171cea3a0474280171ce60144124803f006d005e4278e8903e2185430b8e811d0a186473a8023002209442608e7f002e143c99e885284a30204692878283e33a143c581f11d023a24250873d0a16207c73887ef0b8507c60f880c50a1e3a1474182510cc23a144ca881f1ce2174c14b867f0cba196c4fa8b8b04ca0b8a14bd1a70bbd094624382df1ab907c6744802300da00940f88e7905420a9c73a8e7300a2092401b843b088e4b320f8ce890046094440f8e7100da004407c8c2711964cf473b83211cea022411f87051cfa01a473681f106d63a14144873d24e2225a007c4fd03de127c2af8297001e201a14bc49f052d0c66288832311950a5e0f7855f090502de40f8e7109fa21f42e98836807f10ec22189e0801339ec1b3837f06f239b40048e7c804b009474085090062130c73a8325065621d42618e75064a02dc73681fd004a3a042b083191cde00fc07f829724c6022446f8e76864b0a5c73e80251d0203fc05b8e6d08fe1ecc91684c31cea07f42b08067007e498c4568e77064a0e3448b447f898639d41b3803108fd130e05b8e6d09860dac3978e7c8987009474084c31d16187405b8e6d03fa158401f80ff052e244c931472f901639e40128e81063239bc05b8e6d007e03fc1b38e7b0832348473b8089052e07f42b08d368987202c73c80b71cda07f40128e810ac200fc07f8323052e34dc1c6c3191cde00cc0188089011639dc7418511059e069c2734319816e39b404380251d0200fc14b8e8509fa4f8a012c3191cea00941da4319804a36bc18c836700621b841c4402586320d9c05b8e6d006200942618e7c804b1cbc1c6802500560044243807f1d120364190832b1cf21cc61508e748e5f00cc00e88428e1703148bc44c386d639d423fc91b051d0e3601981b1016e39b401f80ff09f2143c7418e8503fa022c39e8d371d0a1cf405b8e6d00ce13e40fe803f0a1e3a0c045873b0e4200cc2ae848f1d0e12fc2618e7f181a36ba18cc319016e39b427c81fd1d0a1cf407f803f0a1e3a0c0458718863300cc8bc838d1b5e11fc73a83190713239c73c431980620e2418f831888ff0e341dac8871b5d0e361c687530e2e207c738885d1d090e3605b8e6d03fa02dc73680ff027d0e2605b8e6d01fe0e24191831f06420c747458e751cfa39dc74486190efa1dc43a88bdc871302dc736803f01fe0094015801101b2232c06d80fb1d0a36bc73881ef027e1c648ba80030e4e23c218cca771d1618ac14840b7816e0e2473c831f06310e2638288ea8327064c18dc59509cd02de05b83199cea221c54642ab80220a841518e79119636ba14bc73d1d0908ee1679207059102de4168031051d00fe01f830700620a3c01f80b71d160c6c1554147871a051a05bc03f060e03fc01880b70a2614447428e811d0608ec14b836706320e2473685610f660e368bb88ae871300c401f830704760a5c5f08bdf0226045c1c683891cfa483c3974319894621f46d7423b816e144c74085111d0610d4742803f017203fc019801d004a00ac5f08bdf0c2a3a24250847f0f1e483411d83a506b635b410f811b1cdd08ee05b86150a223a0c2898e81007e0c1c07f803100220b3c73b83131cfa101c6458367184639b205bc03f060e009401580310022036405b82cf1cee0c4c73e890b119d02de0158307004a00fc019801d00622f845ef835b016e0a4410fc625043d02de01983a5007e0c1c07f81170a66046c73684e71cde3a0c33886150c5633ac740403f860e00940158031002239d418583111cf239dc01f8abb059100fe73a83111cee0c1c01882cf0632) (q (ReplayFast.packedGroup 6 0x203e7bd8f6f09fa203c195c55f109104f624a84c1098a1f546248367041e04f405c824900a20cac6cc8615143a09dc0be845b244219b42708c3b1ef629c47b74c3b81da07bc08081ad22ee30ea61fc511268530ee61d90b7222e44e427d875e987713f46354a1d8d9a02e426284c100a2489c61d862d0df21a942fb855108dd0cae26084c50faa31241b380ed03de083c09e80b900a201b406b8307065a0cac18f93dd189e30fc38c8a1d0202451c8a090c12246140c3af4c4981da07bc0338249246a4ba414791cf01860c1c1968c4f143a4504860912309fa0224205871d05a20b545ed8f10943b03b40f780670baa003c85b911722860224205850123ea4a923eac1ef0172131426082491eee452489f81010abe1f5491a92e9051e42fc86e8307065a02240758d370a16452a3eac495098244fc26291490abe02e47bb93b10ea61e5c45791451b46083c09e805100da1c6612491ed06ae028c13b817d0c0e0e0435585330c6d02e605c816b221102e605c810d01fe312463181ef18b60d9c26284c1092a04fc91687650e3245047fc85d511121f540d98f0301e229d238cc0ff03de0d9c09f87530f2e03b4086835700a2092427e87190c2a12042af8da902211c667d28fe5143902e60368249149e318c62d836718921314260849500a2311c04780c91b32185405c913f228a140c63840b98172020c047816b18c6316c1b38c49098a1304076871921fd02e60648d990c2a02340478c6318b60d9c62484c50982125405c8c7118d244fa638cc6b0f2645d440787011ffd31ae24089b90abe451a634cf0309d644e238cc1ef09fa003c38c81051ffd313e62790d282230444695827698c7054c0b58fa898b70924629d2e9051e0cb433d4c4fa1ba003c8704c4982ca05ac80f4c479d2a09da61dcc3b1541310e2af8146987f3d847bd8f771ede3d54186800e954301445504c3ba44e130479a4c39a50a23142d64415873e1b2c20a46138c2607d40f781fb1f91184e30981ed03ee3e2a309cf831ef917be0938364879317bc1e4427b8c2609ec1c84c3580e200dc148828f0a6634aa10fc511277a1d74299821e8f0b021c3c24c338aba29da31ac209077618d2618ca3114be11e45244c2f87960f02616c5a3176930ae89a90b30c9e44aa614c1f303fa3e3a60ecc1d2062173c82542bf857e0202610c06d009e420a60ec5d12095306e9e28f80982f1be466a4c0f811202147724bd58cbe2f546e98e94980f156c2ae8faa98031a74353862e97fb1bec2e28bf585de19f2091c6fd07aa25f45fa8973079a252c5fe8993180e30044cb86c30a420d3c0914c0d8dfa336a603c5650ace176c4c64c0187aa2ff44c983cd07aa252c37d881b1c5d2ff61ea897d17ea25cc29083cd12960d3c5fe8c0097eb0f541e6894b17ea301c605c9850b8e25f2603d3612539300e0c2884a98031afc3454bfd87aa17a44cc4bf986ae21525fac3d517d74eec4c64be788aa14ea5f1c0f7125925364a8857512992f868ae840297bf0cbc2014bd597aa182a09dc033004204ea5eec6470c962afa5eacca504de1842523cdd3148d2f4636883a2925f01cc266886a856b0ad41ee892e979f4624462492f87ce24ba1cac6a707292f363538357148d2f2e0da93e6822b045453c4bc78d4e1a7435186a91b362f3a521c12f026e00da414c14b14851f560f68828808301043ea4a7b8a1229ea007c0ed001d170e07685c28b9312842e4436d8dd60db25e1c08918552e960188ba486d31bac1b4400783ee001a14fc29f1aed239e2c388e68ee31a443b8472f873e1cba4d5c4fd13552efe0469344849f093c96a4bb981ba4b72463c321118d23062ad88c0937700bc4dd4ba18cba2e825dac5b119391dd60e38774976702147504207840e47825d6c3cf25052eae1ab93d0975319743294ba5803a45ca1b4c6f106d1175e2db85d6974704349cf49bb803626ea5d0c3d128192c2e58585c1162d2e767b4940e97030f2c7674b7981e630da5aec0f3254d2a3602d91aa9053037c4144a7783ea4dba50ec29305220d9c183871893eb016421e846a93c308246a849b58d364a2a4cac65b0cda121c878491ba4e643ea3b8c6990d4e1a7c3b8491786560a52489c5892339243e32e941282471a2c29d85e50245242e3628dde91ff0a446d585f50c1923c61a38d0a91d71b2499f92151c5e0cb495d40a180fe028407e47a3899e1e8c26648cd8a5623323f7c3d30fdd239e09b84610aa523962c18c8491bf16dca1648cf8d5e493a389c65d22f919ae389866a91571ac447248978c860a1484f41bf824e06fa443c3cf108d2216620928490fb0d745e44875879e067c6e4439587260e54195801690c30f9c4da485d84ce50cc30043b5876a18ba429c5b903d2077c1e7852e871346641c4484f898a119a3a7c4fd0e9d210e0f78214905b1a9c1ab83551d2a497a40fc5a5035d202e04a82d50ff11fbe1cd9162872f0e6c1e583f1072e109a0f8c2e503e11f5625987cd90fe49a43bb4279811609e23d9c0bd018e08da3c5ca0b27da0f02219c3d108651e0e08681aa8eeb043410081aa8ee32f242474767a47628723acc5110eb91d4613383648e7b19747cc444b8896139239dd36d17011cc6398873b0faa174c704473b8f9a0aa414e85d31c311cc639890050ba641d2398c7310e760a6c2e9900c8e77) (ReplayFast.packedGroup 6 0x1440368dab25d20c7c0f8831d05e6091c30a8277244e0b445e6845b1d2a139c1e380ff02963edc7c28fb31f363a6428181b913721e3c9069251142a30647d788c71f19027e077806d00a2092426080b9004604f426284950202027c974831f063a0bcc1b38277244e2f3422d84e7072605c4309902f204e310c815409f8c2a04f426284c1092a0144036814702e23bd41249107013e157c87d409f8162027c0dc8fee816329dca148ff4813f010c3a5875324a21e5c13882d1013e02c4070848121a1051e7e78cc7205e409c8108ec7202a06e42af80e1061a001c6c190110a0648d438c902a81df01b402884c1027a18542628495041e184c07782011d5e087c0d6828103c2084c0f68147207a3bec866874b066a0902140c101092a0924974831f063a0bcc1b3827705a2116c9138c1f09ce3c046218f04843f04f4757820f098a1304028806d028a3e146398fb31d323ebc97481f1020601ac06f87191f362f142818fb6840301fc17c82470cf906b610786130eca06b49168313281d078605880eb21a2157c42493b0828f040402884c5027a03bc10786130c2a130424a840b03da3f9c86881e114fa087c1ed814721a906b608087650ec648b490681ad27620d9c7fb9235142a42d2077c20f0c2644747dd8ffb020206d40778f0d048e436c20580eb04261d943b1922d241a06b450a8367246a42f2077c1b50492037c02180ef0c7e027c20582d1063a436a0f6c3130abe102c868414584923e147cf8e991f1a07b4077840b1f5e050e9108fa6827b125405c8143027a3c542608f6b098a3dd42af8145188a0144051824900da080491a92e9051e473c7a78f53060e0cb47af80891ef207ec285880701d63d040b88f5a840309dc303880e828b092494b93ef277a0d9c7af8f7903f6185c28588490289050e124806d0172008c02882771d2a046408d860702864a1c09e84c509821254051807f050205c45ae82d506ce080414880d718ca3e9c88390fb0abe51143a98797115e440a189cfaf0abe444a100c20116ba1b34913880f0726130c40e920885ab092402882770c1248d497487bb06010a061248cc702fa1aac1c08c5282874a1c107813d0172008c262805100da316c0a183d90146092413b817d0c0e18245e68e950702046c35586e90c6e02a20a1cc5b06ce083c09e814305020b447d790cd183e0bc477d414398b60d9c107813d098a130424a83310286087c1408faf2226447488c810103de310a0a1c20f02864484140d22125e9050e19880b900461314260824900da0c3c55092271d2a3e949f780ff028507867cf90db21a2437c9d8855f0ebd050e7d790cd22264484858911d03de03ac28580890abe34da09ec0b900460924028806d03c102e609e80b902863ef20f0c113188d050e0af910881df06d402181e1050102e6028824904ee1f5419692bb04924ef431286290f3a1c0409e8051014601b422d86090172024497b8bcd186a28247dc84eb1d360bac6b040b984921f549de86150f3a1c0424a84c1017204f40a184fd102a023c04683131e2e3ee47d08f9d1f0e3a6c4dc80ef00860b540dc85170f1d0c4e12493bd0c2a05649e0815f215e22e480b90d9219e03b41898830917303bc184910510630234041808f09fa01ac4dc923f248613ac77e81f71d65205622d87d5065a4aec12493bd0c4a1e7438084c1027a050c02880a300da3a5440a93c1022e02a49ed4815a77a189430a84fd00d6125463d8fb91f423e74407808b137203bc1848f87247e07e492147d58f3a19ea380c249043e1c0414780d718c91c0621e8249143a1c0210fc43d00a201b412491ed0126028c19692bb24664f1410f479d849201440368dab25d20c7c18e8277143a0bcc22d879d09cf30fc273479d827a1e7418e82f10faa056474d84eb1f711f5676584eb20591e7697480b900a2092413b845b063a0b446d58a1d0c2a0bc424a84c1027a050c27e866d09c21dcc24a879f0f3a48fc92889b91ee6306478441439f6a057c87f413d817213142608495049204f40a1923525d20a3c8e79297065a1f54814817121fd1f5630a8067102a13f441888b90abe120491f8a7b1ea23d543ea8f6094f750a4812817121d922e68198171221920c627e8753245a1e5c45c855f090120567bb9149223e452c2af88308ebf142c424414381721314260849500a2028c124806d06ce050c7bb9149227e368c2af944504ee1d4c22d86090f2e22bc8a2809323da2f3410f92270e032054148414386ce13142608495049201440368701128a3e9414893ef277a032406b827708b63a5427080ff0286450c86990b7222e140407781fb0ebd050e53d8143027e157c0fd912294f713f40338753245a1e5c45c855f115e42ec86c87d5223522e603390e12182448c3eac0ef11711c0624a86150faa1c043a9879714f51c0650e862506ce02e4262805101460924036870104ee2e74a22855f1b52203c7ff4b9d9896203c79647d5943a189414680b9098a130402880a3049201b46c48f6f04ee116c304880f1ff2139c0fa913909f645042ae87d489cf024c28884e7179a30d23ead1410faa44e2407c45b011e3a5408d93da8fab16642e78b9c827b02e426284c1092a07bc3ea8c4906ce04f47d28615101e06b43a9922d0f2e1d9461d9141111206cc0dd8f0305d6492261dc61514f5)))) (q (q (ReplayFast.packedGroup 6 0x2aa00cc0190359084e00c82128223006408840b9803202e209fc019027d203e00c8a8c900f0064521480180322f523ebc01917011f5600c8c1a8f3b0064414478f8032291a3bdc01917991d8e00c89e08ebf00644164753803238b21c4c0190711094600c82508e330064527438d80320e32385c01921311c0600c93da8d77006465246a3803245aa340c01920450cee00c833a8cf3006433c467f80322eb231fc01926810fce00c83f28c5300649bf45c980324f121adc01906b516f600c8ece8aff006474a45718032309a2b1c019194d155e00c8aba8a7f006462645358032466206cc01901b100de00c80368a5b0064296453388e20962298c2690bdd145e2b3853a8a174c6478b45038a761a0436c44e78bce4eb224dd2f91641120635488f888ef0f3c81f43699612115c596406d8ade2a0a031c0191fa632fc16280b88033006403183a100c601b423b422d846a109a031c06326e60da4031822c86d311dc2da914d00310ab60938c6c84eb37cc2e98e3880db163c036406f88e24962036c01900de01b411a818081a316c467140cf9e86160434d927e819b0f3c94d40bf89fa11f2039c65f282501c61ea82fc80330064031c07300da09d423b4019819a00641cf937300e2018c133889d04c6200432f825d1c5e02fa038c0cd00320e7c9b9806300e202fe491889e80e3018c3669217113a22843238f1c80330da403180d11146033c05f807100da006424082ad1b76126c133889d05aa2a1224dc06306d233cc412448180c62094208c25d19e50f962c3885319090da6066807300da0e8c2c884cc81a32f44066c477019a1634068431383e60852068c0cd00e601b426640cd819a158c08f83e526e601bc03680d125de06042b2939481a30da4066831301a2158c031807300de04d43eb889304223e242b0901a862701bc03685830301033606683e526e608b60318893082208b2066c49b089e018c240882509860c4c2c180d11126033429585bd1129120624d844f00e201bc4da80cd0b06234a066c0cd017e120224dc3690936139c0378071071e0f64107840f06d1139e037806d0ac6060427392ef0b06152c09a80d1203208443eb44e78aca047c03188930a4214fa24dc49b00c62094037806d02fe130e08f8f9089370f949b98063104a1aec9714481a08608da208c4110aee15c44534411912615ac44843e580e201bc1f289b5104227f495f43e58822033c066840506d201cc0388063104a0f841f2859b0d924f2444f44118dce11da1f2c07100de50520a1c1431f610e062da857e86d321ac23b858d00da24ba1a8c6b10062366c29581aa86571aac1df9346846308c42164307860e399c481913e863b1a9c34e86a30d5218cc3bd841e862701b46dc4307a4ce172472d42f98b72155a179c6990d36161465942d58cb6162467b42bf8b0e1122140c5f504921832123c9d313c615ac4eb4011a1fe142487f901f22123ea40088e3c8483013c040420184020f9211dc23b037206dc7a0423b801206d476342258df210446dd421f8de619d2109c08f260908061a881bb036a3a720f6d0311e1e307c7bb41e78b5e16d429a41e18982471a058c2d31da1028e21d84c10e15027e0288249013e020406180c51b32028c3e180b0838b126c0e240efa266450424b9148814701b402882490146027c15f8081017a030c6cc80ef0c4a136c91982770162079c366860904e21ce45de835303c1079e22e81e683c32ff411241ad870e044450440ef80a2027c04080c31b32092407782be832f02140458eac828f0f341e0409f8492027c9de805104ee2514138865f0ced0516044808501163b9a0a1c5610aba445209fca430aa504f62948ac882231ba435580b98a6602e2070c2290b6e19fa05cc531006d027e04f82490163014413b85f12599027e124809f128a4ef433d409f84920144550860904e24f7c124806d0172008c5508e9501fe014462d84c101de0a34304845b09ce189436683670c2a038426284950146044409e817102d648840a180b10c26027c09f8f74827b051c088813d049201b405c802315423a5407f805118b61304077828d0c12116c27393c50c4a1b341b3861501c2131405183931aaa203c61080b102fa051486a8c2321a1051e088813d00a2092403680b90046316c36684c101de2a8422d8e95278a09c4146860909ce1894051833106024bdc4078c21016203fc1468615049208ec8519221074a43ec8818ceb1fdd04fe7b58f710a0604fa088cc5b154201b405c802300fe03843668051098203bc22d93c5022205c41c989950719051691b88c682230144124806d18b613040778aa10c4a028c0888143901e1bbc1b48ed4822301b4028824918b6130405c802301de0a34550860908b6139c9e28e9506ce0384262814302fa04440a284eb198631bc6ca8a711afd05165f28bed182229c46024143849201b405c8023154204f462d807f01c2014426080ef08b64f1413886092442481c0cb83010cda083499e413f865604fa09ec24900a209c417787ba816303840588f1481df0924913827681c302e4011824900a201b4629827702963a52058c11f027a02c407080ef00a23e147cf8faf0c263e340a28103036a102c0758d6105d6084c7cd8763241a2852077c15902e23e9a070d3c1028502c608f813d0172008c26084950492) (q (ReplayFast.packedGroup 6 0x196c93585c500be17c43668023003230545a885c905162a3401b852d100e3b5442a401980be17c436686af00464c7c2348ccf0b2615b421d9215013e1354695877900320ddc0bf4547818a035411b45338dd614ca2a2c7c51ac2133a28ac4d711610e5e49780cc83330acc989412f8172146a030c0610332191c23a83970a2a04bc2c6942517e6083c3208caf16d615ac5a785b512f64b9c4fd452f8b5e1bfa28ac0610a2a19840cc86b50c8e19045798aaf07ba1c2228ac061033219ec19886470c822bcc6998aae8913190490144758c822bca1cbc06103c506660cc8d1900c204bc7d283f107964ebc011839b0fde0e5c212842726ea0e3c19f834702ba4d2454e84cd0a2647f433a86f90b4906660cc8061025e0e4e11a8bf2846308d43b741e38c8e0ed482781e2833311d41fc83f707b228741cd819900c208c42888bb5072511d60cc839b143a018428a802308ea14d42888bb50c8e0ed42e08b0a88eb01841cd8515067e107e06a8670876b19045b5437ba0da466a0ccc19907f20f6433a86f900c204bc50e858706f60e4e35a86470e1241b447a873a8333018433a89a30df22f4c1cd8427044204bc50e858706f629bc0cc437b8a5617f4425421d8da218e440241e38c822e2a0ccc9f30c8e49ec5544137843a0f4c2d9819907c904be323864b11210186030839b026e0fdc1fc82310cda19d433d86f9083a177c030813707e204ba09bc061073604dc11a84270dfa177a09bc6cd00c20e6c382812f07961c6a097ca1d00c20e6c09780c101aa0fe4110814d084e0dec1c7847509e21bc437e862b03c604dc1c9808119a206021c9c5871541078e0bc817d0aaa161c16f412f8d6201841cd86cd00460e4c1fb82310cda4b845e9867b0cea1be429781e3026e04bc3a9862f15ce18b41c18bc9100d078e37c841d046203142a2822503c61ce45d18d1b00b203448504231804614d406c87bb04610e4e030839b0d9a008c28a85350cda2f4c1da84270516151c0a888070726122420f45478d9a008c030839b0a2a14d433686750df214bc3f7854593c20344968884a8a5f008c2c3848713c618b228ac7bb08490f96561935287af008c29a942101b10dee0118bd30cf20fe421343518d621ba429586aa80c320844da835100c2198435a83c882f705ec1bd818287930f6438440618b0e0f243138587079247243668023080619ec1eb8061099a232c6168a7c87af008c2c383c90cf6472435886cd128a18bc2b188cb0d4a17e42fb84cf11ce1e74403817a87931b34011828d064218bc45389e286a320844da8587004614543368351029a24fc9c484c7259e11649ee828b0c4a2a321a8c821136a1454336861d0cde161c35886cd0046036403f84cd099e12145138623127e11849ee84e102961e7454685c9176a147c9ba85450a8e056c1a8852f07921f84339855707ad0f260ad83e518ee03d43dd43518b0e008c06c807f099e4f741e48a71157a0d4412582c514de27cc1008647130d1f8653d8caf0ba21f8253dca7b1617171c3238b7694f729ec4bb8a9916ce061c8ac4abd879229c416287c4927f1214513941b0d52239c2e44515904226d455e828d0a2a189e060893e8a2b2af414691c90b0e1b34011867b00c218b426689e3119616c4225851480c30a2c1468485090e189c4038557177e232c546827308c2018255ec6cd004618bc60086a50732239c0a587529577008c2ab850c95431ac401184c7271211643804a8d8d6214b438043b58d9a0ed253ec66d090e1454225862c936b208435a89b50db129ee3238b5a94e3028404c45158cda121c28a40a18c7e03642ab80a0949f16345274a6f8c8e41b24dac565136a293e30e866d0fb9291e5f483909487187450eccaf136b26d432393aa936b191c964461d8046163430e87dd0fd626d250ac6f30cf928263238ad893c717e4504482199a220e44f1882113c1282635285f7100e15424f1c8390b061f4441c49e18c9623e241cccaf0c96191c41c471580021c524e9cfc70aa126e693c882b9056176a407c80f0aa926d633780d8928b19b42438630925f319c923490386a60fc49a593ae87cb04d41f2447f87e211fa480c28b033922e62ff8abe91470fe406c489f8a42049c29e45d793ee272a24dccef081d01b62eb88a3195e126c0368c8d164216fc44f8b1880db01b4543449b8936400c451c8a3191a20e2451d1530bad126e24d87cb114624044818caf11724544497840f042247640c2818710962c5a497c95f0ba2455a481ccaf0aca1f42480ca07143232bc8a78caf0aca16d467793e6914732bc451856d0f9615e42b28900907320e45814901881e083c206833126be177433088a78df219da2ebcc8d1465126e453849b0bae454c2b2813519ce23e658585bf0b8e2c32469cb210b822c3a2ebc5d7093522e654385c11505126e45388b9191a126a463cabd0b822ae224dcb030936454a45cc8a70b6e08a43bf9152914f22842eb88a394560dcc51648a194621704516489f9806476244ec5bf1641205640a895a8f971f2c50c87cb07ce29ba44ad27b151d224e6e08a8e91231904594486b99ce2c62429c0c322cd212677b910909de43da418c1b90ead20a6414882d905a13ac2748ef0905b43cc2778ef290533bd488184ed21e92096592890090432c945da481592ca15ac4ae41ad81ea) (ReplayFast.packedGroup 6 0xd0c4d192130602282c85183d707e606843eb448b826e19748928a4300d90ed60c88136863b1a5418e421d843a0ed2244cac715a2286c56485eb0d8d112675e93d509163f0a09bc1370912140c32d84490cea19f496389b28907120c2df932a8a07122403681d50912140c03688cd0c8e0dea281c48900da075450e448980da04dc22485031a16196c33a839313651126244813700da32bc2b2844903c511d632384748893226422f84490bea1d240944489995e04dc3a941e98c8e1b44244413780da189c0ea806d026e32bc31392b903d2026400c83ff0da209cc34183a320b627cc341856f0ba2103c50441e980da04dc31380990032008c11583d30b722dec09a822717b607a2203c65b0d5e4652123c485098d04de313806d03aa04dc3138099195e00640c18247066a07960f2840c826f00640368a1d0cb617140118627013208ac4ca83d7026e09746578b3f06e615d46798a48871319ec97486308457030c06080c50456101c1c446838032191c1f7462780da140c95c85c504ba00643138cf3133a0dcc4cf462793ee00643c7893306e624d2281c5030c4e1a0c32392af137d1a0e281862700da1a0c3238925069a47944ec8cf30c5a468c4f946838a06454c313c0190c8e2692281c6d10032140c1d1806d0c4e15942a289f704e6006432393a5127602747684627a2a6189a281c9f70a0518b611a83808a07140c31380190aca18b42f18647274a24ec989835f06ca49ec15986890696047c5088ce7079629548bf8679830a4562316c0190c8e4e942f7893a8c4f00649d286828bc700643238a3e8a0700643238a6680db192c2f1806d1042140c31385b51a621a94679825d2151178e2f1806d25321904325806d003228d4314d18112c5189631682fc8bc71b4401488208a0700643208a3480db01b428186250b72178c154c6b112f501b632586d10032140c31285b90bc6008c03685f10cbe374c1549041182a0974314856522a61e72312c5e30c4a17c42818dd3004634fc296865f182a19e42f186250032192c2f8904104ba33cc518904f14591f8607983008f3b49ec50346258032140c32585e30f3a1b4432e806d079a1bac45586250e0a178a3cec6d10cba01b41e686eb115628c42df8c2d145d178e36885e30052192c2e2825d003233cc4cd89310f1f16841988d0a8c4b2f741f0864712c222e459045e38c96178c32385d68bc70064325864714650bc6178867a824304847768e4b095a395a2bcce351c7212a487d4577834220d2281c8390032171412e85030c961892281c8390bc6196c00c85030aee15ac33a8579273628b2281c83924d6113c28145e38e0a178a312ccf31455178e57f883887f308bc04c428b8be2008c60a860b16a20a2c030438787aa233a1a4c05700b607a2170c5f1242a10ec5a8406188ba0182106c65f0f1d079e0618c3682ff0ddc1c3817e80c317c42328a8c80330b840308019041a008c0f388010d6a196c33a8033108a19f497e88ff0cc216340a584cd17e605c41e4838e85c30064527820c83cf018432d8019041a19d497e867d00461d7c3128349233e1d5407c91cb0cb63cd436685c508c6116c620827105c20a041fc92151a5612fc0f385e28c4b00641c9820d8032018432d8023041a16d460a82a90c4a374c2968679900e475a312c01900c2196c97e867d041a16d4801919f0bbd167e21085de855300742328625182a1abc011860b0d4a1a7c34c880e841b006403082a90da200a41068caf2532192c2b5859e841b018432d8ccf24d617c48c48bcf0cf233f4685806124d610ec913866d0b8a1b3490a809f0d5e4e4401182ef0aae08341c185631a5e1bbc2ef420d8d9a48540548d2b119e0ddc1c385af035e05fc2ec820c8553018432d879d00c2342c19880610da200a457f86790cb617d407e87ef08d247fc0298caf0c961f8440a864105520a7458281271b851fbe19880610da200a457f812904ba32bc3f0c6d10c96205432085a113991f163aa91248f3b00d4010827115091e46011857f0d76182a07ec291277a249a00cc01900c2196c07e813f88be161c09f40fd81fa32bc3a9c7910e3615bc3a947918aea15ac3208b648ef305ac26747538c822d2238dc641167103f600c8061257217c4155865b1e6a1b342e286d304ba26540118cd101fa18fc096878f013232bc38d927b152215bc549471b8aea15ac93d8a9887f34a7c685412d825a4e72155c6cd0cde0a3431740fd80c2006495c85c504ba03f465782ab07f11b4e260809f24290fe6366806100461d7c35785f10cb63cd42318dd302224ae459f42ab8aea17bc39d418385562b5c2b58aca829b4d3c0bf40fd80c200641fc8cd12572171412e865b1e6a118c4ca85f10d9a008c3af87c504e222141408ae7242a198433784c10da6053406c818302b603f41988caf048e1c6c20982e30ba2027439dd38512d51c6e155894d0bde2b2a0c1c6cd0722060c5db87e48da7506c1ec8caf0da61c221fcc65b1e6a118c4ca85c500461d7c478870507ae09c41fc814d0502506a33cc65b24be255c30640198032192c313463984122f7a316c791060104fe60a80230c161a942fa813e8c4f190459185c11621189601186110c1a188e23286ba849b1a9c126860c8bfb136c685417d82fe2f8c0be45f78bea201a26ac31f2701006636880610052))) (q (ReplayFast.packedGroup 6 0x1e3e06a84e08f132e0c26b8b988ab3372416485588f070bfc09043278cba030c19e83270c491d9e3b389670a5225a22b3c9df13d6159c4fc47678a4614844ba4757813a27aa3a9d34d16951d3e5ba8b950ace2d5a3a4c479112d1cee4c689730ace25f2396c4571699190659e8b5508f22c221b4c64106d119be3378b988e372dcc5aa856717251c2e7548f2500111bc6220909c83b31cb40ec46d9a2622b82363d3291b9d0b2606982c90d111ad61e084050d130f04104917e8d07359433a468192b6115c4b0466f95620ae44ff466581ae4de2252cb570cc62d521f3c6e9207d07163b383e7247629ca077c0ef094a1994897849f225103be07781c5225a128489346658956126489f464f9c8e447c25191168c8f33ec17e464188a611445a945bd8b4e146c37c93a28a5f2e4c25ec5c116e512de374852e896b1f6c45f89070ace236a258c78d0e8d12b637493f6815f399c0578dbc840308046df449da062128c81441b7896a12b425e84b1096e393a025c9e91b7e127475480090b7a06dc7914047808e012c7b245bd9e76127479e44b5895a12d425984ab1ccd12d672984b9225d12b62de84b5095a12bc73444b59cca12d48a4420184020a6c22445e38bc63842313c5b522f9187e30f86190c36440230fd0890c2e424a30ec4ef1ded178e84484a3211916f6899912d097639422bcc33f08320b24617457589ba4a7a249c57518561274249452585ca14922bbc03d00760022183c0e50431048609083068aeb398c712864f1cd5124e8a191390c9e42da1f5c49307d6125c21c447b88f615d425d84ad1c6515d671e84af21ed15ae5b785c7170514e62bc85388a03246c2808fcd1c7114e671e9109094643fa281c2b90ca9140692a84971c65122e06b926089134404849861b221d11ee8848e39096a43d223bc6e90b66233a23ad2d917964a72230c025080110a6048808d06050f5e0ea802882ab20040144139826a0f349968139100d04de3c4813682730d64162917f02aa1e0a098c13902621aea1dac5eb0cca11ec30f4389891e11142a740639e42018a1c2c6eb08ed0c9634a8bc683cb03b40f242a781ca1d3a13cc5f915cd065e0438196822b0e1408a404fa48a007476a86f10dde1bac374804d009e4df2129c06b04f109260fc87ae848f0cc4405421d81d622ea0f4c1f30649075e07981d683cb07cca0241e39cbe23da0d0d4370e15065672f868083071cec2ba9302827b19744554137827a2b1a036c11f01a1009609b81830cba01b409f802503062c1c0f140b788be04a203ec1b70ead009609b87050306197403692a30d62006436883a3004a0f542dc83b50cde02dc34183ff1a8e01f205bc183026e1974214802480fb19cc0ca4025826e1c1436880190746060c32e806d2546079434183ff21d2009403e866d0cde0654177894928023bbc92e80b6832b19743dd90c30492065203ed0e90e0a19ec1c4833d12924ba47779085054638c427784eb09824e3c8884025803204dc38281e507fe060c32e806d25461a0c36883a320b6068400c81370e0a07941ff81830cba01b495186830da20e8c03e87bb05ea3bbc87480250cde19b4147803509c202de27590e680fb00943368019026e1c140f283ff0306197403692a30d061b441d1905b21d202dc1a2940124ba439c03e9213043902de15390c2804b006409b870503ca0ffc0c1865d00da4a8c34186d10746416c00c81370e0a07941ff86d10746060c32e806d25461a0c33d8345004a02dc0d041e5830604dc32e806d2546006401183d703ca4ba44a283c906b201f413b41e5826e0f5c1a283cd0dd6060c358865d00da008c1da866d0ce6155c0f2921306060b14011858703d21534123880683d3161c296855308b20d6c2bb803683cb01b40c1807d88c2161c03e84ce83430a748424195854242120c1c183026e01b400c86d100461c141d1819503d21abc4008dd3003a00cc1498ba509ca079406b80d5080a19fc054847107ae11d44a481a104a511d600c80d701aa10140948753034243ac842905b098a0a6c7184253a1d2439c10ec4eb1ddd07a60ca818300da1ad40ea81e90db107960f28195826e1c140c1806d004626d440089950b8a0f5c19e821d0aad05260ca814926ed092691a828f04920bf205bc67b004604dc2ab833d0c2a1c141688019246a0a3c129803504720554270868307fe43a487390ef2156140405b421d92924e4a052c5750149060e09b81830182031455d41838032060c09b865d00da1c1401286750cc2087435a81a10e1108760368183026e19743828019004a008c10e8801195e1d4c33a80d50aca176c2d78c0d0cc2007401986b501ae10142de818509121c241f08474891300642458489159d122e2b5878915ba456456a4475803211d42b58641149911d600c871b0b8e28ea1ebc50d026d087600c813700da060c012870508ea1434198821d06e627242f1402581ae197433689450cf62f4c1478539004906960d2812e8793155c17281548307060c0f2c1370cba44920d0c0190c8208f20c1c06d0c3a122c2e2806d026e008c4008033003a484c00c83d70d6a19740c183cd27ae079418082c30cf6036433081a10792481a0f2c3cd0aae068491b418383ca0cc40c141e59e3e19743fd8bfd0601060e65781e503050f5e0118801006600746e9865d07a2) (q (ReplayFast.packedGroup 6 0x1fac0b384051316050c3e586b505d20eac91780468757099c1d58a19026e139c56043aba6be28ac2f78930872b1f2c0a1cc0702850ca62ed86f919ee1f4405685db0b5e16dc37c85c50cfa04a422783370f1a1d1c3ca896516120a760938540815b0eac2f085db0b6e0ca45bc82330fd608d405686fd0df20e54239867d15461334214855702e219b4408910d20c60a7484743958bb61be42f08233046a0e521d5c5db0b5e0ca43ac85e1046608d423086f907560e561ca85e10bb616dc1948b790fd602b437e86f908520c142ab85130cda1334408817121fe422414e905e875712542e684730ab615f43d292050a1222bc266817117750ca62f087eb0bb616dc05686fd0df20ca4263431b8ab60c6a194c2330a260eac214855701b20ca43f043ab846608d41cacaa30cf902b62ed85af07d61d643f583eb105649e42ed85b725ae0c8c3e885e10b9a02b437381711b1a0eac26640ad8fd6178411a83eb105649e42ed85b70b5e1bf437786f90fa250942e692d7064619848cf803f0756133404f817102ca056499a8025157619b41f4838f072a0f6449280ad17561acc38443e980be097420286cf0cb209dc22d819523b628a47ab897487570b4424a85130982084c06c8abb00564a141f480091e123c3c7888dbd09f60eaa1f4c44d07d23ddc7fe88311ccd0fa627591471cc60fa4437444d8076010c6e743eb9056176c2db92d70646178426384cf0a2605c411a87eb233e2aec42443e989fe14148a243ab807a21ba18dc49911821e4c387857c831f0c6c0c740718cba01c21d4c49d075212a42508df68753409c25d8df4871b13ac77b436d87e20e6c27242bd84e633e413ec267014f098c4ff4015804200cc01780350dd61ba400a84ad014e15d41d3806904fa02a4226929f07fe474c24594092142022c1f484091c3e0db48e282d1243e0cbc1c68baf2452496c282871c84fb1ba40108033006a460c9c683ea814f008425682c1110a008425686eb006a15d41d380a704fa199a053c021095a00d44428575074e1ba434f86970dd6248c96282bd253e029c15d83ab2306141c3e583a90c66186c1a18a5905722732491c885004212b415083e88aeb1bb437092f1051d09f634f869704fa0a84319857507d1221601084ad04b5199e5038285151512b63758081018a4744256439d8b8e02aa10dc6cb073a086c8d645038b8202aa196c5f10d922d4495d80d7065a45e499f40ab9366271c13189b51366271c131850312ba199c55c89c1161e196c4d18b110dd60f2c4918b1524a628b4a0c8285139227644e3895d134602ac04e8009110a3b324ecd401115623e24e4c6671572049c4948afc9247268c4918b109367199c3828ab88a07199c55c870513822c3c32d86af13462c444e38b13217217ac33185031505200e19a88028ccf268c58889c91346199c38483e1145a46cc4d949c98cc62c4a4e0c9a3162226a62f382670c7a18024d1c9a30cc226a4516935f157211849e18b14936b49ec54140618d9a1abc375806106a62ef24d9c4611629268e4d189a988c22ccc58a49a3940228b46868b0e933f1624271499d84de06824c3cac507ba2a3a4bad27b129525ae137826d006d22460808a968aef15dc03c449d893a37e239dc7731f1d13c634c86a7112213c20c1c1830e75218643089a892d3196c33a90490a22319492f47198d5645c408c871892cf08044a0892b12fa25944cb826308f20a1481d495b84ce098c4df494d84c627621a4c05f00b2194a165c099059508a64a685b71cc21bac1e7927720de08a41a44957a3ee19d24a6c0991cc120b60cf83e70d2a0f1a222c3cd142e0f441d1812307aa1bf44a684dd0922471c222848f018a035452d802123b6061c909882d1fdd25365288a6b146e11e432183d1074643fa3ffc3bb1a75142691192050ac214243ff87b48cb319648b84945866a0b723cec6eb07fe02a426882bb0f3a141a49fc4bb094238fa164c2c903563722497cdbf0476128c4f449278a12422248fc0911fa2247a492ccab25a60c0248dcb09009625ca483c3350b4104b632f86cd1e6a38bc2f886d3025a08321cac699072904c622f81310c1508ee11d8fcf04763abc79449039f4a4fbc1e041ed83da3ef2402c6a51a7e14b23f0c7e10c4917de62086ba8843196c35784210dd22012222d1fd091e11142d242bf8cb6226415f8c150bed19562f5865491ff1b3493585c505c2017c7df48f78ee2471c30546238c4604c2473d2cb071d236e1b4846720d51f6e4cc812716ad1d4e5aa8127132d13963ed86cd120511fe4ef812712550b1685684e484370d4c1f8821b08fd009e1628026883f034c20f40a5814a1d4a466d1ef084d232e34b9320917700d499148b98b8225d2458c4570a810aa62da82a8876b1b0c1da42f385e646da145d2a30515089637d822486574a4c195477b81da2e320d2c0c703490d561aa877a912313541cc4855873611fa41cc3d106861eea41ac9c11a31208600c8400835b463c3b940ab835a4cdc055481d87a60f9a23bc3d508ed205632d87c51a15203e06b91ba82631a9409893fa872b1a9434f83948fb734649d78fa50fb5202e33185eb0a0520164f7881c87cb08bc2db83d307c91fbe9a78c388fb74d241c747d787960fc421247bb87363a3a3d7cbff02f11e760e287cb08f208f20f3c1e7059d) (ReplayFast.packedGroup 6 0xee09a810f0076133c48482ff230620a201dc135021e42340338c3709823b5c708803b09b2423a087c54b210e4234033813501e729d421440f181023842072c1652011028e2b1867a80eb05747c9406784aa3b5c0788e1101ea41fc03a9009211a0fac051907900ce0bac71340a380ca0224072406784aa3b5c0788e1100ca03d483f8075201207cc84685d309fe019c353869d0d52036c0618d0304ae0b1c19583b91fb24214043840b23e501d606080c3018a14fc76b8075211a13bc27590870eba422a03ad08d03ca01d47ec80a31dae06e47a480f300ba0eaa079c06703ca01d47ec80a31dae06e47a4810f10961e9a051c06700ea212c7ec81e5036603cc80481b51e92043c471407583ca06cc84684ff00ce030408c8635035242141df81ff20f201d476b80f101ea03cc708907f20122f0c2e9840b0e1a0c1a03ac06703ca06cc31a9085023203040d483bf20f207fc84684ff01b601d483f80f91c22019405188ac80eb019c0f281b30c6a42140ff908d01b60cc403a8e1101ee40242e9821d12d901d684680670d4e1a743548d031a0a01d42758e27211613bc38c908683cb079476b82558fb20a7a10ed08d07d606b20f2d08d09fe019c1f580db01e203d40798e1120fe402403285d3089a0454842842b08160c340f28761043a09545f98880889b423407990090ba603c406d8f9310861d94392844c891713ac21e908a889b38441f58bb91dae03d43f2442f8e2e170a1f4c55f02a63e4a1d5c4ef210d08761ec840b043a10ac436430989de4232033c0670182030c062908d0ba6402429f8ed706120a7e14f908a861342342e990090182030c062853f05db13ac76b4067a11a019c76b8499053f423406284ef18ca421a0f4c1511f25028e1f587251771019e03390890146422c04580f3201203d483f806b211a0fac0f480e520f107a607a80f10186389c1758c608147423427f83eb01b61474079900901e2384484683eb01b61e7c91f800301ea41fc0788e11211a03141878309212641e42708e2b006a10bc17690a30e2218543c5406780ce028c845844303d23b5c07a829e83d3019c051908b088607a470880f9053f41fc18788b3212507a684684ff07d6036c5cf83eb1771028e84684ff07d607a43cf8725014641fc07a80f907d23b5a051d08d09d2421c14f80a31c2107a61f5908d09d63b5c07a883720fd019e84684ff00ce3b5c07880f501e641fc1d58e11201242341f580db000701943cf879b0e4a07a4001807887570fac41b908c80cf423427f80db018a02141d58f9300ce07f43a0873709de13ac843908b230616542e5855d187a423a1d5c0c5018602f4226900901ee284c1d5444d810a423422681e909161266275908a89170194708807f09b911361f5908d01b61c8427784eb210e422c26e84c125ba38421f5d08d018a12541f5908f0956127c84387c321110fae1f580c5089a30f4843447383762a9481e444da11a12bc70880f1085313bc76b442389d2422a1f5d08d0bc6422424b908701e20fac76b43f182c23e4a1f5d08d018a13ac632908a87570eac83f43e9977238421d5c29f1c21097e140825e870b0f3c1a9819f22fe0acc4a243818dd64d448df41918a5e011e056804715f206444cb8a03066a098c2d0419183222acc1c080990cba0e1404c800114290e161c08b9303222acc1c285bf170d0e562b2853287030e041ca8b8720d2011c57c819115660f3c1ec83e114d60d4c1e1818522b22e6a1cac3d903222acc0238af9019a0f845354381808e2be41ca8b97081e083c05691e306be1a1c301920108a60e0459743958b6e06445c28ab280e349ec12e840d12860cc41598070832349ec0c88331072a478c6858b96872b12f40568b928323011c6998af8815b19740238af9072a0f640c8866107561bac1e688ab16aa0f84535835324162e6c1e08185056632dc5cb86af264a02b21d5c395008e4cc21cac04715f2197464a429d87a21892122c2c30601011e3828046826304c401440e586121dea023ca03008e27dc535404781ca280c02392c3156503961e883430f7614ba056c4b7170d011e1cd8d1907e20f2c7d288e710aa34647d287d70a4a0f2c1f8822d071e089c0ae815909ca38ec673871a807f03943d5400788c202b42f08047000e2f8c12285db0df2178401f867d084645a2122c4e302b712c40db403f89c6176c37e86f90bc24bf44dc867d233a45a40ad869d0d961a0c055803f0fd61ad42028394800f1f4405680070bf60da4023825d0bb616dc14e82451d921f6a194c941024e291214ec24511621a1430142459abe2d5a003c7d1015a176c2d785b7053a001c227926b065209143a985150fb50916122804686532d142288b1e800f011c2ed85af0b6e1f440038b45130a049c12240078fa2011c05685db0b6e17841078661048a08d40858329024e148c3ed84d722b2104c2078657000e13d2194c5b7046a042c107866112e622fc3ed84d7081e14549af930927a61d4c52289df24d6374c1378060853b0da414e4047815a176c2d785b70fa20ca4023836907560a764c98b8316a6148c14e43ab8fa2176c2db80ad0652011c1d5864904ce236a1d5cb2d12ca4edc5844047815a1f4423385db0b5e16dc37e86f90bc2198427192fd137219f48ce91690d3a1b2c211815b1b1a05c434181b70156))))) (q (q (q (ReplayFast.packedGroup 6 0x402484680ed00e6421c0f985d3009a08540d982ff1c2212bc001404d80e6421c02687650e4a509c70880750406422203ac073210e1d9439294271c2248fc07889aa80cb01cc843804d0126019c84680e31c22019407494270e42042408280752112143c221909102ba3e4c05180d9042607ac1028fd91e7e421427f878507c6064a051c093009a423407180752112143c8fe815d1f2601cc8438e11284e1c94069908d1c2203a40328067014642140fd8f1f09fe15c4456907881470cbc0514075809a01d4026810500e6421c0718e1124da509a082c0051e92040403a40e382e60132039c04d000a3d240398ed702ca4224846810501c606ec80481731c22178c2bb872102ba14247c94073887a013402c8073021e161c237410f80ce2f6c6e9825100b2019c90992890c6d01ce02c806724262f6c21e8d0508d201cc4fa404d800a050476b8181009a043c0a89087098205a20a8c1c70366043c221850f02a23f640fc80051e92040c84787a90e8604240c7410f82823b5c0c0804d00ce484c84790890ab6249c0028f4902a23f6408181b3021e421c84685cf0492165484887590c3e18c49b48b64837305647084151a11a050476b908f0b9e06e40e381c9201207cc07682150ed21c5c0a88772838f050476b82ff030106e60a08ed7030206cc17f4141828206d48044141830206e40a081bd80ce209a0dcd08f2112423424f9089211e423407181591f26173c27e85091a2906d60028f49035b06ec0824181a11e00147a48e11007a13648464169887a37348c14151893e0a5c8444105a11a0eac8468499020a10ec0a8908f211a00147a480430b9e13fc4378e112306014c2608dcc820b0544847908d01c600147a4804321120414804908d211213f4847849f0b9e21bc28e8e110f3614240ac8f92820b038c2ea85c3020a1e820a8d08d0756054403384c505bd05468468e1109de421c0a88bb90e421ca427587172116059484487730a1201d48044165897e13720a8d08d0bc60a5c24c41418612421a08cc7072109043e46081cf0f5103ce7c981010f6903c62ad856107e2423a072cd0b09b642a2037c4eb08d2016476b405588464232002c055000a421c078908c800b4234079908900de423c02a806709fa127c002879f0f361c9453a8ed7177238440a981651f2640242af81ef00250016079800501ca01bc08784cd23fd043e079908900de423c0b285c32011039602a8067087a422c61b82ec800b14dc84480051c2201bc847849f01ca046476b4005a11201bc847849f000a0fa4055816517e503ce84680e51dae13ac07940e580ce015453a406f81ca423403790870a9601bc843805500ce30dc8ff848b1dad03962c6800480df03c402acd051a0600140728ed700ce015403740e5800a03947ea41058e1a0c4a072c0e50612421c0d98005038e3f640f48e110b9a423484881f501ba12ec5dc84eb0e421ca484581090e2e4d8c2ca875d09f21472072c0e5000a05b410785e081e74e3c845404195b618f456c403b8ec20ccc10c4013a40a488c23e801302810016087908f211a00ec08281b3000a3e4c0a98e1101e6010480440f3800a07a2020c495035a21fa002c1050366423427f810f211e173c01d849503fa15740208e110302488c0da8141201200143e64041820a06cc8468041210e00ec24a84c1211203cc0724105a11a13fc087908f0b9e00ec082900902a23e4c0da8169030312540c041b58aba07f491187ad1866172c7ec85950ee9060607484ff0b9e3452082d08d021e0104843803b020a3e4c107849503021304844850911050416846810f211e173c01d849502a63844001c77303e603b43cf87a100061c943868bb927060c1c76b833320724b5c83f4041821e423c84681b9201204147c981531c2206d4020410581da06f47ec8105036a1eda0dec0f1039a10a20dcd08d09fe043c84785cf02a23e4c2ae81b903fa3f643ba85950b9605943d88e110e4a509a0dcc10f211e42340a88f93186645d4393942702d30594708410fa11a00ec0b4816d02ae40247088f93021e422425f9087284e1c9c38680ed0ba6210c0dac1b301e1043e0b4900902ae3e4c0b681b91c210176708872500b903ce07685d30a121d8442140f180ce03ca02ecbb91dae1f944d787f0807703c401d8169201100ee01d806700ba29d48438429211900ee01d805d210e4234214820f00ce34140ed81cd03ba1cf43de403b81e200ec2c940f1a11e00ec2b686d1211e0174843806701e240242e8831b09c6422424784910b2e008406a86cb0102260a078c16502a238447c984b30aba02aa02ec06700ba043c84481b5211e156c07841b582da38440ab8f93021e06d484441b9a11a158415341b5a122158425480aa81e302ac25380f0821f00ec02e87c08077047c29b908d021e423c01d81b51f2606e40f28e11043a04d40c0895f041e15742bd87a50e1e488c3938a77177206f210ed08d021e173c84741e58076019c12041b980ce12ac25c90871c22017404041b5821e423c84681b50972054c70841b5821e423c846803b036a42242e7813509ba422c5da8b17269223ca0dac10f211e423424f803b0ab602aa08cc55b17721c9c38785cf0af500ee09a8495021e423c846853700ce00ec84484c7099a13f461b816502a63b5c8048f9301c61754985873f0ed9) (q (ReplayFast.packedGroup 6 0x481c0608975145230dc75f404780ca012a00ec1bd0cb6063c2c1801d0c16072498f8057008d012e92b91c4808f063c0de865b003a182c3068047009648841708583039211a421d8cfd199e163c0e383d700be096c21c8ed50e9a0e9c012861b170d017e35786ab06ea0e8a025c18f0b0606f432d801d0c16462402381c908d2183467e80a90b1e00a466786af0d5610ec0e3816f04ba01941d18353035e19f446c8461112a24bc60540478cb60074305818f0b0606f40e484690876462498f8cfd0c1a333c2c781c700ca1abc02380a90d5600a4942817904e2012c1a9805d831e163c0de80290cb6182c2c181c908d210ec306825d19fa071c33e853911b24cd4012889480971abc1ae814f063a25ec20f91a6808f196c00e860b031e160c0de860d199e163c0de9189038e019435783d7250a0b040bc81150d5500760c78583037a196c34f85f5003a2a1402385b7070e09c2023c5f10bea196c07e81bd031e1a7c00e81c700960194023934902f2015c2c18a850d5e1a9c5de87710b1e0e8c13893f307b208248ed897b234e048433080ab0d7e1c2202bc5830cb6501c542404b837a17c43b8844b08c2063c0b7811f0b0606f42c785650f2a14f45a28b570c82135c87c4047831e160c32d81bd003a1a7c35786a7177a17c43b885f50be6333c2c78565038e0194023803717f211840258b0912ca460451b404b8f06012c48d897d08a24632023c5f10ee2008c36d808d114a012c3fa401d80be01940e3818f0b1e1a9c2fa801d008e196c308826f00b617c407e805707ae017422593a7028a06f43b88109039a1bf41168121224a058c27c8dd70c26073c2308964839f1c2c11d8dbf08923afca1380e9062e47720e6c0650bbd042632d844b0cfa1064414405f808e196c308826f0be21f1433e405da69206bc0bc82c9076e0f2c9f84047831e163c0de8029031e163c2f8805f08c2011c02c85f3037a160c8ff801d0ee217d435381c700ca196c0848ba1274e073c0e6805d035d073e23085f10ee2112c2fa865b039d04260c7858f0be2017c230804700b217cc0de858323fe1dc422585f5038e019432d8109039f05e49a480fd040203c2084c05f08c201642f981bd031e160c8ff801d0be2196c667858f038e019435781630bbe19f41d1869f09aa011c3b8844b09e203c4100820927f903c64cc898512ca042432180f0839b2e841cd80fd12cd0726940860c838f06f4032865b0d5e071c30681290d3e1a9c34c805325b62ef20e3c5fd037b01945f941b98d721b52032c0650cb61abc0c785d90cfa4bf40de919f05de25ec37f933b037106f632d818f0cfa1764357841d0b3e06e64b480a8836b006436a418f8cb6001c33a40658cb601942c78cf680cb196c33a8235044608cc0c780070b1a05cc0ba815d0b8a359432d86af08c24b7c02381b512f64ef45f082c100ca0e3c93b8285088906d655192df0b8a4ef471341ad8be616b20c9c7810671063e2ec8006830315948ce856c82d309f466e416587e630ba0acc6f70d2a45fa0a8c48122fd05065b684668257193c49f91130952390a08cc2850005043e02f846b0b0a235a084c97d08f22592071c6a50c0e1552052c0a50e9d02fe0719253017d041605f91b301c503ce79a8e2f11d6017c3e040e3947a038c6868b4681c7038c12e80f281c702fc07189d70cba28f471790a902522d24a0c869923522c048e38749166903ce6798a3c81e3135c89c40e381c627dc51e40e3a36602fe2308b4c8147155c685407995e22e544fc8803155901d60fb88ac80e71c04399405d985e0fd40d54055832228a401e404d91a2122201ed3c921d900160618323288d000e02e9009009a421c03a8067211a000c84584eb1dae2de4682843b00b201547088495000a3d2401e80e900f21c8c3a281b316ba3f64081812b0a6e01ca033d08d0006422c15b80051e920154708803d00ea10ec8bc908d09f2019c0e9908e80cf01d421d91791676471c02e900902ba015484684f90c2a3e4c05180670fc9028e02a8e1101d2424c001908b011641e426983150cd6457a033d09300ba4024033811901aa035c20e8bb71b760b9c17489252752199202ac075037a015203ac07500ba402403281590bc501d602e9009211a019403a80e9037101d6001908b00ea422445787970e5201748048065000a3d2491581b880eb4224051805d20120574032407383ae11ba037c3bd281101967c9908d0006422c02e900909d613a476b908700b22de45ae81b31fb207d40028f490202000c84580650e9648344094065800a3d2408087b5211101760028f4900ce07cc84681b501da174c76b804d210e30dc0d982150eca48b402e908900ca03ca02ed08d036a3b5c026908700ce30dc02c925907aa0174001908b1a0a10ec037846b0b72233a032d08d211201942f1849f00e90196001908b086a1c9491f908d01da00147a480bf01e248ac708405da11a000c84582b700ba422424a81b51dae42342e981f3000a3d2403384c11c220194039405d892a06d476b908d03e6000c8458067086a0134843805d211e156c05f87930e1a0194444405d892a06d476b908d0ba603b40f98067098a01743b280650429028e2ad908e80eb05848474073807a1ddc934900e80cb06cc61b4055a10e013602a8003800a3d240329009000606b476b400380ca) (ReplayFast.packedGroup 6 0x16446b2400b810a022c006800b016602d430a862b1dba0dac5e0828883af0874120806f0152065c045808501123b9c06b80d51a8102a6120821d00de02a40eb8bb3010a022431c8ee3011202145d982071d26460c607856103a1075e0378bb3010a02245fb8241043a1ab412283ff03ae1b2c1624245810a01bc0448ee90e0e3b8a054c241043a4d5c1228cab015201bc04380851d6a1c1c7534245848208749a842418dd634042d1808b010a01bc0cb821d03963b14043808b010a022478285d311ba167447e41d190f20f74426406f80de074432e8087011602242d18fe305d219f20e8c3d50cba211c0e881e5810e022444083b100b1074604380890b7e21ec1d8885080df07440378d0081534d449b891bc80df022c04280890dd61ba4644806f17ee0794604406f991248f437486eb251e090403782cf0152035c92e42419912477c04492b718bd08ae2c5800680db01b4115823b8b1e24520f2d37103c908d676a8c88845701b4111c22318ba2472111c01d122101b60368223045608ce2df88ee845708ac2e088c2845724542c480870116171c62888a8844701b405fc8dd0b8e2322036c087010a01b435689150446162405f827f103a32043f3422384461ab4115827f103a08b62e087de84570f2c13f94011942170445442238446420402c4223a1021704426406d80da4204433406d80da0d8c3f9406d810e02141158819190222f40e1822300d908ae65084331179088e227808b261108762d986e91a0108661fb88a283cf1be432386f903ce194a013c0270131085629484e6842748d495882fc8407123c8e391f883e7099c0f941b78e8e471c0db404f874e013c256420183ee04620fec3d1247107ee1e98b5e835f06bc4c441f7922e4ac421241f5824e24ea0f9c26313c907ae94a8e3882a3067c0a841e9881a49ec198825d26b60bf20b2c71f02c90796374838083bb0d5c4864007800e1f720edc5f91201075e10487fe83a71aa42ac41cf8d9a0a2a0e6c0bd045506d62c788de802b0ffc37480151bcd061e02b801d1141015e02b8a33030e175a02bc1b500ae2afa0dac8d3036a28cc4108107165906d61f0818712f2272a02bc0571512086c0da418780ae2a24375865d039e2afc2308b2d0d5a073458184330c4e061a0e6c1cd1466015c5448461165a074c8c0896083a71ab432e93cb11a5073e0e68a3307c21b0432e8709255610320e6c05715120d4c1e681cd16521af459586630bd6347c38441cd966620845964187913a2c6202bc057036a24644694057836a061c02b8a32830f041c469405792c206d48ec8f91030e047c02b922e836b118459640578b1221aa01fc77d05b900f632f803f007a49ac2e288eb08760cb201fc05923521a6440d90a8807b00f452f870515da016432f939b0cee0cc4699403d8e0a015c0e6810500b2197c341803d1ba60a4c4858059036a20bc4198a491862190c2b4909f22820a0c0b1817702de05d46148ddd0a1640a45308127076a00fa0e6c0590e0a00f41d1881b05a906d6518890b1645015e382865f00ae487492f826f0be60f640ec81bd079a06520d5c8451401015e382803d0746113c32f81ab05aa33dc082856500ad06ae0ec83cd089e0f6432f826f037a051c0ca869d08b61174082818100af4bcc0ec828723161b644438976807b374c149865f000611840d591690b361a7434c90a90c1609740da8057007a07640e3c147037b0b9433e405787fe19941e6878b265a015a01ec03d19e6297a0dac4bf11ed06ae9838a62828b197c33e41318bd640d2078c54908cd030632d8130815b0f3419e824480cf09a493d405980b2019c0568aa901824ae408240c181e2030455640ad835602b2078c067035603c2033c1ab141e2aac03381451532041429084e71552196c0d58a0f00ce01642738aa90b22104467b41af824e04120d5c05910421cbc55640c186e62a6202cc1af0356016455591b30229016654386430c2a06ac32d8059150e2a64341847921fe0e7c6798a0e80b306d412e81bd0356196c06083d525be18445428059175106d60608105150e06d42b48a98836b03040828947024e06d20dec263136106d60608105150e114406085430209030606081af955a2a1c3258400818306ac32d8c15236603040a241ab950e2aa40c7c4530c9250ea0a2c145015a2aa20a2caab141e196c1798a8711ee2a6423c9419112d045627181098cb649ac47584bf08760302078c6c909c646a42b2858915322a1c082852117ce2aa432d80f281830cb471740ad9a1a283a033c461155901963ab897c80bf277c23f93b280bb14ac667401d803a16bc0e64057879219da025c56108e5011e1ce8b1e803b063c66886af003a1a5c32d86990c1a063c2c181bd0c164c7c0e4827108e2011c02b858f07461a746678d2b08d210ec2278cfd0aca02b407892f3168a14545ab4047831e163c0de801d008e00a434b869d0cb6160c6678d2b0d3218343059189263e071c03286af01fa012c20f81ab00be4a140bc838b2416017202fc18f037a00742c1804d8cb61a64598404b808e06f4033818f0b1e007434b869d0cb6160c6678d2b0d32182c0e4846908761acc2b2804d036a0642023c18f0b06163c0de865b003a1a64306860b23120724234804708c24c7c34e81c700ca00a412e8271250a05e49a4814f14f2))) (q (ReplayFast.packedGroup 6 0xa4037880080331abc4bd83cd0d4e4cb400e8019057e16ea00cc6af0be207943828665236625ec06283d90be6168c00e865f12ae04e42c985490cfa04a419880f7037a022c9ff88f9081a00642498d0f15dd04e606a8705018a007411b86af12f619942f986a70cbe056c33b80f702f604e42dd415b8be2007432f867d01ee056c47c41ff88c24ffa0f2c5f10cbe44920eec92d046e05e208ed3e9186d022e00e8145023a023c410808a823b0bbc32f8c1503ba2cec496826d04de1c1400e86af0a5a17244b588070296047476a92110ce64e742a4812111f1077615f92a310c9060e00e85ef0305076e3b3853a83a31abc2dd897a8317208400e93fe8267170452f40ed81ba46cc0768adb0a4e2932076c70501da4ab44f340ed81ba0d341a78a4d04362a6a06ec4610321022600e813301ba01ac56d8089113e255206ec25d003a0cc46798a5f13ba24f2043c65b01ee04ac00e80870f96221c47c40878cb603dc321825b03a2190c0eb86071292196c07b812b010e50640d985b9031614e43a3881517ae07fc0b1817502de0b446eb83a90d8e012c18b828503da174c076404b9c363b7c84f8f97214a037402541d78cb603dc09580870c161a7c35381d10dfa0f0409087ca8257021c00e81d70b6604ac47c41d78576074632d83870f8906b677e8ed9054636da0cbcdd30cbe03f490e8a8500a61cc203dc07b06a6105c0cb819b100246cc0144197803a0414035819707b2051c15981ad0422104c1988144835b25c44b786630ca9065e207821112e236944b7407b80f60d4c1e685c5246e342a03dd20b07b220848d98191094a4702006c3cd0dd6003491c406b832e01ac569807b1042286a03dc01d1a1a2b32035c06b04562ada035c01d159a06b40e88107159e286c14282670d8a18f416885e710e201ec03b82af2342188418783ed0cd201aa0e8c01d159a26dc0d692b3159d06b60d6846115a506b68e18197820a1704563415394be46044c4414d8e92462c55b4133946a258c8c08b0482332e544fc90d700b1045e49682df0c1d03fe22e81ac81ef136c19b861081db03b407b409b8d5e1fba005c00b013503de00587aa81b7002c6c84075801635ba039c00b0e0501ae005871c807f17c492f86cd0b361b3403580190b8a1b4c1608023007e17c422d84630b9234ac30481db0f221abc08880750b1a4ffa01fc48700d6008c36686af0be2006425f86510b8a1b4c160845b08c6172469580750afe09e418c8391065e4d9c10580d90006117c378896b0c12113c12e84950bf618541b3941711e219349e787b919321dac02f82a1007d01ae2f890a90be2036c0ce809f21fe076c039806b0991036e039938f220a44246ad86cd0be21abc3158bab01b603dc10640dba4d618542608e3d092a01cc315800306ce0a6c83285f1055631843f290af135e1df477b876b0e422ee2039c4610be21b34317922704f20a348848485271e036c25f84c100e5036e88284e921ed01ce2f8862f1ab61abc32884cf08c6247c039857f00eb045c0a6406b813e38f4304910900d64414288941680d703a427e806b092a185497d8793247e45d406d835306aa0c941c1808f215e43b403a8ff081b7356c69580db0afe03de046838c81b70d9c07f811702363ea43728ff0817f1bec30685c50bea03f205ac857052102ce94b82128117212c9ff4089959e15cc57640878922359434180d7018a2482042cdd30cb61fec851833d0ced020e52a811916fd009e013867e80f70a143218267056100ee1e7935880271fe412382d720a1003e007873909ba4cd2007d0ff0106442427e80f7203e03e486580db0e7201ec043910d0baa127c04281531f52157c00781ef002600ea042d01f1dee3d740428c19085e1cd2043c083221203dc80f80db0e723bdc0b0816d1f52012c7ae4085a1963bdc16882d9075e4c04832404b83de174c0254083a2120b7c87b87390c3901b65c5828514b9018e1148ce4801b00742dd400b88c2002c03680831046018c4fb87fc8017002c0318085001a3164404400d810a018c006801d101a041c68687f68017002c03687d300c61f24042c08501120cd413182da80c702cc0438063017d021e03180870116022405a801d0b3a018c045808918aa238205ac8e90b8e2352059c063001602cc2df87e281673164031806d0b7e21ea041d1b30019018e03680870112018c04188630762222a041c06301160224840808318aa216a041c063210201b44208083003a316402c4083801601b404380890f9e0ec43e9406380c60f34041800d001608d40438085247216bc2d887e719020412041c00b18b208b2031c3cd001601b404380850fa61974a008c8110e5003600587f300da22341118c591209002e005808310320034036888d010a007442c8910801b002c48282330016003441e908110ce02cc40c806d111a0e5c09980628167002c16890810132219a006c00b001a2064041c00b0106021c0458089123a3154488859d11de02a69448154801b01b4005888d088e219c1ed8978801701b448c800b01320032037c19b03b900360f280870112170442683b110f1002e0eb806f0152065c042808b01123b9c120800b1df24f3c3b1400b811602a4042806f00161c1c785400b80de021404580a90482065c31c8ef9043a081c74b81d10ac2157477f8f070016) (q (ReplayFast.packedGroup 6 0x5c4017cc910b820712011c4e3004500ae8d985910212008e072870507fe197c30680850cfa0cf4043823d025500662f98dd30cbe25ac01b83490c21005e005801d236600f2006c00b08c2002400e80590e0a342c198800d081a104c10891b3056900362e08a728013007400580171ba6197c004800d100a4ee494e927b023e097482086110d4e1a6423286bb17f2052c0c292a907660f641598399017e191a006c00b0e0a007432f93b9253a042c23a83dd024607a2004c00d002e0d9c382801d05a2006c01780bd0196008c3d981b10032020401580090e8e307444d40098046024c046808f0b26152c99a800902c624bc1d481ed0ba61fa2015c02f019606c400e8121004602ac452889b0ade06e200cc00d005e032c0d88dd30056006c05a801d0e0a1ecc06480c7002e0d9c00582d1003249343538699007e132c2018a46807f0324063840327e5006624a8023012602340158091011e117c25a88c500324cd4004c17702c600240f680af01d215dc390872924461c5c448873a8033429c8a08f1121823ffc81991471ef6037c0218311047e07e40818252801b005c6e9801d0cbe1abc2f8926b10421b340e4844f0032067431782e1098212fc3369417007e062c00686a90ebe023c28d403f8cbe4a8c24a85f10556007416881b3007e023401184b5264d00fe31f812c80331c1432f8dd30016005c00c86cd0be20aac93586af06ee0de40298995254600fc02a8f21015101569ee86ab0de21a840a480a0807f005c410801d24d6113c32f85f103921b346e986af007d014e00c83770be249ac22781c90d9a208400e86af005200fe9ff800d82220d4425a800c803317c40e486cd055620842e2926b003a1abc01f82e10052027c00c93ff00a643b41c18403018e0442029c9870e0e443c513853880330b0401f86cd0be21abc01181cf0b26026c0bf811127fd005e6e9865f002e097c370867a802f0064137870500160e8c2308dd3003a197c35783ff145243b49ff8023015202e400b926b00a625ac02a899512d2146c0d180a280ab17c438283a300aa045c9374055874643b400183450542430a029cc1526aa116c09d851b0b262ffc0be401787fe28a46a380550d9e21f400b404b8b7a4d5428d40198e0a002c1d184611ba6171482082930be6005e001819107fe28a402a90ed108a186487740098012373c796807d1e89003645f92f30fe9002e1e68705003a197c00b860d249a014c030800b05c21a7436486cd001a10ec8bc8b3b01ae19ec17286b4801b0e8c0018461079a4cb4318866d079200343f282a117c64324863901309422c9a006c00f0fc9002e00b805300c24934227865f0c1a07242d183cd1ba61c1400e85fb05a223dc03d84610116397c00c8c15015a06f4072867d07820f1419e89490d3a348c2cd919d030205bc0ba80e70112021c00681a50aae13e40058f4d00964032005c2850506061c614807700ea06b47b0902501be002a03bcf8f1f6a3c5c43b8479037624d203ac0751b9e36f460f8df880eb30a403b8075001648b47a2850b0d25022600e808881cf00742d180e70113022464c848281cf25242fd86430156061c142814d0226402c7a58e1501ce3b6a089c6c30c2e4d72056c3a30b2615b487e819081171c1403d866527da280203dc053002e493432f860d0dd60074357835300f6022c60a843f088227f41c5837d0052164c09d817c81170fec1a984170cbe072430683cd0dd61c1400e86af12d6022c1e3819b0236044c08687d503ba0d148e582f10601022e32f81bd0c1901ee1a9865f002e071c3064061879a374c030829306a6240a030c65f039249341e68dd300c2353491a83c1032a10ec18e40618cbe07249268dd3082e0182029c017249a116c32f81c90c1a168c1e68dd30e0a014c4ca807b011626740d28327014620ec202408b80f6005c00e889903a101ee00b80530cbe18341e6924d08b6072438289bb06b620040cd917f05d60b0c9c989950141014e00b924d08b6197c0e4860d079a1c1402989bb10020d6c0cd81bd22fd014e00b924d1132197c0e485a31ba61c1400e805300f647ec61b80ad080a06940e8407b802e226432f81c90b46374c20b88010116003403d408b834e04ba03dc65f002e183412e88990e0a01ec0c1924d089e4bcc0ed4053a49a116c00cc65f039218341e6819505ca051200bc65f0d4e00640a381bd0032022c353801708c2481c1e6932d1002069c00e80b7001a4ffa00bc6a70be2006409c86990be61bac35786a5028e0b0c00b846100a6166c8ce81770cbe06f40a0c1750e61014e247801d0cbe0504137861100a611942c987470a0505060d093fe827317cc2f8848f01161a9c00c814705860f3434c86a50dd6374c00e865f0d5e005c09c81e3073211840a0919d037a1624542414183222c9c5b4874914c504e600e865f04de1844230805308ca04e48ce8191164e15b432186e28273007432f826f0c221194082844f0b2646cc0a98565003a4bcc4af89770e9224e2045c6a70032481c1e6932d0be217cc34c86a50dd6374c32f8cbf0cfe066c13788010c4618440148141233a072c00e85650cbe1844227819716b20412037c01d05e616ea00cc70503ca199406283cd0d4e4cb42f986a50b46197c8d9806f0032146c0d383bd12d60c0c61b861080df0f34353932d0d4a) (ReplayFast.packedGroup 6 0x96012800b154e009400d870515d200ae1ee8070804b000400d865b21722a9c0128189032100964f88aa710162e2200dc01b003a118401f8b83020e00942c7802b007a0f842da849a807f118401f898504ce006c0c780150bde3db45a2403f8056006c083858f09c626a42938a568057118400d802b15d2041c50f801d1a1a2b8a01ec98114aa46045a0403b88aa0052016c00112f5006e016800d06f600b48d9801b1a1a24da00dc02d0076006c09385ed0bfe276c9c3858909c626a452b401b80763e44529821125d6061499c85ff253a0d844c883d9003500ee015894f15c200ec035812718da2b5201dc02b005a003457184151a1a287a016c02d08c22df2016c461139d00ae015803b104200b201dd253005500b6016802b10722d82016c02b06da2a9c96189f0805711840158a5b0e0a27dc4f8402b922a163c006802b005a00ec5ad82ad130100ee494800d168100b649483a117f600540168a3b1d1a2d0c31d8c7d13aa0f4401d402d80562fec00a89150aca115497988b8805724a44bf8a5323020412012c00d14a9006e1a58a0d240e2682000c001142900160fa8a3e8003000435880050d5a1abc2338273003602540c6802388c209f200dc005002a006c6d08c130e72106c5ec87870045006e00280150d5e1ab4012827d17de33c439c84de802f11841b44005800a1bdc34a932d011a006c048802d209a4dec04b839b00360244016808d209a11840214005892a0014230802b01f203ec2668347007e0d9c00086af0d5a09cc13e8043176232a40b78163002d00ae230803d00a6118400283310dea1abc348868d0d2a1ab40008231005609cc13e804719d2015406a804b00ae18cc347804d02ca046202bc6ad0de60644a0c88b480ab118402986f504621ab4357802b008e14d4026821f171e19b431e819080a7118400286ad0e2a00f4000875515464cf40e0883f032100f6000803c80971bdc1cd804306820cec10c8221084d001623086f5000a08c401580470096013635780010d5a1ac42e08b6f167a14c44f5404b8d5e1ab4000827d0d622e3c5ca872d1abd011e3568bea80571abc356800104fa09cc37a8231067e02641658cd70cde010c20c839b19c2218403393b8800b001407a938f0d5e1ab4000827304fa33c467684eb17dd001601587150d221a3406c80050de64492021c6af0d5a09cc0b4403f80021c5435683a30d5e09cc66e895b274a23b41f08d44807b1abc35682bc8057144c10f4023895e35f200bcc570d6e309200ac0230056005c00a803d020e28d201ec02b007a2c1431480171232005201ec015002e00ac2c0803d0d361b2c93f84c3146900f600a8f43002d008e00a91c3002f005400b839f002e22dc00a4017802a005c9e188c70a4e228200bc02b146a005c2938ac0802f008c02b803d00562c1400b93b712c5005e0158b23002a1ab400b881d0b7e2c6a01ec929002900ee30a820080570054006802a805f1bac01d8098805726a402b4023801a005200cc09d10b1005e37d86f90dda005400b802304ce17ec13980190df61be437680150d5a21741b2927b0c7a047c686835f0d0e0d2c301844f08ae00bc01587550ce600f417185a109de13b483984e124ba381c01a8a8110ea1a0201ec0230df61be400a899b138a27344d682791a0e033c068809903a500be22b844f0046006401789c5066a01aa017c015019e034447c402ba0ae1be427484ef0cf6415417185111c0e271200cc02b0df61be43768015005e00f491c89cd003227dc51a403d8df61be437680150c7a005a017d3c3002900ae00a800d00ae1be437681fd04ce09cc1d0906480471bec00a86ed0df248e200cd2530029005e5b68056802b1184023801513a2005c00c805704d2008c04c819f00560da4233802f00c60562017d3cb0a66159460b402b8d620e544124023802a274400c805704d2225200cc029002f005c51b8015069a4ab44e8401792ca00544e88263002e2b1444a801513a2066468c4017802a2744131890712c9005600a80170052224c02b4017802a2594547834f23ca2c2423a8433158900561b1800b00ae25949db8c2d1611004e0068b36801f05dc00740118ff2004c0588eea801b0044494800d17f60e84026859a802346cc32d81151a161f14006c00b00221a642cd80150cbe342c07b800d1ba617c407e919d0282005a00ac0110d3246a2006c0110be217cc303800d03564cca006c011001a342c30380850cbe28042f88705083e2f848d981d6801b004434f8699001a342c1779277233a00742c485ba801b004434f865f0be21a9438286af0bf611dc00a9277001619f40118607001a2804025808f030a2ffc00c81a30aae203c28984f1266603dc09091d9030d008e6e9865f0c220d240f3401580221a9437e85a5002217c432f8a0125fa144433840118cbe18345fa91b3002a0074015802300161c1432f924d002e374c01e91a908b60ffc34d86c901fa280442291250b7a151c5ff8011098a00ba008d1a9099a1b7400182750546004201ec05d19fa46240798a010a36107c0d440158056008c00e85bb0cbe1c1401191b3007a002c00a87bc807b46a403788ca8057197c01588cb122500ae92682f301ca197ca00801d0a92153427182030e8e23e2011c00b249a46cc382801707fe00ac27191690046116c5008845099a)))) (q (q (ReplayFast.packedGroup 6 0x2e2a0c1c2670085060604f81090aa105fe0b2816314c905f60bb9108802b125c00a417b894200520bcc49f002905de251801482df129c00a4169895200520b2c6430029058e324801482b712e400a401b8b4e006a0acc5ab0035054e28d801a82a3069c00d4141833e006a09dc5b3003504262d8801a820716bc00d40fb8dd2006a060c00d018103d60068b631b820162079c0010bce008c30040ef898e03bc00a40d980b227cc93d4009801a0022063c1b7002902561a7834d018d01de954805880bb01dc02e80a680ef1c141e6865d00ee03d417e8303012a0cf419880f301b21ad435483bb0b46146a06cc0d90b46054207bc085022503d638283d900ba0974052800b01ea01dc1e6865d105a03ca07ac0011d9201ba079c05d03fd03661ec835322fe10340c280b90216070a037c06f020903462d981fe80ef002c0688331014a01741ec80d90e0a0004206863d022a03742e0807681b3002c42e800081a302941de82b300160004055801b196e315433084d1114e16a2055c00b0002029403dc2b311f501be03585ff01590176286865d079a01bc00d86eb027a017400e80ab0e0a034406a83fb041608241d185e101b203cc03d8437118a213c0bc40f397e6005a06cc65d079a01bc92e40d1868a19741e6805d064e1c14202841701b2197400e800110ba007400086750cda032631e80dc81571434055833107b20324382840d00e1032601685d9000d02ae382865d040a2f82053cc2d03fd01c608a85c10081011e38283d50cba01c405380a9008e052a054c5c1022901c61ea8071008e046c053cc9703fd023600483d50119029605480a7020602ac08480a500560322052c0a5015604242dc802d015102ae05381030152029423a80c905520502054c0a7020602a408480d1015603d4066c21125cd02ae0538103003a006400040a9815203cc00d40a9814a03440ac8c970191029605580d1014e0334081810901e6006c23a80c9015203ec066813b014a47c2055c0cd04c602aa066c0a70206033407b83e102a625e406840cd82a60344079801b014e040c0ac80c907fa03320acc0a727f2040a0a9c0f300361ba4030814080c7084403140f38b8e03ca000c46100010536230856680131184004414b88c24ee2032c46100c901e6230807880bf118402f414988c211fa0a2c46106510506230930e827711843ed412388c2048a085c461021504e623093d2826f11849d040bb88c202ea097c46120cd04b6230888e8257118459e412188c2294208dc461153d04662308a7e822b1184578411388c22632088c4611255042623089988207118457d40fb88c22d5a07bc46114d903d62308b9481e711845ba40eb88c22912074c46113bd039e23089f881bf11844e140d188c22812067c46114c503262308ab4818f118450b40bf88c22a5205ec46110d102e62308958816b11844a540b188c227aa057c46112f902b62308972815711845ab85ef133102a62d7802c814f1c142308a050152000413480a724f62ad2054c461003a4c3a053c461014e2e5400e84610152000450280a7172a02ac00a862d08c22d5c3ed82608157114c32492748153118400080a7172a0fe42db877f04b1029e2308a050b9a02644cc80a71a320acc1319312814f1184536846113ee2812051c461003a115c00040a1a512006a04fc52b0035026e00a816f001e11ea04bc94d024e371a048c45f24be016c2fb408d9da60302045c11f0113034400d40878b4a006a03ec84b00350006000856a80c7264499c4001a622018c57b90030002264c03e85af00c608c457b407d96a60da49da406380fa4c42000c063000201f457b40018002018e031808701322ac2031c1b300c5021628c801480031024000808513fe27dc534400188120214534834d05a208bc2db85cd0366000432e8cdf0686018c1ec87990f121b0469c8cc301d60dc41b781ef0616064c10b408595ee022457b822f010a21545584089845e0e6c92b4087814e49ea042cb99074a0f4c04283470f760732042c9ff05720f940c283b28107491c00d407d8b5e01f401689ff014e33cc4838a69070a264a03ecab1081211b44bc89ff0b5e1ba49f3820f00c2264c3b785dd25b615945a9836925e5018e091865d00c501ee87985991fd501d6229801480832b7403a8ad900ee010442e40778bd201c4364807704ce180a03bc45708a601ac8db801480eb0034038c46115bd0006000871280df000425b406380020f9a030c00108e1017600093ca80af00045d3405380023fb2026c0010dfd012e9748281246a0a3c13880c3053900fe1a393cc804b34cc16983ac803700fc0258ad5004a006c2e0891915c100fe02b8025007e24a49978104807f013400a84510a6e009400d83d300a6089c1d0842d007e119c1a18e8d04e607dc041826720b9015e01281b500350156280801480a70094929804b004a041c5b88ae0809b00fc0128bfb00a601340258a1f004a006c2c891a909c61a6c5728d63026e139a029c72f00490136025802517f62b8a025c527004a46cc025802504ce006c021844f08ae2c7451d404b804a0034025906d16ed012e01289190035011e1ee81e8807f0034012c461004a2e0c1338025170600fc2298043a866180a01fcb89004a2e0c2f4801500360d947648603023e2d14227858705f100f62298f6d0029) (q (ReplayFast.packedGroup 6 0x2e008800b0082000400e80a88017000400e800b0052005c004809f021200ac00c801b0226113c04e808909e6047c268818b0385006600485c100460194057844f01164ce200bc02b0052002c00b803f06ca0cd497382e3037603da00bc0090212027c0128001113202dc2fa85f301c6191400c80168053002c0048109013e00940608000804b023c049400b800200740974001806e171c0058025031e000405880670235009601b85c7007a002c00080b100ca2162005c011001600a401b80430b8e009408d40438022002c01e80370b8e010a014c0090052011a01bc04b00a600440058009027a00da025c0090096014e02980371eda0022029c02b0002002404f81091ae5012e07d890e804b00f423a80250cba048a01ec011007a002c0318118807b004406f80010012012c01e814680970044038404387ba046a014c0e1001100960128011000200244bc80410172171c2e0809d022a00f402f84d109e90096008800901be044420785ff041e4b6c07340118012400c00840238b82019427b401b8312044a008c009014e004402180952559004601487050046009400d80430d9a00441988835014a168416e82b90169004600d802900121c1413980250096010c36685870736151400889a703290096382802900460092025c029006f00040b18075033500a600d865b00121c142e292b911fe00a493585f10392012c620827105c219d402b869b0cda319409781090255006e3828037001201bc00d8053239a024402d854b0135016e01b800900a6473400d80910cb6016c62086bb018e045c26d93cc80a7002401b801d003604bc08480090cb6014c05b802901fe005a01fc2630325006e00d91cd010d006e01b80090cb601e422f8465049a42a42fa803f01fa020433e87f10af2006a043c0370012196c03c845f00523104351824f01ca015c00dc0370012196c037807908be00a400d867c80af0f2c02981990211006e12d80090cb600740978109013e006c21080570f5d01e6004801d00f101be03780dc80f304bc044406f8012196c09f816480bf027c043403781ba0004064870501e5006601b81510035005e084809f021900260048705002e017c04c8019028202fa00cc05f00121c1400c80fb0276101c052800100463b2200cc01700be026400c800907360254382835f04ba008c85485e50175017e004801900be0e6c004870500de0484636819f01d501be00b80090e0a039c4fb80ce80bf0024382801902920e6c4fb81448033005c00c82630012010e382802b82f6039a00cc02b00121c141b28019029227dc95683cb028a0d2c4d380a50d9a0682015c017004b026493d814a803349ec0c84017802e0026004804300be00ac00c834f24f601bc01280e880df49ec1a7806f231600940a6406f804a02c202fc04300be0344050814a80bf00ac00480430032017c0378105019a02b2037d3b502a6044a015c0430056002c0a5402b8056049c004402b8016010c00480bf027200ac0374043803200740008d270149002602181190012018e6e080008013010c08c812d2586037c02085c70011010e0358019001601042908043003a145c08a404381be000413480428033006403180df001601e403540638032018c06880a125860462031c01905a201ac085804118da045400e802306c9006600c80d10142018c05f83dd005625e4074406380320344050806300f319742278457000249ac30880dd1036029409b80bd02620022031c01901a202840318079000200ec0ea80d880f30344050801d00f102861e780a080c7173404c844f00c649ec2e0811a80c7097409480228033113c0aa801901460564031817b8b8202c2031c06302a5028e051801882b3044c07385310bde000412e81288033055407480ad019a041400e8019000105560058155017e11d4056415580160554093819118da046a093d29d0cba049a0aac00b0cba055494e8127824e0f74091c12303d105560c88059003a1d44000414784ca067200cc0e900d6006405640a18dd649dc0c74009801202840aa4063824e018a0a0c18d24f504f604f81090b0e06042a78459021b043400d412b903e0562090cf91024101ee2e380ec80bb01740b4817b1c7101760be8e3c801704f402e8141028e1aa490381850016054c2e0812b15ea0102005c14100f602ac0058001027a068a0a3c00b0002050403d80ab027a051c0d1c113276e04120a3c141028e054e2e080ae828f170402082110b46054c0c281bf025504f603d80a70157040c016407b80ba01ec1a980ab028d01ee03d8185014a050409e81a323aa456209ec3cd0dd604f4053407b814a01740058001079a01ec1e241a3828a149c08540bb93da02ec34541a1972203720cfc9f701d106766af80a4833700047f480a4821b043440f878f10bd06660188359230e092c3449316832f16fc4f9419584f6095c1664193810a039a0c8c0b5024e02fa068c5b701a1063e0c780988127024c0ac418f8002050412c856526d1026604c81418dd601840058001014a17a4097813b02820f3c02e83c30d5205642688cb0826b043498b40e1826a239405280e10a3e19e404f40178726005a039c0730e55005e801823b003a1c14000802302c6005c302418d84c603a2043c109010d062e0c2815883133b840734187801a05940b180ed0b82) (ReplayFast.packedGroup 6 0x1332007c057018d001634d8057011100060178025000201ec04b800500de006c0c0811f001e1d44049401b80020014037800f0b8e0272007c07b1921000602b800b01121a6c03f80010aa10016007809f25b6003c04f804d0009003e037801b005600c400180ed0066000c026800e806701644858a488063006c96d8059149200fc48580ec8057006c02080ed00564b6c52486c1234100ae03d80048037006c012c0570009003e025800f0055006e03780570b8e4b6c03e8185192201da00cc019003601fc011808d0aca015c0128527004201ac01d918a804b006c02180190a4e007e034801d8b82008200dc0190036004429380648037343400cc0110032004e53280430026297200cc011002e00640bf885c803303b40998007808a001a00bc04300fe023413381631e3a4b02008c02f0022198c00b80090c7a299a00bc0110cc6002442e8a6680230a141a686bd0e0e0dba002c0050016011c2a840018022000200ac16b0001003e0b88000800b059c0004003800205d40114001805e006402280310002006400d81610146055c0298057001e0024001803d000a04ec04c82730fe1000e01880010032006c0018d2302ba055c0b0805300ae002400a81df000a005c04d40158fe250d43f2400f891e124401980d5029d003609d8098800300c400c80450002002400688bb00320024052801c801b000400487f1052a0a4c06b80350f7e00da000c01900ae0004007804502da05cc0048467001a0214082801f0186031407c8091052a124400a8003013e01b40418457014e009200fc01900ae0004007804502e61ce40048467010a04140d9892d0102007c01c8293000601b422b8fa320323bc482e81ef04ca2fc2042c0850019003e00c8057001200040078f9101371d4405680138b82292a007c0af0062000408f809b000b000c00c80b1002600140bf803b001e43dc67f87f081630a1407685c1035d026e00082950526030c04d801f25c902be0228018815b3e4452e4015a1c6005487240a980161542053d0e3218a102c80c402b814e00ac0ad81791c7d029e721911302de4472015ce4502ee4452012c02b004900066898000814b043c00040a380561e72050c02b0cc9027e01581d8813b00ac0e2409b8056214a04ccd010001025e1798000812b090c000409380560fba048c02b23f5023e3f68000811b46a4000408b80561d6a044d19d0001021e365800080ff1b24000407b8b0a000203cc02b12a101d60158aec80e700ac4aa406b805601aa038c02b12a501be01583fe80d300ac575406580562bca031c02b144901760158a2280ab00ac4df4051805626f2026c581000101263e38000808b164400040418dbe0002009c013126500860158040801b00041358001236600ac006802121f6144c332910a8043008400680c5125a0172006c001001a0004022800300d2008400c858919fe22ec13990f522f20b4487d8055086205840b6873902e601447d38f5b1dea407413b81010092306411c8072808b00040108e8d000246cc94b4021800200340009061004200642c789f30b8207ca010d06100320b4401090c9008a3bd417d82a51c7205840b681731f4e3d6c80e8c1f06ce48d414c8002808b1ce41528e388043000400c8d5500423bd439c82f705ea07ac001831f009a3a3414880f1006a0072010c00105a2418400c80451d1a0d1419e806302c205b40b9833701023e9c7ad901d21ea007c010810118320a44247872b000643ec21880da80c7000400c858903d6000c1488035024a007202dd0771c1605bc83840578b120002029c58f0001012e00591c70711011e72c8000807f267c0004013802600fc2e081048087470c000403f802600042e381030b1e176a017d1b30001004e0178013000100be015802f020a01ac01f8527147100fe0838000805f00ac000806b0422205c51c86cb2352058c42e402b80020e84000800d000208ec5fd8031005e00ac0218705008e00fc0b280ed131e2d3c1568b8a808f000411d802b13e607cc4a68c6d0056025a021c0430e0a09ca021c00104ce2fec021802b08ce4172021c00117f601d201fc70504e6419201ecdc51eb205a47ae4037891a0152017c00124a607ec382800d1d1a245c13987f100020f4c113842d068e07ec19092530e0a00dc48a873902da0dfc112802f119900de5fd800080633a34000402b92520002014c18700010076247805480370a5414980d30062053a00bc28500f5002e00085b5233a1b2c364869d0d3645a42dc86fd0df22454006800b002e00ac0b8815f03c24bf433e801b03e21ad41ff801d183a3244014823c8017000437c8915001600ac03f92fd24c900ae000800b233a1b2437c8675099a144c3d140298c7a0fba005c001233a1b2437c868300161be436b80ee804b01045758a21042a2bb2011c4e30001006e00084e30df2005c08e86fd0df20c1400b801b066e002a00dc0010df2105400b84e3021216d448a84590036199433a8845000213340af800d0046307442e88f48047000420a89150046050c64880410a4e2922011c001001a138c48a80230b8e01041f08a4a804718f403d401b8002138c00d401d800224540ec814301e9006e37c9124803345a400040178002154c8b4919d0d921de4008c16b018d002e000919d0d92031a004c00d0003002c000808d0011))) (q (ReplayFast.packedGroup 4 0x12006c03b030500060008a40800b002c00940038006001401080490016170403a4005800201ac005808f012a018c8c081d500e5000e001800d001600bc0218d0d00c5000e000800d00d600ec005801d00ea008c2b28003001e01e41438004801f00049db806a800700040058075000601ac028854325e60a1c08f806700f2020c02c400d80160194021801e801700bc005800f001a26a4004805d050a185400a800503aa004200ac3d50cba0014059804f00c200462df8068801f0024000800f001a01ac4d4918100e1003e00689a9001d003600886bd0012002c4d4935f0e1200bc1ef8a4b26be00242e085c701562972005c9a90012003402a800b005e2692006c9a9001a0024131802f003627dc00a401b805e098c4d4800919e6017200ac907127500360048015001a00444d4802f274a269493d8335142247041e783d906be0d2c1e082b305b9003e004800e802b00244d4800d001f00bc02e400d802226a49af800913ee0152005c01126bd001607d800c800300fc58380050002015c00a80a88003006c00780010012009c005802d0049009e02b804a804b015c014819704e6016a005c0570015006e0078005000201ec00580890a9e274c2a880870d3a11643d184cd019603540508845004e04d45e9808a801f017c8fe800f00f6) (q (ReplayFast.packedGroup 1 0x1c00040058a4e297a000c009000200bc002800300324d7a000c0010006149c01780168003000c005800d005e149c000400d805e000c00c800d26be) (ReplayFast.packedGroup 0 0x8049000e00240178003001603b42e08004800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41528 : (runProg 6 (evenMask 217) (s41528,get4 s41528 0) p41528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4206,Z7398,(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R Z5303 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1602 u127 127),Z6070,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6796 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z190 u84 84),Z4443,Z7582,(R Z190 u84 84)⟩,⟨(R u20 Z922 20),Z5522,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1790,Z6236,Z1790,Z1790⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4665,(R Z7753 u28 28),(R u1 Z389 1)⟩,⟨Z1126,Z5665,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6408,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R Z7017 u104 104),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u76 Z597 76),Z5030,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1376,(R Z5824 u117 117),Z1376,Z1376⟩,⟨Z2280,(R Z6634 u104 104),Z2280,Z2280⟩,⟨Z3548,(R Z7178 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4318,(R Z7456 u104 104),(R u65 Z23 65)⟩,⟨(R u76 Z790 76),Z5436,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1646,Z6110,Z1646,Z1646⟩,⟨(R Z2635 u179 179),Z6820,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z287,(R Z4498 u117 117),Z7619,Z287⟩,⟨(R u20 Z977 20),Z5559,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨(R u121 Z2959 121),Z6920,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z447,Z4927,(R Z7790 u104 104),Z447⟩,⟨(R u71 Z1163 71),Z5687,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6460,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩,⟨⟨Z637,Z5214,Z637,Z637⟩,⟨(R u76 Z1439 76),Z5958,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,(R (R Z6682 u104 104) u116 116),Z2330,Z2330⟩,⟨Z3692,(R Z7246 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4371,(R Z7499 u116 116),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),Z5468,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z6148,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2675 20),Z6850,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4590 u107 107),(R Z7683 u116 116),(R u71 Z320 71)⟩,⟨Z1049,Z5593,Z1049,Z1049⟩,⟨Z1848,Z6326,Z1848,Z1848⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6938,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4964,(R Z7828 u116 116),(R Z515 u12 12)⟩,⟨Z1222,Z5762,Z1222,Z1222⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6528 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7077 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5243 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1495,(R Z5992 u28 28),Z1495,Z1495⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6733,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3854,Z7293,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z87,Z4404,(R (R Z7526 u28 28) u104 104),Z87⟩,⟨(R u26 Z873 26),(R Z5490 u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1753,Z6192,Z1753,Z1753⟩,⟨Z2825,Z6870,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R Z7728 u116 116),(R u7 Z337 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5625,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6366,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6972 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4996,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z5794 u107 107),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u47 Z2207 47),Z6576,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3469,(R Z7143 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z700,(R Z5277 u107 107),Z700,Z700⟩,⟨(R u63 Z1560 63),Z6032,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6765,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨(R Z4088 u107 107),(R Z7333 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R Z7413 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z5421,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨Z2605,(R Z6801 u104 104),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4453 u117 117),(R Z7590 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5526,Z943,Z943⟩,⟨Z1803,Z6244,Z1803,Z1803⟩,⟨(R u57 Z2947 57),(R Z6899 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4675,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5670,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6422,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7025 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨Z1384,(R Z5833 u117 117),Z1384,Z1384⟩,⟨(R u76 Z2284 76),(R Z6648 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3611,(R Z7192 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4334 u107 107),(R Z7472 u116 116),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),Z5441,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1656 u128 128),Z6118,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2657,Z6832,Z2657,Z2657⟩⟩,⟨⟨(R Z296 u102 102),(R Z4555 u107 107),(R Z7633 u28 28),(R Z296 u102 102)⟩,⟨(R u20 Z986 20),Z5566,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1828,Z6294,Z1828,Z1828⟩,⟨(R u121 Z2963 121),Z6924,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4933 u117 117),(R Z7801 u116 116),(R u26 Z460 26)⟩,⟨(R u71 Z1171 71),Z5693,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z7063 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z646,Z5220,Z646,Z646⟩,⟨Z1461,Z5966,Z1461,Z1461⟩,⟨(R Z2345 u111 111),(R Z6696 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3729,(R (R Z7255 u28 28) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4384,Z7503,(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z5474 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z6162 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2682 20),Z6855,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4595 u107 107),(R (R Z7692 u28 28) u104 104),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),Z5609,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6334,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z3046 121),Z6942,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4975 u117 117),(R (R Z7844 u104 104) u116 116),(R u76 Z520 76)⟩,⟨(R Z1229 u84 84),Z5769,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,(R Z6538 u28 28),Z2173,Z2173⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z680,Z5250,Z680,Z680⟩,⟨Z1499,Z6000,Z1499,Z1499⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6741,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z4055,Z7298,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4416,(R Z7541 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u26 Z882 26),Z5497,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1760 u102 102),Z6202,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 Z2842 63),(R Z6879 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4635 u117 117),(R (R Z7736 u28 28) u104 104),(R u7 Z341 7)⟩,⟨Z1105,Z5630,Z1105,Z1105⟩,⟨(R u38 Z1925 38),Z6374,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6981,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),Z5013,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1355,(R Z5800 u107 107),Z1355,Z1355⟩,⟨Z2244,Z6588,Z2244,Z2244⟩,⟨Z3475,(R Z7150 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z704,(R (R Z5281 u107 107) u117 117),Z704,Z704⟩,⟨(R u63 Z1568 63),Z6040,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2512 57),Z6773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4096,(R Z7353 u28 28),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4233,(R Z7429 u104 104),(R u1 Z15 1)⟩,⟨Z774,Z5425,Z774,Z774⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6088,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z6808 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R (R Z7595 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),(R Z5542 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1816 u107 107),(R Z6256 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2951 121),Z6904,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4687,Z7770,(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),(R Z5675 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6434,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,(R Z7032 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z623,(R Z5043 u117 117),Z623,Z623⟩,⟨Z1389,(R Z5843 u117 117),Z1389,Z1389⟩,⟨(R u76 Z2288 76),(R Z6656 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3645,Z7203,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4342,(R (R Z7481 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),Z5447,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),Z6128,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R Z6839 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4563,(R Z7655 u104 104),(R u7 Z306 7)⟩,⟨(R (R (R u20 Z994 20) u28 28) u148 148),Z5575,(R (R (R u20 Z994 20) u28 28) u148 148),(R (R (R u20 Z994 20) u28 28) u148 148)⟩,⟨Z1832,Z6304,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6928,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,Z4954,(R Z7811 u104 104),Z473⟩,⟨Z1182,(R Z5703 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6492,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7068,Z3376,Z3376⟩⟩,⟨⟨Z651,Z5228,Z651,Z651⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2380 126),Z6714,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3753,Z7261,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4391,(R Z7512 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z5479 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1723 38),Z6172,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2738,Z6859,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z329 71),(R Z4602 u107 107),(R Z7713 u104 104),(R u71 Z329 71)⟩,⟨Z1076,(R Z5613 u117 117),Z1076,Z1076⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨Z3071,(R Z6949 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z573 76),Z4984,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R Z5775 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,⟨Z3428,(R Z7116 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z687,Z5256,Z687,Z687⟩,⟨(R u126 Z1541 126),(R Z6010 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2461 47),Z6752,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z4068,Z7303,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4429,(R Z7550 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z5511,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),(R Z6214 u104 104),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6886,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4644,(R Z7741 u28 28),(R u71 Z361 71)⟩,⟨Z1114,Z5636,Z1114,Z1114⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R Z6382 u104 104),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3199 126),(R Z6993 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5017 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5807 u107 107) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2250,Z6602,Z2250,Z2250⟩,⟨Z3505,(R Z7158 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5290,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z6048,Z1580,Z1580⟩,⟨(R u121 Z2535 121),Z6782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4108 u117 117),(R (R Z7360 u28 28) u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R Z7445 u28 28),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z5431,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,Z6100,Z1637,Z1637⟩,⟨Z2620,(R Z6813 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u38 Z263 38),Z4486,Z7601,(R u38 Z263 38)⟩,⟨(R u20 Z971 20),(R Z5552 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1820,Z6272,Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z6912 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4703,(R Z7782 u104 104),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5681,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u38 Z2041 38),Z6448,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3324,Z7054,Z3324,Z3324⟩⟩,⟨⟨Z629,(R Z5052 u117 117),Z629,Z629⟩,⟨Z1393,(R Z5858 u117 117),Z1393,Z1393⟩,⟨(R u47 Z2310 47),(R Z6668 u116 116),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3663,(R Z7228 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,Z4352,(R Z7491 u28 28),Z35⟩,⟨Z811,(R Z5464 u107 107),Z811,Z811⟩,⟨(R u1 Z1678 1),Z6138,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2668,(R (R Z6843 u28 28) u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z4572,(R Z7673 u104 104),(R u7 Z316 7)⟩,⟨Z1032,(R Z5589 u107 107),Z1032,Z1032⟩,⟨Z1836,Z6314,Z1836,Z1836⟩,⟨(R u57 Z3021 57),Z6933,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4959,(R Z7821 u116 116),Z484⟩,⟨(R Z1206 u56 56),(R Z5756 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2151,Z6512,Z2151,Z2151⟩,⟨Z3384,Z7073,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨Z1484,Z5982,Z1484,Z1484⟩,⟨(R u126 Z2393 126),Z6724,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3793,(R Z7281 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R Z7520 u116 116),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z5484 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,Z6180,Z1740,Z1740⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6865,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),(R Z7721 u116 116),(R u71 Z333 71)⟩,⟨Z1088,(R Z5619 u107 107),Z1088,Z1088⟩,⟨Z1885,Z6356,Z1885,Z1885⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6962,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z577 76),Z4989,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R Z5789 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R (R Z6562 u28 28) u116 116),Z2193,Z2193⟩,⟨Z3445,(R Z7130 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z693,Z5271,Z693,Z693⟩,⟨Z1553,(R Z6022 u116 116),Z1553,Z1553⟩,⟨Z2493,Z6758,Z2493,Z2493⟩,⟨Z4076,(R Z7322 u28 28),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4435 u107 107),(R Z7568 u28 28),(R Z163 u12 12)⟩,⟨(R Z915 u90 90),Z5515,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1773,(R Z6226 u116 116),Z1773,Z1773⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6890,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4655,(R Z7748 u28 28),(R u71 Z366 71)⟩,⟨Z1121,Z5645,Z1121,Z1121⟩,⟨Z1977,(R Z6394 u116 116),Z1977,Z1977⟩,⟨(R u126 Z3207 126),Z7003,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5023 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨Z2259,(R Z6610 u104 104),Z2259,Z2259⟩,⟨Z3522,(R Z7166 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5296,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1585,(R Z6062 u28 28),Z1585,Z1585⟩,⟨(R u121 Z2548 121),(R Z6791 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4196,(R Z7381 u116 116),Z4196,Z4196⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,Z7399,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z5305,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1603 u127 127),Z6074,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6797,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z194,Z4444,(R Z7586 u116 116),Z194⟩,⟨(R u20 Z924 20),(R Z5523 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1791,Z6238,Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R (R Z7754 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1127,Z5666,Z1127,Z1127⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z3229 63),(R Z7020 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z598 76),(R Z5032 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1378,Z5826,Z1378,Z1378⟩,⟨(R u76 Z2281 76),(R Z6636 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3550,Z7179,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4319,Z7457,(R u65 Z24 65)⟩,⟨(R u76 Z791 76),Z5437,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1649,Z6112,Z1649,Z1649⟩,⟨Z2651,Z6822,Z2651,Z2651⟩⟩,⟨⟨Z290,Z4506,Z7622,Z290⟩,⟨(R u20 Z980 20),Z5560,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1825,(R Z6286 u116 116),Z1825,Z1825⟩,⟨(R u121 Z2960 121),Z6921,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4928 u107 107),(R Z7792 u116 116),(R u26 Z450 26)⟩,⟨(R u71 Z1165 71),Z5688,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7060,Z3352,Z3352⟩⟩,⟨⟨Z638,Z5215,Z638,Z638⟩,⟨(R (R Z1442 u84 84) u90 90),Z5960,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,(R (R Z6684 u104 104) u116 116),Z2339,Z2339⟩,⟨Z3696,(R Z7249 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4372,Z7500,(R u1 Z40 1)⟩,⟨(R u1 Z827 1),(R Z5469 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),(R Z6150 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2676 20),(R Z6851 u104 104),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4591 u107 107),(R Z7688 u28 28),(R u71 Z321 71)⟩,⟨Z1051,(R Z5594 u117 117),Z1051,Z1051⟩,⟨Z1853,Z6328,Z1853,Z1853⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4966,(R Z7832 u116 116),(R Z517 u12 12)⟩,⟨(R u120 Z1223 120),Z5763,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6532,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5245,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1496,Z5994,Z1496,Z1496⟩,⟨(R u47 Z2408 47),Z6735,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3866,Z7294,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4407 u117 117),(R Z7527 u28 28),Z88⟩,⟨(R u26 (R u20 Z875 20) 26),Z5492,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1754,(R Z6194 u28 28),Z1754,Z1754⟩,⟨(R u63 Z2836 63),(R Z6872 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4628,(R Z7733 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5626,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6368,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z3120 u128 128),Z6973,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4997,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z5796 u107 107),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u47 Z2208 47),Z6580,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨Z701,(R Z5278 u107 107),Z701,Z701⟩,⟨Z1564,Z6034,Z1564,Z1564⟩,⟨(R (R Z2506 u104 104) u128 128),Z6767,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z4091,Z7337,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4228,Z7416,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z5422 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z6082 u104 104),Z1614,Z1614⟩,⟨(R Z2607 u116 116),(R Z6804 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4455 u117 117),(R Z7591 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z5527,Z958,Z958⟩,⟨(R Z1813 u107 107),Z6248,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6900,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R (R Z7762 u28 28) u104 104),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R Z5672 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6424,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z5038 u117 117),Z618,Z618⟩,⟨Z1386,Z5838,Z1386,Z1386⟩,⟨Z2285,Z6650,Z2285,Z2285⟩,⟨Z3613,Z7193,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4336 u107 107),(R Z7474 u104 104),(R u65 Z28 65)⟩,⟨Z798,Z5444,Z798,Z798⟩,⟨(R Z1657 u128 128),Z6120,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2658,Z6833,Z2658,Z2658⟩⟩,⟨⟨(R Z297 u102 102),(R Z4556 u107 107),(R Z7643 u28 28),(R Z297 u102 102)⟩,⟨(R u20 Z989 20),Z5567,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1829,Z6296,Z1829,Z1829⟩,⟨(R u121 Z2964 121),Z6925,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4935,(R Z7806 u116 116),(R Z462 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5694 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6480,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,Z7064,Z3372,Z3372⟩⟩,⟨⟨Z647,Z5222,Z647,Z647⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨Z2346,Z6700,Z2346,Z2346⟩,⟨Z3732,Z7258,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4386 u107 107),Z7504,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z5475 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z6164 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2686 20),Z6856,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4596 u107 107),(R (R Z7695 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R Z1073 u117 117),Z5610,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1868 u116 116),Z6336,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3048 121),(R Z6944 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4977,(R (R Z7848 u104 104) u116 116),(R u76 Z522 76)⟩,⟨Z1235,(R Z5770 u117 117),Z1235,Z1235⟩,⟨Z2177,(R Z6542 u28 28),Z2177,Z2177⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩,⟨⟨Z682,Z5252,Z682,Z682⟩,⟨(R u126 Z1530 126),Z6002,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u47 Z2423 47),(R Z6743 u104 104),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z4056,Z7299,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R Z7544 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u26 Z884 26),Z5501,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1761 u102 102),Z6206,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2848 u56 56),(R Z6883 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4636 u117 117),(R Z7737 u28 28),(R u7 Z342 7)⟩,⟨Z1108,Z5632,Z1108,Z1108⟩,⟨(R u38 Z1928 38),Z6376,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5014,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,(R Z5802 u107 107),Z1358,Z1358⟩,⟨Z2245,(R Z6594 u116 116),Z2245,Z2245⟩,⟨Z3498,(R Z7153 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5283 u107 107),Z705,Z705⟩,⟨(R u63 Z1571 63),Z6042,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2518 57),(R Z6774 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4100,(R Z7354 u28 28),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4236,(R Z7434 u28 28),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5426,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6094 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),Z6809,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4478 u107 107),(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),Z5544,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1817 u107 107),Z6260,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2952 121),Z6905,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4688,(R Z7777 u104 104),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6436,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨Z625,Z5045,Z625,Z625⟩,⟨Z1390,Z5845,Z1390,Z1390⟩,⟨(R Z2289 u107 107),Z6658,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3647,(R Z7217 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4343,(R Z7484 u116 116),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),Z5448,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1666 1),(R Z6130 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),(R Z6840 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4564,(R Z7665 u116 116),(R u7 Z308 7)⟩,⟨Z1023,Z5579,Z1023,Z1023⟩,⟨Z1833,Z6308,Z1833,Z1833⟩,⟨Z3018,(R Z6930 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z477 76),Z4956,(R Z7813 u116 116),(R u76 Z477 76)⟩,⟨(R u20 Z1187 20),(R Z5753 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2128 121),(R Z6496 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z5231 u117 117),Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5976,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2384 126),Z6715,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3754,(R Z7273 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,Z7513,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z5481,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1724 38),Z6174,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6861 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4603 u107 107),(R Z7716 u116 116),(R u71 Z330 71)⟩,⟨Z1077,Z5615,Z1077,Z1077⟩,⟨(R u38 Z1876 38),Z6350,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3079,Z6950,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z574 76),Z4985,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),Z5777,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2186,(R (R Z6550 u28 28) u104 104),Z2186,Z2186⟩,⟨Z3430,(R Z7123 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z689,(R Z5268 u107 107),Z689,Z689⟩,⟨(R u126 Z1542 126),(R Z6012 u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u47 Z2463 47),(R Z6754 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z4071,Z7308,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4431,(R Z7552 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5512 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z6216 u104 104),Z1765,Z1765⟩,⟨(R u120 Z2908 120),Z6887,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4650,(R Z7742 u28 28),(R u71 Z362 71)⟩,⟨Z1115,Z5638,Z1115,Z1115⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R Z6384 u104 104),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3204 126),(R Z6995 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z590 76),Z5019,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5809 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2253,Z6604,Z2253,Z2253⟩,⟨Z3517,(R Z7161 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5292,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1581,Z6052,Z1581,Z1581⟩,⟨(R u121 Z2541 121),(R Z6783 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4115,Z7364,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R Z7446 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z5433,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1638,Z6102,Z1638,Z1638⟩,⟨Z2623,(R Z6816 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u38 Z265 38),Z4488,Z7612,(R u38 Z265 38)⟩,⟨(R u20 Z973 20),(R Z5554 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1821,(R Z6274 u104 104),Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z6915 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R Z7785 u116 116),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z5682,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,Z6452,Z2048,Z2048⟩,⟨Z3325,Z7055,Z3325,Z3325⟩⟩,⟨⟨Z631,Z5210,Z631,Z631⟩,⟨(R u76 Z1426 76),(R Z5864 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z6672,Z2313,Z2313⟩,⟨Z3689,(R Z7233 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u117 117),Z7494,(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5465,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6142,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R Z6844 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),(R Z4576 u117 117),(R Z7676 u116 116),(R u7 Z317 7)⟩,⟨Z1038,Z5590,Z1038,Z1038⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨(R u57 Z3022 57),Z6934,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4960,Z7822,(R Z491 u90 90)⟩,⟨Z1210,(R (R Z5757 u107 107) u117 117),Z1210,Z1210⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6516 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨Z663,Z5239,Z663,Z663⟩,⟨Z1485,Z5984,Z1485,Z1485⟩,⟨(R Z2396 u102 102),(R Z6726 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3823,(R Z7283 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4399,(R Z7522 u28 28),(R u65 Z69 65)⟩,⟨Z859,Z5486,Z859,Z859⟩,⟨Z1741,Z6182,Z1741,Z1741⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6867 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z334,(R Z4616 u107 107),(R Z7723 u104 104),Z334⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z5620 u107 107),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨Z1888,Z6360,Z1888,Z1888⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6964,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z578 76),Z4992,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),(R Z5790 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2194 47),(R (R Z6564 u28 28) u116 116),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3446,(R (R Z7132 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z695,Z5272,Z695,Z695⟩,⟨Z1554,(R Z6024 u116 116),Z1554,Z1554⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6759 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z4084,Z7323,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4439,Z7569,(R u76 Z178 76)⟩,⟨(R (R Z916 u84 84) u90 90),Z5516,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1782,(R Z6228 u116 116),Z1782,Z1782⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6891 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4658 u117 117),(R (R Z7749 u28 28) u104 104),(R u71 Z368 71)⟩,⟨Z1123,(R Z5648 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z6396 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),(R Z7004 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5025 u107 107) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1373,(R Z5819 u117 117),Z1373,Z1373⟩,⟨(R Z2264 u12 12),Z6614,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3524,(R Z7168 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),Z5298,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R Z6064 u28 28),Z1591,Z1591⟩,⟨Z2560,Z6793,Z2560,Z2560⟩,⟨Z4200,(R Z7388 u104 104),Z4200,Z4200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4220 u107 107),(R Z7409 u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R Z5308 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z6076,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6799,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4448,(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z926 20),Z5524,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1794,Z6240,Z1794,Z1794⟩,⟨(R u57 Z2945 57),(R Z6896 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4667,(R (R Z7757 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1128,Z5667,Z1128,Z1128⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6412 u28 28),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7022 u104 104),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨Z1379,(R Z5828 u117 117),Z1379,Z1379⟩,⟨Z2282,Z6638,Z2282,Z2282⟩,⟨Z3609,(R Z7183 u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4322,(R Z7459 u116 116),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z5438,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1654 u128 128),Z6114,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2652,(R Z6827 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z294,Z4508,(R (R Z7625 u104 104) u116 116),Z294⟩,⟨(R u20 Z982 20),(R Z5562 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1826,(R Z6288 u116 116),Z1826,Z1826⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,Z4931,(R Z7798 u104 104),Z458⟩,⟨(R u71 Z1167 71),(R Z5689 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z6472,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3353,Z7061,Z3353,Z3353⟩⟩,⟨⟨Z641,Z5216,Z641,Z641⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z6688 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3725,(R Z7251 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4376,Z7501,(R u1 Z41 1)⟩,⟨(R u1 Z828 1),Z5471,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R Z6152 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z6852,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),(R Z4592 u107 107),(R Z7689 u28 28),(R u71 Z322 71)⟩,⟨Z1054,Z5596,Z1054,Z1054⟩,⟨Z1859,(R Z6330 u104 104),Z1859,Z1859⟩,⟨(R u57 Z3033 57),Z6940,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4971,(R (R Z7835 u104 104) u116 116),(R Z518 u12 12)⟩,⟨(R u120 Z1224 120),Z5766,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2167,(R Z6534 u28 28),Z2167,Z2167⟩,⟨Z3413,(R Z7080 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5248,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6738 u28 28),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3868,Z7295,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4408 u117 117),(R (R Z7529 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z877 20),Z5494,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1758,(R Z6196 u28 28),Z1758,Z1758⟩,⟨Z2837,(R Z6874 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z339 7),Z4631,(R Z7734 u28 28),(R u7 Z339 7)⟩,⟨Z1103,Z5627,Z1103,Z1103⟩,⟨(R (R Z1922 u102 102) u117 117),Z6370,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z3121 u116 116),Z6975,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z583 76),Z5000,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z5797 u107 107),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,(R Z6584 u104 104),Z2242,Z2242⟩,⟨Z3471,Z7146,Z3471,Z3471⟩⟩,⟨⟨Z702,(R Z5279 u107 107),Z702,Z702⟩,⟨Z1565,Z6036,Z1565,Z1565⟩,⟨Z2507,Z6770,Z2507,Z2507⟩,⟨Z4092,(R Z7341 u116 116),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4231,(R Z7421 u116 116),(R u1 Z13 1)⟩,⟨(R Z754 u111 111),Z5423,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6084 u104 104),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),Z6806,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4463,(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R Z5528 u117 117),Z961,Z961⟩,⟨Z1814,Z6252,Z1814,Z1814⟩,⟨(R u121 Z2949 121),Z6901,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R (R Z7764 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),(R Z5673 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6428,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3318,(R Z7027 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨Z1387,(R Z5839 u117 117),Z1387,Z1387⟩,⟨(R u76 Z2286 76),Z6652,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3642,(R Z7197 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4340,(R Z7477 u116 116),(R u65 Z29 65)⟩,⟨Z799,(R Z5445 u107 107),Z799,Z799⟩,⟨(R Z1658 u128 128),Z6122,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2660 u116 116),(R Z6834 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4560,(R Z7646 u28 28),(R Z298 u102 102)⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),Z5570,(R (R (R u20 Z991 20) u28 28) u148 148),(R (R (R u20 Z991 20) u28 28) u148 148)⟩,⟨Z1830,Z6298,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6926,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4952,(R Z7808 u104 104),(R u76 Z467 76)⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z6486 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7066 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z649,Z5223,Z649,Z649⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5970,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u111 111),(R Z6712 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3750,Z7259,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4387 u107 107),Z7506,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z5476 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6168,Z1706,Z1706⟩,⟨(R Z2687 u56 56),Z6857,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4598 u107 107),(R Z7700 u104 104),(R u71 Z327 71)⟩,⟨(R Z1074 u117 117),Z5611,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6342 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z3059 121),Z6946,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4981,(R Z7851 u116 116),(R u76 Z525 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5772,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2180,(R Z6544 u28 28),Z2180,Z2180⟩,⟨Z3425,(R Z7105 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z683,Z5253,Z683,Z683⟩,⟨(R u126 Z1535 126),Z6004,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6744,Z2454,Z2454⟩,⟨Z4064,Z7300,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4423,Z7545,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R Z5504 u117 117),Z897,Z897⟩,⟨Z1762,Z6208,Z1762,Z1762⟩,⟨(R u120 Z2857 120),Z6884,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4641,(R (R Z7739 u28 28) u116 116),(R u7 Z343 7)⟩,⟨Z1110,Z5633,Z1110,Z1110⟩,⟨(R u38 Z1931 38),Z6378,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3197 126),Z6986,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z587 76),Z5015,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1361,(R (R Z5803 u107 107) u117 117),Z1361,Z1361⟩,⟨Z2247,(R Z6596 u116 116),Z2247,Z2247⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z5285,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1572 63),Z6044,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2524 57),Z6779,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4103,(R Z7356 u28 28),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R Z7439 u104 104),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z5427 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1633,(R Z6096 u116 116),Z1633,Z1633⟩,⟨Z2613,Z6811,Z2613,Z2613⟩⟩,⟨⟨Z247,Z4482,Z7598,Z247⟩,⟨(R Z968 u84 84),Z5549,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1818,Z6264,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z6907 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4695 u117 117),Z7778,(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),(R Z5678 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6444 u116 116),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3322,(R Z7048 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z626,(R Z5047 u117 117),Z626,Z626⟩,⟨Z1391,(R Z5848 u117 117),Z1391,Z1391⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,⟨Z3649,Z7218,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4344,Z7489,(R u65 Z33 65)⟩,⟨(R u76 Z803 76),Z5449,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1672 1),Z6134,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R Z6841 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4568,(R Z7668 u104 104),(R u7 Z309 7)⟩,⟨Z1027,(R Z5582 u117 117),Z1027,Z1027⟩,⟨Z1834,(R Z6310 u28 28),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6931,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4957 u107 107),(R Z7817 u116 116),(R u76 Z479 76)⟩,⟨(R u20 Z1193 20),(R Z5754 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2131 u107 107),Z6500,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,Z7070,Z3380,Z3380⟩⟩,⟨⟨Z653,Z5233,Z653,Z653⟩,⟨Z1475,Z5978,Z1475,Z1475⟩,⟨(R u126 Z2386 126),Z6716,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3756,(R Z7276 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4393,Z7516,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z5482,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z6176,Z1726,Z1726⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6863,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4607 u107 107) u117 117),(R Z7718 u104 104),(R u71 Z331 71)⟩,⟨Z1079,(R Z5617 u107 107),Z1079,Z1079⟩,⟨(R u38 Z1877 38),Z6352,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6953,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z575 76),Z4986,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1276 121),Z5781,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R (R Z6552 u28 28) u104 104),Z2187,Z2187⟩,⟨Z3441,(R Z7126 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z691,Z5269,Z691,Z691⟩,⟨(R u126 Z1546 126),Z6014,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2472,Z6755,Z2472,Z2472⟩,⟨Z4072,Z7309,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z141,Z4432,(R (R Z7559 u104 104) u116 116),Z141⟩,⟨(R Z913 u84 84),Z5513,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1767,Z6218,Z1767,Z1767⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6888,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4651,(R (R Z7743 u28 28) u104 104),(R u71 Z363 71)⟩,⟨Z1116,(R Z5639 u117 117),Z1116,Z1116⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6386,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3205 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z5021 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1368,(R (R Z5812 u107 107) u117 117),Z1368,Z1368⟩,⟨Z2254,Z6606,Z2254,Z2254⟩,⟨Z3519,(R Z7163 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z5293,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,Z6054,Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4116,(R Z7365 u104 104),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4314,(R (R Z7448 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z787,(R Z5434 u107 107),Z787,Z787⟩,⟨Z1640,Z6106,Z1640,Z1640⟩,⟨Z2632,Z6817,Z2632,Z2632⟩⟩,⟨⟨(R u38 Z267 38),Z4490,(R Z7613 u104 104),(R u38 Z267 38)⟩,⟨(R u20 Z974 20),(R (R Z5555 u107 107) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1822,(R Z6276 u104 104),Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z6918,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4715 u117 117),(R Z7787 u104 104),Z436⟩,⟨(R u71 Z1158 71),(R Z5683 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),(R Z6454 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,Z7056,Z3326,Z3326⟩⟩,⟨⟨Z632,Z5212,Z632,Z632⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6674 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3690,(R Z7236 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4363,Z7495,(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5466,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z6144,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2670 20),(R (R Z6846 u28 28) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4583,(R Z7678 u104 104),(R u71 Z318 71)⟩,⟨Z1044,Z5591,Z1044,Z1044⟩,⟨Z1838,Z6318,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6936 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z4961,(R Z7823 u104 104),Z493⟩,⟨(R u120 Z1212 120),(R Z5759 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6520,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5240,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1487,Z5988,Z1487,Z1487⟩,⟨(R u47 Z2402 47),(R Z6729 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3824,(R (R Z7285 u104 104) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,(R Z7523 u28 28),(R u65 Z70 65)⟩,⟨Z864,Z5488,Z864,Z864⟩,⟨Z1746,Z6184,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6868,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,(R (R Z7725 u104 104) u116 116),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5621 u107 107) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1897,(R Z6362 u28 28),Z1897,Z1897⟩,⟨Z3107,Z6965,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z579 76),(R Z4993 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1282 u90 90),(R Z5791 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u47 Z2196 47),(R Z6568 u28 28),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3447,(R (R Z7135 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z696,(R Z5273 u117 117),Z696,Z696⟩,⟨(R u63 Z1557 63),Z6028,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6762 u116 116),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨(R Z4086 u107 107),Z7325,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4440,Z7572,(R u76 Z182 76)⟩,⟨Z917,(R Z5517 u117 117),Z917,Z917⟩,⟨Z1787,Z6232,Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6892,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4659 u117 117),(R Z7750 u28 28),(R Z386 u104 104)⟩,⟨Z1124,(R Z5663 u107 107),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6400,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),(R Z7007 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5027 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1374,Z5821,Z1374,Z1374⟩,⟨(R Z2267 u12 12),(R Z6622 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3525,Z7173,Z3525,Z3525⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5299 u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1600,Z6066,Z1600,Z1600⟩,⟨Z2576,Z6794,Z2576,Z2576⟩,⟨Z4203,(R (R Z7390 u104 104) u116 116),Z4203,Z4203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,Z7412,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z5419,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1605 u127 127),Z6078,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2596,Z6800,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4452,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z928,Z5525,Z928,Z928⟩,⟨Z1797,Z6242,Z1797,Z1797⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4668,(R (R Z7759 u28 28) u104 104),(R u1 Z404 1)⟩,⟨Z1129,(R Z5668 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6416,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7023,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨Z1381,Z5830,Z1381,Z1381⟩,⟨(R u76 Z2283 76),(R Z6646 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3610,(R Z7186 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4332,(R Z7469 u104 104),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z5439 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1655 u128 128),Z6116,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R Z295 u102 102),(R Z4554 u107 107),(R Z7628 u116 116),(R Z295 u102 102)⟩,⟨(R u20 Z983 20),Z5564,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1827,Z6292,Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4932,Z7799,(R u26 Z459 26)⟩,⟨(R u71 Z1169 71),Z5691,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z6476 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩,⟨⟨Z644,Z5217,Z644,Z644⟩,⟨Z1458,Z5964,Z1458,Z1458⟩,⟨(R Z2344 u111 111),(R Z6694 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3727,(R (R Z7252 u28 28) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4382,(R Z7502 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),(R Z5473 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z6154,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2681 20),(R Z6854 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R Z7690 u28 28),(R u71 Z324 71)⟩,⟨Z1070,(R Z5608 u107 107),Z1070,Z1070⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6332 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z3034 57),(R Z6941 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,Z4972,(R Z7838 u116 116),Z519⟩,⟨(R u120 Z1228 120),Z5768,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,(R Z6536 u28 28),Z2171,Z2171⟩,⟨Z3415,Z7081,Z3415,Z3415⟩⟩,⟨⟨Z679,(R Z5249 u107 107),Z679,Z679⟩,⟨Z1498,Z5998,Z1498,Z1498⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6740,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3914,(R Z7297 u28 28),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4415,Z7539,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5495 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1759 u102 102),Z6200,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 Z2840 63),(R (R Z6876 u104 104) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4632,(R Z7735 u28 28),(R u7 Z340 7)⟩,⟨Z1104,(R Z5628 u117 117),Z1104,Z1104⟩,⟨(R Z1923 u117 117),Z6372,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6976,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5012 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1341,(R (R Z5798 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2243,Z6586,Z2243,Z2243⟩,⟨Z3472,(R Z7147 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z5280 u107 107),Z703,Z703⟩,⟨(R u63 Z1566 63),Z6038,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2509 57),Z6772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4095,(R Z7348 u104 104),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,Z7428,(R u1 Z14 1)⟩,⟨Z758,Z5424,Z758,Z758⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6086,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),Z6807,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R Z7593 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),Z5530,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1815 u107 107),(R Z6254 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2950 121),Z6903,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4680 u117 117),(R (R Z7768 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z5674 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z6432 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,(R (R Z7029 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨Z1388,Z5841,Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z6654 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3644,(R Z7200 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4341,(R Z7479 u104 104),(R u65 Z30 65)⟩,⟨Z800,Z5446,Z800,Z800⟩,⟨Z1659,Z6124,Z1659,Z1659⟩,⟨(R Z2661 u116 116),(R Z6837 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4562,(R (R Z7650 u28 28) u116 116),(R u7 Z304 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u148 148),Z5572,(R (R (R u20 Z992 20) u28 28) u148 148),(R (R (R u20 Z992 20) u28 28) u148 148)⟩,⟨Z1831,Z6300,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6927 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4953,(R (R Z7810 u104 104) u116 116),(R u76 Z470 76)⟩,⟨(R u71 Z1175 71),Z5700,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6488 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7067,Z3375,Z3375⟩⟩,⟨⟨Z650,Z5227,Z650,Z650⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5972,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3752,(R Z7260 u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4388 u107 107),(R Z7507 u104 104),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R (R Z5477 u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z6170,Z1712,Z1712⟩,⟨Z2735,(R Z6858 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4600 u107 107),(R Z7703 u116 116),(R u71 Z328 71)⟩,⟨(R Z1075 u117 117),Z5612,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6344 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6947,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4983,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5774,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2183,(R Z6546 u28 28),Z2183,Z2183⟩,⟨Z3427,(R Z7113 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z685,(R Z5254 u117 117),Z685,Z685⟩,⟨(R u126 Z1536 126),Z6008,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u47 Z2459 47),(R Z6746 u116 116),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z4067,(R Z7302 u104 104),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4424,(R Z7547 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5509,Z909,Z909⟩,⟨(R Z1763 u102 102),Z6212,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2858 120),Z6885,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4643,(R Z7740 u28 28),(R u7 Z344 7)⟩,⟨Z1113,(R Z5634 u117 117),Z1113,Z1113⟩,⟨(R u38 Z1937 38),Z6380,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3198 126),(R Z6992 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5016,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5805 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2248,Z6600,Z2248,Z2248⟩,⟨Z3503,(R Z7156 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z6046,Z1574,Z1574⟩,⟨(R u57 Z2525 57),Z6780,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4104,(R (R Z7357 u28 28) u104 104),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R Z7442 u116 116),(R u1 Z18 1)⟩,⟨Z782,Z5429,Z782,Z782⟩,⟨Z1634,Z6098,Z1634,Z1634⟩,⟨Z2619,Z6812,Z2619,Z2619⟩⟩,⟨⟨Z261,Z4484,Z7599,Z261⟩,⟨Z969,(R Z5551 u107 107),Z969,Z969⟩,⟨Z1819,Z6268,Z1819,Z1819⟩,⟨(R u121 Z2954 121),Z6911,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4696 u117 117),(R Z7780 u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z5680,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z6446,Z2035,Z2035⟩,⟨Z3323,(R Z7051 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z628,Z5049,Z628,Z628⟩,⟨Z1392,Z5855,Z1392,Z1392⟩,⟨(R u47 Z2306 47),(R Z6666 u116 116),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3651,(R Z7225 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4348,Z7490,(R u65 Z34 65)⟩,⟨Z808,Z5452,Z808,Z808⟩,⟨(R u1 Z1677 1),Z6136,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2665,(R Z6842 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z312 7),Z4571,(R Z7671 u116 116),(R u7 Z312 7)⟩,⟨Z1028,Z5588,Z1028,Z1028⟩,⟨Z1835,(R Z6312 u28 28),Z1835,Z1835⟩,⟨(R u57 Z3020 57),Z6932,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4958,(R Z7818 u104 104),(R u76 Z481 76)⟩,⟨(R u20 Z1199 20),(R Z5755 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨Z3382,(R Z7072 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z654,Z5237,Z654,Z654⟩,⟨Z1476,Z5980,Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z6722,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3757,(R Z7278 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4394,(R Z7517 u104 104),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z5483,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1729 38),Z6178,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6864 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4608 u107 107) u117 117),Z7719,(R u71 Z332 71)⟩,⟨Z1082,(R Z5618 u107 107),Z1082,Z1082⟩,⟨(R u38 Z1879 38),Z6354,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6961 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4987 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1277 121),(R Z5784 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2188,(R Z6554 u28 28),Z2188,Z2188⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z692,Z5270,Z692,Z692⟩,⟨(R Z1547 u90 90),Z6016,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6757,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4074,Z7320,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4434 u107 107),(R Z7562 u116 116),(R u20 Z160 20)⟩,⟨(R (R Z914 u84 84) u90 90),Z5514,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1770,Z6220,Z1770,Z1770⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6889,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R (R Z7746 u28 28) u116 116),(R u71 Z365 71)⟩,⟨Z1118,Z5641,Z1118,Z1118⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z6388,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3206 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5022 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1369,Z5817,Z1369,Z1369⟩,⟨Z2256,Z6608,Z2256,Z2256⟩,⟨Z3521,(R (R Z7165 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z5294 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,Z6056,Z1584,Z1584⟩,⟨(R u121 Z2547 121),(R Z6788 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4195,(R Z7378 u104 104),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R (R Z7451 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z788,Z5435,Z788,Z788⟩,⟨Z1643,Z6108,Z1643,Z1643⟩,⟨(R Z2634 u179 179),Z6818,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z268,Z4494,(R Z7616 u116 116),Z268⟩,⟨(R u20 Z976 20),(R Z5557 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1823,Z6278,Z1823,Z1823⟩,⟨(R u121 Z2958 121),Z6919,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R Z4716 u117 117),(R (R Z7789 u104 104) u116 116),Z440⟩,⟨(R u71 Z1161 71),Z5685,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6456 u28 28),Z2083,Z2083⟩,⟨Z3328,(R Z7058 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z635,(R Z5213 u107 107),Z635,Z635⟩,⟨(R u76 Z1430 76),Z5956,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,(R Z6676 u104 104),Z2326,Z2326⟩,⟨Z3691,(R Z7243 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4364,(R Z7496 u104 104),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5467,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6146,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6849,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z319 71),Z4584,(R (R Z7680 u104 104) u116 116),(R u71 Z319 71)⟩,⟨Z1046,Z5592,Z1046,Z1046⟩,⟨Z1846,Z6324,Z1846,Z1846⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6937,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4962 u117 117),(R (R Z7825 u104 104) u116 116),(R Z514 u12 12)⟩,⟨(R u120 Z1217 120),Z5761,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6526 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5241,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5990 u28 28),Z1490,Z1490⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6732,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3825,(R Z7292 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4403,(R Z7524 u28 28),(R u65 Z71 65)⟩,⟨(R u26 Z869 26),Z5489,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1752,Z6188,Z1752,Z1752⟩,⟨(R u126 Z2816 126),(R Z6869 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R Z7726 u104 104),(R u7 Z336 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5623 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1908,(R Z6364 u28 28),Z1908,Z1908⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6969 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4995,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z5792 u107 107) u117 117),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2198,Z6572,Z2198,Z2198⟩,⟨Z3449,(R Z7140 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z699,Z5275,Z699,Z699⟩,⟨Z1558,Z6030,Z1558,Z1558⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6764,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨(R Z4087 u107 107),Z7326,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4442,(R Z7578 u28 28),(R u76 Z185 76)⟩,⟨(R u20 Z919 20),Z5519,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1788,Z6234,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4660 u117 117),(R (R Z7752 u28 28) u116 116),Z387⟩,⟨Z1125,Z5664,Z1125,Z1125⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6404,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7016,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1375,Z5823,Z1375,Z1375⟩,⟨Z2279,Z6632,Z2279,Z2279⟩,⟨Z3545,Z7175,Z3545,Z3545⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5301,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1601 u127 127),Z6068,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6795,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4204,(R Z7393 u116 116),Z4204,Z4204⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41528 ok41528)
