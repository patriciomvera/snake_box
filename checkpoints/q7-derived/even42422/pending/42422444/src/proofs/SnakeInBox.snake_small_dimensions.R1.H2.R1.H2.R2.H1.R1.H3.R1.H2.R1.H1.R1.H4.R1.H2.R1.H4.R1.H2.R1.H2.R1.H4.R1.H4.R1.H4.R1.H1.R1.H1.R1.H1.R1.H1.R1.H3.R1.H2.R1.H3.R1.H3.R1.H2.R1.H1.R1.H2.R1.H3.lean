import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223211592) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 8486529189186280128556) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 134704670638112) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884832141422) (lf 7674737329858134196246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1155211) (lf 136347495776267) (lf 1155211) (lf 1155211)) (node (lf 450611) (lf 105560230543424) (lf 450611) (lf 450611)) (node (lf 66526426882133) (lf 5682263782215928414216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 122058140074022) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 9150611967044938924060) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 1026937271729553492) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 999913475612999688) (lf 7315693637) (lf 7315693637)) (node (lf 3490145) (lf 1071978769856446526) (lf 3490145) (lf 3490145))) (node (node (lf 121506572230797) (lf 136347495645224) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687948871) (lf 1103473177297993736) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941681) (lf 999917873928011788) (lf 1941681) (lf 1941681)) (lf 819740903148535836))) (node (node (node (lf 1597573) (lf 1026937272333533268) (lf 1597573) (lf 1597573)) (node (lf 7315267629) (lf 900819988146356278) (lf 7315267629) (lf 7315267629)) (node (lf 8781650092566125297862) (lf 1103496269324222506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3383707) (lf 7969786158045244817434) (lf 3383707) (lf 3383707))) (node (node (lf 385055) (lf 6715389547731715719196) (lf 385055) (lf 385055)) (node (lf 11437512784544503578646) (lf 8412670170690432434248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885001) (lf 7305586267904576503816) (lf 16711885001) (lf 16711885001)) (node (lf 3359031) (lf 7305703380186586021930) (lf 3359031) (lf 3359031))) (node (node (lf 14295408773) (lf 94565113888808) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 1035953265466703958) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 7674512144379207122956) (lf 16040911047) (lf 16040911047)) (node (lf 3162479) (lf 8781587036667273412678) (lf 3162479) (lf 3162479))) (node (node (lf 10671579287) (lf 136347898544168) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 1103473177566429196) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007251) (lf 7305658332095684329492) (lf 2007251) (lf 2007251)) (lf 105562176487464))) (node (node (node (lf 1409392645) (lf 136348502523990) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 100062672404534) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 134706147819630) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 107764488110112) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 864776897476165660) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 1008916274808094792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966964382) (lf 7453232278088559411208) (lf 14966964382) (lf 14966964382)) (node (lf 3260743) (lf 7969885249331675054128) (lf 3260743) (lf 3260743))) (node (node (lf 12416376981) (lf 1008911876090232872) (lf 12416376981) (lf 12416376981)) (node (lf 13624729795) (lf 125352782102618) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084363) (lf 747674506507845644) (lf 61030211084363) (lf 61030211084363)) (lf 3449251)) (node (node (lf 352291) (lf 900814489514475564) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 1103492969312894996) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 7674755343157132083220) (lf 8121147447) (lf 8121147447)) (lf 9060728872))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 1116992771602710582) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 1103512764146368586) (lf 121510599237829) (lf 121510599237829)) (node (lf 3375389) (lf 122059749982240) (lf 3375389) (lf 3375389))) (node (node (lf 14026940557) (lf 1008892084881113116) (lf 14026940557) (lf 14026940557)) (node (lf 104466222563498) (lf 116555346788436) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709823844560) (lf 122058139828232) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490133) (lf 972888582535184458) (lf 3490133) (lf 3490133))) (node (node (lf 85232590831888008332066826) (lf 1008922871206674472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 1035953265735155812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941733) (lf 882806691430170636) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 30239724216359) (lf 1008900880974135340) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263322349706) (lf 134700509429786) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130777) (lf 7969741119849947774998) (lf 16712130777) (lf 16712130777)) (lf 1116992772206690358)))) (node (node (node (node (lf 548869) (lf 1026930675263766600) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 1035922479409578028) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 1103478676869480486) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 7674755344256643710998) (lf 3162371) (lf 3162371))) (node (node (lf 1155085) (lf 819740897712603164) (lf 1155085) (lf 1155085)) (node (lf 1499315) (lf 1008911876761583680) (lf 1499315) (lf 1499315)) (node (lf 53332287332425) (lf 7010429355525432049672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7305793449980110340134) (lf 3244331) (lf 3244331))) (node (node (lf 7748434236364146507923) (lf 1116978477548781596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 1117009263874359380) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 1071978766232567816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 999907982081310788) (lf 3391845) (lf 3391845))) (node (node (lf 990878240020267148) (lf 123152416636968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927851487757353094) (lf 1103486371437723656) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974947) (lf 828747003763834900) (lf 974947) (lf 974947)) (lf 85767946993675))) (node (node (node (lf 1204363) (lf 1117009264881107028) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 8412670160794827784246) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 1103489672657010736) (lf 6510223377) (lf 6510223377)) (node (lf 3260681) (lf 792724797103849504) (lf 3260681) (lf 3260681))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1008916274136924232) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558312547387064346) (lf 7231817306008113594376) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522871) (lf 7674737340853250474026) (lf 3522871) (lf 3522871))) (node (node (lf 47832446984211) (lf 954863182198259752) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624304816) (lf 126450951569494) (lf 106115624304816) (lf 106115624304816)) (node (lf 15503777959) (lf 7231799293808627335180) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 999913480042184778) (lf 3309935) (lf 3309935))) (node (node (lf 14966579351) (lf 819749696221659180) (lf 14966579351) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 891789700288266252) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023603) (lf 7674611227969055965204) (lf 2023603) (lf 2023603)) (lf 116557292929064))) (node (node (node (lf 565253) (lf 123151745499147) (lf 565253) (lf 565253)) (node (lf 7449468971) (lf 8486511180285328752694) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1103490773510832196) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 936853181466918944) (lf 3277077) (lf 3277077))) (node (node (lf 1140957193) (lf 8265042150715703230492) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 1026930673317609544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769312) (lf 7231889363602151653384) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457353) (lf 999917876343930928) (lf 3457353) (lf 3457353))) (node (node (lf 12416360585) (lf 1116998268757737512) (lf 12416360585) (lf 12416360585)) (node (lf 15235375299) (lf 8456585306) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 936825693675978764) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3187075)) (node (node (lf 12013854883) (lf 900814490588217388) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 134700240994326) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798679) (lf 7305604289999667413014) (lf 7986798679) (lf 7986798679)) (lf 94565113888775))) (node (node (node (lf 1630343) (lf 123153758814219) (lf 1630343) (lf 1630343)) (node (lf 35737416605737) (lf 8265096213702441074752) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 134705074339928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 936845489248239752) (lf 85770363387932) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 104465551409306) (lf 1026937269984641108) (lf 104465551409306) (lf 104465551409306)) (node (lf 6778806339) (lf 999903580008202248) (lf 6778806339) (lf 6778806339)) (node (lf 3424599) (lf 1071971072872398928) (lf 3424599) (lf 3424599))) (node (node (lf 1286173) (lf 1117009263874179112) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 125352782151780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324327) (lf 1071957875780075532) (lf 69826438324327) (lf 69826438324327)) (lf 9060024331)) (node (node (lf 56628540203047) (lf 94566456410156) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 1103486372645683226) (lf 5436432453) (lf 5436432453)) (node (lf 1040507) (lf 7674638250666331865110) (lf 1040507) (lf 1040507)) (lf 105559156588555)))) (node (node (node (node (lf 286739) (lf 1117002667811340360) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 94566456573996) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 1103490771497566246) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 101165404782618) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049477) (lf 85767678656540) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 1035933474525855808) (lf 1466515) (lf 1466515)) (node (lf 12691792317210438565960) (lf 999880490263674888) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211569) (lf 7453376409769309945894) (lf 3211569) (lf 3211569))) (node (node (lf 5704491029) (lf 864785690750451752) (lf 5704491029) (lf 5704491029)) (node (lf 864796144030826654) (lf 125351037190230) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 6124985642184786214924) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 8781587035567761784900) (lf 3539301) (lf 3539301))) (node (node (lf 990895282651824268) (lf 125351439925288) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177349128326) (lf 1103496267042521096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007699) (lf 7969687075554907602964) (lf 1007699) (lf 1007699)) (lf 1116978477548142603))) (node (node (node (lf 1597587) (lf 116556688949259) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025450) (lf 954863185017077814) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15101206735) (lf 134702926594110) (lf 15101206735) (lf 15101206735)) (node (lf 3195149) (lf 936839987327189024) (lf 3195149) (lf 3195149))) (node (node (lf 1695889) (lf 819740899860201500) (lf 1695889) (lf 1695889)) (node (lf 135802102669479) (lf 1117002666804428872) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 101164196823048) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 972878686393663536) (lf 3440961) (lf 3440961))) (node (node (lf 10256777044238822162438) (lf 1026920777309929512) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4765294659) (lf 136347898544214) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 7969669056758351577100) (lf 16711999717) (lf 16711999717)) (lf 3391859)) (node (node (lf 53330676293649) (lf 819749697295401004) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502125765) (lf 1103464382010146836) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 125351036780551))) (node (node (node (lf 10000375941) (lf 9060565082) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 8486529194683838267446) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 134705074176068) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 972885277557686304) (lf 3227927) (lf 3227927))) (node (node (lf 2214731785) (lf 900805695837372444) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 1035937873914544200) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212121) (lf 7305703361494888349704) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178833) (lf 909834889216999492) (lf 3178833) (lf 3178833))) (node (node (lf 101165137297544) (lf 109957203165224) (lf 101165137297544) (lf 101165137297544)) (node (lf 6778560579) (lf 9150612004428334268512) (lf 6778560579) (lf 6778560579)) (node (lf 109412288176132714901618730) (lf 7674593209172499939340) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3416479)) (node (node (lf 368681) (lf 954857685043019820) (lf 368681) (lf 368681)) (node (lf 14564270217) (lf 134702523662358) (lf 14564270217) (lf 14564270217)) (node (lf 16712130743) (lf 891795194289324054) (lf 16712130743) (lf 16712130743)) (lf 864791193073483830))) (node (node (node (lf 79791760605864921497911300) (lf 1117018059967332363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681310224) (lf 9150539929242110165056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 5534653800828964536328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 7674638259462424887334) (lf 3277089) (lf 3277089))) (node (node (lf 3422724115) (lf 85769021243420) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 116556688998484) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 999906878543134728) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835))) (node (node (lf 18143888187405) (lf 125351037157416) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1117019159881777254) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 7674728317161321299980) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557292929035)) (node (node (lf 88859811120685952352403462) (lf 94565114265644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730061) (lf 134701583253536) (lf 5033730061) (lf 5033730061)) (node (lf 25502367852) (lf 891813891356016662) (lf 25502367852) (lf 25502367852)) (lf 105560230330375)))) (node (node (node (node (lf 1106053) (lf 116554004594699) (lf 1106053) (lf 1106053)) (node (lf 3288703019) (lf 864791191127326774) (lf 3288703019) (lf 3288703019)) (node (lf 16040714443) (lf 134705073930278) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 972862187813208090) (lf 3350935) (lf 3350935))) (node (node (lf 774704907479523466) (lf 1035913683047612444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 30239992635415) (lf 1116998269160849472) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 6124994647185017716744) (lf 14564368585) (lf 14564368585)) (node (lf 3391797) (lf 8781541983078813581350) (lf 3391797) (lf 3391797))) (node (node (lf 14295408787) (lf 94564040146984) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028256) (lf 1026943867054456918) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911075) (lf 7010429357724455305228) (lf 16040911075) (lf 16040911075)) (node (lf 3391851) (lf 999910181238816838) (lf 3391851) (lf 3391851))) (node (node (lf 4228128799) (lf 1117019159478976552) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 1103463281961631756) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 891794094777696276) (lf 679987) (lf 679987)) (lf 94567060045864))) (node (node (node (lf 872488965) (lf 125353386082390) (lf 872488965) (lf 872488965)) (node (lf 1062952877965025420) (lf 100062672371766) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1008921229322158224) (lf 134704134553680) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 882802288551657504) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 9150404801462079504412) (lf 1302663) (lf 1302663)) (node (lf 100617327796375) (lf 109958277054536) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 972852292208558088) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457347) (lf 7674728336952530599984) (lf 3457347) (lf 3457347))) (node (node (lf 12282159251) (lf 900825483422728232) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 123153758814298) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 7305604284502109274124) (lf 2040037) (lf 2040037)) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 864785693569187884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027399367) (lf 134702523645972) (lf 14027399367) (lf 14027399367)) (node (lf 2023543) (lf 999906879348441108) (lf 2023543) (lf 2023543)) (lf 126452897726504))) (node (node (node (lf 1105927) (lf 9060728922) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 9150620988537844842550) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 134705074192454) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162395) (lf 972886377069330464) (lf 3162395) (lf 3162395))) (node (node (lf 5436088337) (lf 954848890023739420) (lf 5436088337) (lf 5436088337)) (node (lf 12684976283) (lf 116554273046612) (lf 12684976283) (lf 12684976283)) (node (lf 1013431976714764496) (lf 882806691161735176) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375445) (lf 936857586492899398) (lf 3375445) (lf 3375445))) (node (node (lf 118759605059720) (lf 1117002666804314152) (lf 118759605059720) (lf 118759605059720)) (node (lf 6778691653) (lf 1035951068054077536) (lf 6778691653) (lf 6778691653)) (node (lf 7315742765) (lf 7010555458514021908492) (lf 7315742765) (lf 7315742765)) (lf 3539325)) (node (node (lf 827437) (lf 954857686116761644) (lf 827437) (lf 827437)) (node (lf 7181295691) (lf 1103496267982045206) (lf 7181295691) (lf 7181295691)) (node (lf 206716307161176) (lf 6494001593950499291158) (lf 206716307161176) (lf 206716307161176)) (lf 100064618561590))) (node (node (node (lf 106507) (lf 126450951569419) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 105560230510656) (lf 12953460909) (lf 12953460909)) (node (lf 12618104419557713788950) (lf 7305541231908302716936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309861) (lf 891813892429758502) (lf 3309861) (lf 3309861))) (node (node (lf 3422773267) (lf 9150593952646429409308) (lf 3422773267) (lf 3422773267)) (node (lf 35738356211743) (lf 1008922873220038740) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 999907981678657598) (lf 3539291) (lf 3539291))) (node (node (lf 86322065875085) (lf 8456421416) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1103463281693196296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958097) (lf 7674755338759085572108) (lf 1958097) (lf 1958097)) (lf 136348502523915)) (node (node (lf 1035927981061849222) (lf 8486511174787770613804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315431437) (lf 134703328296992) (lf 7315431437) (lf 7315431437)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725)) (lf 105562176995392))))) (node (node (node (node (node (lf 90117) (lf 109957203165195) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 1026915280154820652) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 16443490336) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529086) (lf 7969885235038023893014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 8456585227) (lf 1269899) (lf 1269899)) (node (lf 417827) (lf 1116998268757950528) (lf 417827) (lf 417827)) (node (lf 53332287348809) (lf 666607513789169672) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326247) (lf 1071957877524906022) (lf 3326247) (lf 3326247))) (node (node (lf 14161207443) (lf 1026906485403975708) (lf 14161207443) (lf 14161207443)) (node (lf 69823216672799) (lf 1035944469642133588) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603340847750594628) (lf 8781587002582412951560) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3514795) (lf 7453376426261984362564) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 8456454184) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 1103475376321282056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1712305) (lf 7674521155976508391444) (lf 1712305) (lf 1712305)) (lf 900805696441352220))) (node (node (node (lf 1204359) (lf 1026937269984591883) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 900819989488533558) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 1103500667370799146) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7674737332057157451802) (lf 3178761) (lf 3178761))) (node (node (lf 647199) (lf 774704903854850076) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 954873079279550536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 7674521149379438624776) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3408183) (lf 7969786166841337839658) (lf 3408183) (lf 3408183))) (node (node (lf 954848892909928580) (lf 1116987273641295912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115557171377) (lf 125351439925334) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 7969660049559096819724) (lf 16040911015) (lf 16040911015)) (node (lf 3211631) (lf 999917877820325958) (lf 3211631) (lf 3211631))) (node (node (lf 12819095707) (lf 7379517379178834346028) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 134702523580428) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 7674593213570546450452) (lf 2007219) (lf 2007219)) (lf 105557411561483))) (node (node (node (lf 106501) (lf 8456421383) (lf 106501) (lf 106501)) (node (lf 7449485359) (lf 1116992771199811638) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 1103496270666399806) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 108863999754272) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 9150449837458353291292) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 7674593206973476683784) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 999907980739133488) (lf 3293511) (lf 3293511))) (node (node (lf 12416376969) (lf 1026926274868150312) (lf 12416376969) (lf 12416376969)) (node (lf 14161600707) (lf 126450951569498) (lf 14161600707) (lf 14161600707)) (node (lf 61030076801099) (lf 101164465258508) (lf 61030076801099) (lf 61030076801099)) (lf 3473785)) (node (node (lf 2886000675) (lf 8265042159511796252716) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013061) (lf 1103496267847827476) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523800679) (lf 7969930269934786052116) (lf 8523800679) (lf 8523800679)) (lf 900814492534374444))) (node (node (node (lf 1122439) (lf 123152416636939) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 7822320312737077985344) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1103500669920936016) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391773) (lf 122060286918688) (lf 3391773) (lf 3391773))) (node (node (lf 11879456905) (lf 1026906483659030556) (lf 11879456905) (lf 11879456905)) (node (lf 104466222563482) (lf 1117009263874195540) (lf 104466222563482) (lf 104466222563482)) (node (lf 1859683) (lf 1071957875511640072) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 1071967774337515594) (lf 3539285) (lf 3539285))) (node (node (lf 10671595675) (lf 1026937269984591912) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182341) (lf 9150621013826612281444) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941677) (lf 909828289194442764) (lf 1941677) (lf 1941677)) (lf 3473791)) (node (node (lf 56628003282983) (lf 1026915279752052780) (lf 56628003282983) (lf 56628003282983)) (node (lf 13826089098) (lf 1103473178505953306) (lf 13826089098) (lf 13826089098)) (node (lf 16712130745) (lf 999890386807996438) (lf 16712130745) (lf 16712130745)) (lf 100064618856502)))) (node (node (node (node (lf 155659) (lf 1035937874518523976) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 9150620983040286703660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 134702523793446) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 7969930271034297679894) (lf 3187075) (lf 3187075))) (node (node (lf 3020136461) (lf 864776894657396764) (lf 3020136461) (lf 3020136461)) (node (lf 12282388643) (lf 8486529200181396406336) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7231790284410349322248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 7674728331454972461094) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 85770363551772) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 116556689129556) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 8781541999571487998020) (lf 3424613) (lf 3424613))) (node (node (lf 990895282651873428) (lf 1117015860944044072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 1103489669972656136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 7231817312605183361044) (lf 974931) (lf 974931)) (lf 1008892087498440732))) (node (node (node (lf 1335435) (lf 1117009263874179083) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 8486457137089800208438) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1103490772168654896) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293449) (lf 101166210138144) (lf 3293449) (lf 3293449))) (node (node (lf 1187975) (lf 774704906270769180) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1026930672914841672) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558312547386998810) (lf 7674539163777948139528) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309887) (lf 882806693846089776) (lf 3309887) (lf 3309887))) (node (node (lf 47832447049751) (lf 100061329932328) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115624272048) (lf 126452293746774) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143297191) (lf 7305586270103599759372) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342703) (lf 999917878088761418) (lf 3342703) (lf 3342703))) (node (node (lf 14966841503) (lf 8264961094718503436332) (lf 14966841503) (lf 14966841503)) (node (lf 12101460469257547055112) (lf 1103496267310956556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859795) (lf 7305703368091958116372) (lf 1859795) (lf 1859795)) (lf 116553870016523))) (node (node (node (lf 9463472261) (lf 125351037190155) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 1008906379203444790) (lf 4228243495) (lf 4228243495)) (node (lf 116562394103954) (lf 1103492972534120516) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293461) (lf 122058541875232) (lf 3293461) (lf 3293461))) (node (node (lf 2214731789) (lf 8486403079600620503068) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 9150611991234194735176) (lf 12953526455) (lf 12953526455)) (node (lf 193520556703776) (lf 7674611221371986198536) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490121) (lf 8781623053369664536624) (lf 3490121) (lf 3490121))) (node (node (lf 14563844233) (lf 105561572507688) (lf 14563844233) (lf 14563844233)) (node (lf 8338874188302428700867) (lf 136347898544218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133265261609002) (lf 972854491231813644) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3219847)) (node (node (lf 15235080355) (lf 9150485875051465343020) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103473178237517846) (lf 13490495625) (lf 13490495625)) (node (lf 7986798647) (lf 7674539171474529533974) (lf 7986798647) (lf 7986798647)) (lf 94565113888779))) (node (node (node (lf 1122313) (lf 1035953267681312868) (lf 1122313) (lf 1122313)) (node (lf 91880723694654925561987088) (lf 8412670166292385923136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 1103512765085892696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178785) (lf 7231916401692590342182) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 1008892084881145884) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 1035944469373599828) (lf 1581245) (lf 1581245)) (node (lf 6778806307) (lf 7305793433487435923464) (lf 6778806307) (lf 6778806307)) (node (lf 3490135) (lf 122060287705176) (lf 3490135) (lf 3490135))) (node (node (lf 18143888236565) (lf 116556688949288) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1117018060370149476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324271) (lf 7305766414088694906892) (lf 69826438324271) (lf 69826438324271)) (lf 100064618266635)) (node (node (lf 88858040197222780681601030) (lf 1008900880974168108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315529803) (lf 1103489671180615706) (lf 7315529803) (lf 7315529803)) (node (lf 1007723) (lf 7969786155846221561878) (lf 1007723) (lf 1007723)) (lf 1026926277217255488)))) (node (node (node (node (lf 548883) (lf 109960223506504) (lf 548883) (lf 548883)) (node (lf 11745452195) (lf 1116987274044571692) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 1103492970520854566) (lf 16040730831) (lf 16040730831)) (node (lf 3285391) (lf 882790193923620890) (lf 3285391) (lf 3285391))) (node (node (lf 6346382602072256233604) (lf 85767947091996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 417813) (lf 9150620994035402981440) (lf 417813) (lf 417813)) (node (lf 123709622493385) (lf 8781316786604770230280) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337))) (node (node (lf 5704425477) (lf 900814488306286632) (lf 5704425477) (lf 5704425477)) (node (lf 1581121) (lf 7114276950) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 999917877686108228) (lf 3424615) (lf 3424615))) (node (node (lf 1302559) (lf 1117018059967332392) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1103500665089097736) (lf 1646665) (lf 1646665)) (node (lf 1007667) (lf 747678904554356756) (lf 1007667) (lf 1007667)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 6040502283) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 100061598629942) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206729) (lf 134703329247300) (lf 15101206729) (lf 15101206729)) (node (lf 3244301) (lf 972868784883023904) (lf 3244301) (lf 3244301))) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 135802102669463) (lf 109959619199048) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 882780298318970888) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 1071957878195994672) (lf 3506497) (lf 3506497))) (node (node (lf 10256777044239291965446) (lf 1035927976698888232) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033730115) (lf 1026943867054456922) (lf 5033730115) (lf 5033730115)) (node (lf 15504023753) (lf 6125012663782550487052) (lf 15504023753) (lf 15504023753)) (lf 3424627)) (node (node (lf 10625612834976808796176) (lf 9150404810258172526636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13490512069) (lf 134700106776596) (lf 13490512069) (lf 13490512069)) (node (lf 2040053) (lf 7305793440084505690132) (lf 2040053) (lf 2040053)) (lf 125353386082344))) (node (node (node (lf 13221601413) (lf 7114276875) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 1026920777712959542) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 1103512763743715396) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3277079) (lf 122058944577568) (lf 3277079) (lf 3277079))) (node (node (lf 3288473609) (lf 954848888681562140) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1117002666804592712) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212113) (lf 7453277314084833198088) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211601) (lf 936856486981271620) (lf 3211601) (lf 3211601))) (node (node (lf 118757323341960) (lf 1008916274136809512) (lf 118757323341960) (lf 118757323341960)) (node (lf 5704851525) (lf 1026943868799320160) (lf 5704851525) (lf 5704851525)) (node (lf 1941613) (lf 7969741114352389636108) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 6778363945) (lf 8265096202707324796972) (lf 6778363945) (lf 6778363945)) (node (lf 7969930299079227113608) (lf 1103486372377247766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781943) (lf 936831191234117654) (lf 16577781943) (lf 16577781943)) (lf 900819990092513334))) (node (node (node (lf 13490004101) (lf 125352782102535) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 954868682575216704) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 5682227753418909384712) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326241) (lf 7969786164642314584102) (lf 3326241) (lf 3326241))) (node (node (lf 5570207763) (lf 1116978477548650524) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 8412724220483030745172) (lf 12953559197) (lf 12953559197)) (node (lf 7181459523) (lf 8781532959386884407304) (lf 7181459523) (lf 7181459523)) (node (lf 3440987) (lf 7969876249829001691198) (lf 3440987) (lf 3440987))) (node (node (lf 1279039888305635340) (lf 126450683002920) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 43435608825923) (lf 136347898544234) (lf 43435608825923) (lf 43435608825923)) (node (lf 13503584176538449985582) (lf 7969876222341210996748) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9060401163)) (node (node (lf 127005875298467) (lf 1116987273641672748) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315529797) (lf 16443179040) (lf 7315529797) (lf 7315529797)) (node (lf 2007277) (lf 936849887629803542) (lf 2007277) (lf 2007277)) (lf 105562176831552)))) (node (node (node (node (lf 1138821) (lf 116557292978260) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 900819986804178998) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1103512761730449446) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 774704907278172292) (lf 85769020833820) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307581975) (lf 954873077937373256) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 6493929528659879837704) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 7969930279830390702118) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670547) (lf 1008900880973791272) (lf 117108525670547) (lf 117108525670547)) (node (lf 1441187619047604256) (lf 123152416637014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007367) (lf 7231790286609372577804) (lf 15504007367) (lf 15504007367)) (node (lf 3441003) (lf 8781560015069509140550) (lf 3441003) (lf 3441003))) (node (node (lf 2080595991) (lf 126452293746728) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 1103464381473275916) (lf 48933703852103) (lf 48933703852103)) (node (lf 13651140118577370775602) (lf 936830091722489876) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 94560953106443))) (node (node (node (lf 1409359877) (lf 126452897726550) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1116992771199778870) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 114361558327376) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 891809487940616224) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 819740902544556060) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 1117002666804461640) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212510) (lf 828753600028393480) (lf 15034212510) (lf 15034212510)) (node (lf 3162439) (lf 7969876242132420296752) (lf 3162439) (lf 3162439))) (node (node (lf 12282224791) (lf 954868679756480552) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 1035953265466703962) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 7453178237092054122508) (lf 1876169) (lf 1876169)) (lf 3375481)) (node (node (lf 10625756967207516209168) (lf 9150449846254446313516) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912455614601) (lf 1103486372243030036) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523817079) (lf 7674737328758622568468) (lf 8523817079) (lf 8523817079)) (lf 9329000488))) (node (node (node (lf 73735) (lf 8456454155) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 1035927978309894198) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 1103512763877933126) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195163) (lf 122059078811680) (lf 3195163) (lf 3195163))) (node (node (lf 5436219409) (lf 9150539909450900865052) (lf 5436219409) (lf 5436219409)) (node (lf 12819259563) (lf 1008922871206690900) (lf 12819259563) (lf 12819259563)) (node (lf 123709958095064) (lf 891813890416492552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391829) (lf 972886383511928902) (lf 3391829) (lf 3391829))) (node (node (lf 118759605043336) (lf 109959619084328) (lf 118759605043336) (lf 118759605043336)) (node (lf 55531042021381) (lf 1117015860944126048) (lf 55531042021381) (lf 55531042021381)) (node (lf 893029) (lf 7305703363693911605260) (lf 893029) (lf 893029)) (lf 3359103)) (node (node (lf 827397) (lf 9150539918246993887276) (lf 827397) (lf 827397)) (node (lf 6107521091) (lf 1103500666028621846) (lf 6107521091) (lf 6107521091)) (node (lf 25233924214) (lf 828753600967917590) (lf 25233924214) (lf 25233924214)) (lf 1008906381149601846))) (node (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 1116998268757917760) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 7674476113383164837896) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 1008892086894460956) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 8486529211176512684116) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 999907978054778888) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 7969930293024530235454) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 123151745499176) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151028807) (lf 1103464381204840456) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958065) (lf 999910177346502668) (lf 1958065) (lf 1958065)) (lf 9060728843)) (node (node (lf 1035927981531652230) (lf 1008900881645305900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254455284219972) (lf 134703462531104) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1941693) (lf 7453367393773962166294) (lf 1941693) (lf 1941693)) (lf 954873077803057159))))) (node (node (node (node (node (lf 155653) (lf 1008916276754251848) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 9150611975841031946284) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 134706147213344) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884832141374) (lf 999907978994302998) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1400971) (lf 136348502573176) (lf 1400971) (lf 1400971)) (node (lf 417811) (lf 105561572720704) (lf 417811) (lf 417811)) (node (lf 66526963769431) (lf 6124985639985762959368) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 7969849215037097885734) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 9150620974244193681436) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 9150621005030519259220) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789637) (lf 999917873659576328) (lf 15369789637) (lf 15369789637)) (node (lf 3539297) (lf 7674737355146901635140) (lf 3539297) (lf 3539297))) (node (node (lf 121506572181645) (lf 1026943867054456872) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723101360) (lf 7969669061156398088212) (lf 130857723101360) (lf 130857723101360)) (lf 954848891969896476))) (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 954863182332723254) (lf 7315234829) (lf 7315234829)) (node (lf 5436465225) (lf 1103512761998884906) (lf 5436465225) (lf 5436465225)) (node (lf 3211529) (lf 8781541976481743814682) (lf 3211529) (lf 3211529))) (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 9150539933640156676168) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 999881589775319048) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424567) (lf 936849888971980842) (lf 3424567) (lf 3424567))) (node (node (lf 1237015) (lf 94566456066088) (lf 1237015) (lf 1237015)) (node (lf 869299194305118384) (lf 1117018059967332438) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 999880490532110348) (lf 16577781959) (lf 16577781959)) (node (lf 3244399) (lf 8781623065464292442182) (lf 3244399) (lf 3244399))) (node (node (lf 14966579355) (lf 7822239236948668891180) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 1103489670241091596) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (lf 109955994943495))) (node (node (node (lf 172037) (lf 9060728918) (lf 172037) (lf 172037)) (node (lf 3154468903) (lf 100064014581814) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 1103500668712976446) (lf 5839151123) (lf 5839151123)) (node (lf 3195157) (lf 114361557975072) (lf 3195157) (lf 3195157))) (node (node (lf 7600842271574581133446) (lf 7822320292945868685340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076626847213796245654) (lf 1008916276150272072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 7969741112153366380552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 8781541988576371720240) (lf 3342663) (lf 3342663))) (node (node (lf 14563860617) (lf 1035933474257109032) (lf 14563860617) (lf 14563860617)) (node (lf 15235342531) (lf 1117019159478976602) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 882782497342226444) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 6644097059) (lf 8412616112101741101100) (lf 6644097059) (lf 6644097059)) (node (lf 114912455598217) (lf 1103500665894404116) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800663) (lf 999913476418306068) (lf 8523800663) (lf 8523800663)) (lf 1008900883591462956))) (node (node (node (lf 1237127) (lf 1117015861950873696) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 8412616123096857378880) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 134705074274384) (lf 121510330671253) (lf 121510330671253)) (node (lf 3440925) (lf 1071975465952673824) (lf 3440925) (lf 3440925))) (node (node (lf 14026940553) (lf 85769021210652) (lf 14026940553) (lf 14026940553)) (node (lf 104466222497946) (lf 116556688965716) (lf 104466222497946) (lf 104466222497946)) (node (lf 6913040483) (lf 7231979435594699227144) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 972891881070067792) (lf 3359063) (lf 3359063))) (node (node (lf 10537361555) (lf 1035944469373550632) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276696404162) (lf 1035953267077333092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909)) (lf 3506559)) (node (node (lf 56628540153895) (lf 94565114232876) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624688778) (lf 1103475377529241626) (lf 13624688778) (lf 13624688778)) (node (lf 16711884985) (lf 7231916392896497319958) (lf 16711884985) (lf 16711884985)) (lf 900825487650652224)))) (node (node (node (node (lf 286731) (lf 109960223342664) (lf 286731) (lf 286731)) (node (lf 10994736874783047434250) (lf 1035922480751755308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 101166210834470) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 999917874599100438) (lf 3195139) (lf 3195139))) (node (node (lf 80999653353768227677749252) (lf 900805692213231644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 1026926275271098432) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 7305577260705321746440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326251) (lf 7969876236634862157862) (lf 3326251) (lf 3326251))) (node (node (lf 1946329107) (lf 1116978477951549468) (lf 1946329107) (lf 1946329107)) (node (lf 12819292335) (lf 1117009264277127252) (lf 12819292335) (lf 12819292335)) (node (lf 61029808365639) (lf 5682263784414951669772) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457381) (lf 7969930296323065118788) (lf 3457381) (lf 3457381))) (node (node (lf 990895282651873420) (lf 123153758814248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 1103490769484300296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974899) (lf 7305604288900155785236) (lf 974899) (lf 974899)) (lf 85769020735499))) (node (node (node (lf 1597579) (lf 1117009265149542484) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 954863183674900534) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1103500667773452336) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326217) (lf 882796790993436704) (lf 3326217) (lf 3326217))) (node (node (lf 1302673) (lf 7379517370382741323804) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 1035937872303800392) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388194831515674) (lf 747672307484590088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3350935) (lf 891813893100847152) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856606773254) (lf 100061598367784) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115490054320) (lf 136347495776342) (lf 106115490054320) (lf 106115490054320)) (node (lf 9076870067985174806694) (lf 7453160222693544607756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 999917878491414608) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793629) (lf 8412535047308448284716) (lf 53328528793629) (lf 53328528793629)) (node (lf 12101460473106039078920) (lf 1103500665357533196) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763)) (lf 9060401192))) (node (node (node (lf 10000343173) (lf 126452897726554) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 9150593966940080570422) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1103496271069052996) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 891820483057057824) (lf 3162391) (lf 3162391))) (node (node (lf 3288473613) (lf 900805694495195164) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1026930674659786824) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 828759097586614280) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457357) (lf 882809992917844030) (lf 3457357) (lf 3457357))) (node (node (lf 14564139157) (lf 954873077803057192) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261412394) (lf 828753600296828940) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375485)) (node (node (lf 1017911383730471075) (lf 900814491930394668) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14564335817) (lf 1103475377260806166) (lf 14564335817) (lf 14564335817)) (node (lf 7986667575) (lf 999883789738131478) (lf 7986667575) (lf 7986667575)) (lf 94567328989228))) (node (node (node (lf 9740061023700435124228) (lf 125351439925259) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11215841098488869093392) (lf 8486457142587358347328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 134706148130926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211553) (lf 7305703377987562766374) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 1026906483659063324) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 116555346821204) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 7674728314962298044424) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 130856783380590) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236557) (lf 6040502312) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 1117019159479009382) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 7969849200743446724620) (lf 69826438291535) (lf 69826438291535)) (lf 105562176487435)) (node (node (lf 88859811084653856798556166) (lf 1026915279752085548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 1103500666297057306) (lf 5436432397) (lf 5436432397)) (node (lf 1007707) (lf 8781442895090918227990) (lf 1007707) (lf 1007707)) (lf 1026926274868150283)))) (node (node (node (node (lf 548899) (lf 109959619084299) (lf 548899) (lf 548899)) (node (lf 783720904639398026) (lf 8265006136212335362102) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1103496269055787046) (lf 13893198023) (lf 13893198023)) (node (lf 3293443) (lf 891797393312579610) (lf 3293443) (lf 3293443))) (node (node (lf 702640716170477700) (lf 1008892084880736284) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 20669939732) (lf 1116998268758081600) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930389) (lf 5682272789415183171592) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 7969885243834116915238) (lf 3309873) (lf 3309873))) (node (node (lf 10182981046450943836164) (lf 954857684640038952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356162593) (lf 136347495645270) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 6493920523659648335884) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 7674755370644922777670) (lf 3457383) (lf 3457383))) (node (node (lf 2214846491) (lf 125352782102568) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 134705073684488) (lf 44535120453701) (lf 44535120453701)) (node (lf 811091) (lf 101165002129428) (lf 811091) (lf 811091)) (lf 85770967695388))) (node (node (node (lf 7158066364012550996100) (lf 123154362794070) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1008906378532274230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 134703463465030) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260685) (lf 122056931065888) (lf 3260685) (lf 3260685))) (node (node (lf 1433739) (lf 8486322014807327686684) (lf 1433739) (lf 1433739)) (node (lf 105015642841255) (lf 1008916274136957000) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160135106716) (lf 891787497707929608) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522881) (lf 7305766433879904206896) (lf 3522881) (lf 3522881))) (node (node (lf 84023517546408279781031942) (lf 100062672109608) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 123152416637018) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 828747003226963980) (lf 2040039) (lf 2040039)) (lf 3473779)) (node (node (lf 10625756950164884652048) (lf 864785692495446060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 110514274869385) (lf 1103473178103300116) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 7453367392674450538516) (lf 2007269) (lf 2007269)) (lf 125351036780555))) (node (node (node (lf 13221666949) (lf 136348502523994) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 1026920779055136822) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522515988) (lf 1103496271203270726) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293463) (lf 909835981346619424) (lf 3293463) (lf 3293463))) (node (node (lf 5435957257) (lf 954848888949997596) (lf 5435957257) (lf 5435957257)) (node (lf 12819341483) (lf 109959619362888) (lf 12819341483) (lf 12819341483)) (node (lf 123710025179345) (lf 7674638242969750470664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244369) (lf 972885284000301124) (lf 3244369) (lf 3244369))) (node (node (lf 118759605059732) (lf 1026930672914726952) (lf 118759605059732) (lf 118759605059732)) (node (lf 6778593349) (lf 1035951066711900256) (lf 6778593349) (lf 6778593349)) (node (lf 7315742821) (lf 7305676342096147333132) (lf 7315742821) (lf 7315742821)) (lf 3473789)) (node (node (lf 827433) (lf 8412670155297269645356) (lf 827433) (lf 827433)) (node (lf 1663051) (lf 1103489670912180246) (lf 1663051) (lf 1663051)) (node (lf 136356019617974) (lf 972859988789952534) (lf 136356019617974) (lf 136356019617974)) (lf 954863185621057590))) (node (node (node (lf 13490069641) (lf 125353386295396) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 1008911876090413120) (lf 12953460911) (lf 12953460911)) (node (lf 65426780905495) (lf 630578716770140168) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178789) (lf 855785095410728998) (lf 3178789) (lf 3178789))) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 1008922871877861460) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 7453376393276635529224) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 7674737351848366751806) (lf 3473755) (lf 3473755))) (node (node (lf 1279038238836817932) (lf 7114244136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47833655337027) (lf 16443179131) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503584176538181550126) (lf 7674737324360576057356) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123154362793995)) (node (node (lf 819750800901554310) (lf 94566456442924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383245) (lf 12349038624) (lf 5436383245) (lf 5436383245)) (node (lf 2007261) (lf 122058139942934) (lf 2007261) (lf 2007261)) (lf 105560230330379)))) (node (node (node (node (lf 1204357) (lf 116554273030155) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 8265042165009354391606) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 134702523826218) (lf 16040714439) (lf 16040714439)) (node (lf 3514795) (lf 7969741122048971030554) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 1116978477548240924) (lf 253969) (lf 253969)) (node (lf 65424633159703) (lf 954873078205808712) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272265) (lf 828744803935240200) (lf 15101272265) (lf 15101272265)) (node (lf 3506485) (lf 999917875672842278) (lf 3506485) (lf 3506485))) (node (node (lf 10537312389) (lf 1026915279751708712) (lf 10537312389) (lf 10537312389)) (node (lf 175926222913568) (lf 1117015860944044118) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 4228112411) (lf 136347495776296) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1103466580496564236) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 972858889278324756) (lf 2023669) (lf 2023669)) (lf 100064618266664))) (node (node (node (lf 73733) (lf 9060565078) (lf 73733) (lf 73733)) (node (lf 3288719403) (lf 1008906378532306998) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 134704671424600) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 936845484885409824) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 8412580074508629049372) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 8412724213885960978504) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269275294) (lf 7231871349203642138632) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 999906881227489328) (lf 3211591) (lf 3211591))) (node (node (lf 819742003734659206) (lf 105558888153128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 125351439925338) (lf 14161584323) (lf 14161584323)) (node (lf 2040009) (lf 7674539165976971395084) (lf 2040009) (lf 2040009)) (lf 3408249)) (node (node (lf 1335331) (lf 7822320301741961707564) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 1103489670777962516) (lf 14564270279) (lf 14564270279)) (node (lf 8121147495) (lf 7969885233938512265236) (lf 8121147495) (lf 8121147495)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 1116992771199942710) (lf 16040452267) (lf 16040452267)) (node (lf 121510330785989) (lf 1103496271471706186) (lf 121510330785989) (lf 121510330785989)) (node (lf 3244315) (lf 1071965570347876384) (lf 3244315) (lf 3244315))) (node (node (lf 9731940489) (lf 954848891365916700) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 1026937269984608340) (lf 12819194011) (lf 12819194011)) (node (lf 123709958095056) (lf 936849886690279432) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424597) (lf 122059079745606) (lf 3424597) (lf 3424597))) (node (node (lf 1269787) (lf 116554004594728) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 123153758896224) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 10773348923201055637508) (lf 954857687458938924) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 7181393995) (lf 134705073799190) (lf 7181393995) (lf 7181393995)) (node (lf 206716307161176) (lf 7305658333195195957270) (lf 206716307161176) (lf 206716307161176)) (lf 1008906378532012043))) (node (node (node (lf 352267) (lf 126452897923174) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 105561572687936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 7969624018563054534664) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 8486529180390187106332) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956079) (lf 1026937270387376212) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876069) (lf 8781541966586139164680) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 999913479236878398) (lf 3408225) (lf 3408225))) (node (node (lf 121506572230805) (lf 125351037190184) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 1103466580228128776) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 7969930265536739541004) (lf 16040730801) (lf 16040730801)) (lf 85770966990876)) (node (node (lf 8486322024707295297670) (lf 9150593961442522431532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254454881517580) (lf 134703730999328) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1810621) (lf 7674728322658879438870) (lf 1810621) (lf 1810621)) (lf 954873081225707592))))) (node (node (node (node (node (lf 286725) (lf 1008916274136809483) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 1026915281496997932) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1103475378334548006) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884832075838) (lf 8781541974282720559126) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1663115) (lf 774704900767809564) (lf 1663115) (lf 1663115)) (node (lf 3691405347) (lf 8412724209487914467392) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 828743704423596040) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 999903582021468198) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 1035913684658733084) (lf 14161240211) (lf 14161240211)) (node (lf 12953575607) (lf 1035944470984310868) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 8781623031379431981064) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 7969885260326791331908) (lf 3375461) (lf 3375461))) (node (node (lf 846763051944411276) (lf 1035951066443415592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821735768159698950) (lf 134702523547656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007735) (lf 6125012668180596998164) (lf 1007735) (lf 1007735)) (lf 85770967367708))) (node (node (node (lf 1597575) (lf 116555346771979) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 954863182601158710) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 134702523875376) (lf 6510223433) (lf 6510223433)) (node (lf 3227913) (lf 999917874867535898) (lf 3227913) (lf 3227913))) (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 954873080621727816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558312547387064394) (lf 693629111553441800) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3473719) (lf 7305793452179133595690) (lf 3473719) (lf 3473719))) (node (node (lf 47830836371475) (lf 900819985864507432) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115624304824) (lf 125352782102614) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 8781316788803793485836) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 1071978770393317446) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 819749695953223724) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 1103490769752735756) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 999890386673778708) (lf 2023635) (lf 2023635)) (lf 109960223064104))) (node (node (node (lf 4630683653) (lf 8456421387) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 8412724203990356328502) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1103512763341062206) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 891817184522125344) (lf 3227925) (lf 3227925))) (node (node (lf 1187857) (lf 900805693153017884) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 8486529204579442917448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556769360) (lf 999890385868472328) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408201) (lf 7969930285327948841008) (lf 3408201) (lf 3408201))) (node (node (lf 14564139159) (lf 105560230330408) (lf 14564139159) (lf 14564139159)) (node (lf 14161633475) (lf 136347495776346) (lf 14161633475) (lf 14161633475)) (node (lf 58830516477995) (lf 891789696731185164) (lf 58830516477995) (lf 58830516477995)) (lf 3539321)) (node (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1103512760522489876) (lf 14564270277) (lf 14564270277)) (node (lf 8523800631) (lf 999917874464882708) (lf 8523800631) (lf 8523800631)) (lf 1026915279751708683))) (node (node (node (lf 1368199) (lf 1117015860944044043) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 900825485704495168) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 1103512764549021776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3490077) (lf 828755801064947750) (lf 3490077) (lf 3490077))) (node (node (lf 14027202705) (lf 1116978477548617756) (lf 14027202705) (lf 14027202705)) (node (lf 103366039781530) (lf 1008922871206723668) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181475939) (lf 7674701293364533772296) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 122059750834256) (lf 3408215) (lf 3408215))) (node (node (lf 711654513434574986) (lf 116555346772008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 954873085387358340) (lf 1117018059967381604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1957999) (lf 972878683977744396) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 56628540137507) (lf 1116987273641639980) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 134702523695130) (lf 113263322349706) (lf 113263322349706)) (node (lf 1121531563521802424) (lf 7305703369191469744150) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 954868683179196480)))) (node (node (node (node (lf 548875) (lf 109960491778120) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 1116987273641803820) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 1103489671985922086) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 747682203089240090) (lf 3227907) (lf 3227907))) (node (node (lf 95118293082253) (lf 954848888546983964) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466531) (lf 1026926276613275712) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 7674512142180183867400) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 999906880556400678) (lf 3178801) (lf 3178801))) (node (node (lf 5704425491) (lf 819749693805658152) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 123151745499222) (lf 12819292319) (lf 12819292319)) (node (lf 61029808365607) (lf 666609712812425228) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506533) (lf 999913479639531588) (lf 3506533) (lf 3506533))) (node (node (lf 8117414155484147122316) (lf 1035953265466703912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 1103492968507588616) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007715) (lf 7674539170375017906196) (lf 1007715) (lf 1007715)) (lf 1116978478555529244))) (node (node (node (lf 1335443) (lf 116557293273172) (lf 1335443) (lf 1335443)) (node (lf 846773498580123788) (lf 9150539923744552026166) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448521) (lf 134705074012208) (lf 14027448521) (lf 14027448521)) (node (lf 3178765) (lf 891803990382395424) (lf 3178765) (lf 3178765))) (node (node (lf 1433745) (lf 7822239228152575868956) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 109958277021768) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 792708304429383688) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 936849889374634032) (lf 3408193) (lf 3408193))) (node (node (lf 10256777031044682629126) (lf 1008906378532012072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 8456585302) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 7674521151578461880332) (lf 1892581) (lf 1892581)) (node (lf 3359091) (lf 8781623070961850581072) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293661) (lf 8486322023603420708908) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 1103512759985618956) (lf 114912455614661) (lf 114912455614661)) (node (lf 1728691) (lf 7969786154746709934100) (lf 1728691) (lf 1728691)) (lf 123154362794024))) (node (node (node (lf 13221568645) (lf 126450683035659) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 1008906380545622070) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369429) (lf 1103500669115629636) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211543) (lf 936856480001851424) (lf 3211543) (lf 3211543))) (node (node (lf 5435957261) (lf 9150485866255372320796) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 9150620998433449492552) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401054597152) (lf 7231916385199915925512) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490125) (lf 891820490707484740) (lf 3490125) (lf 3490125))) (node (node (lf 14564139145) (lf 109956934729768) (lf 14564139145) (lf 14564139145)) (node (lf 4899512387) (lf 1026943867457142880) (lf 4899512387) (lf 4899512387)) (node (lf 109412288167125515646877738) (lf 7305658327697637818380) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391869)) (node (node (lf 335907) (lf 954857684774584364) (lf 335907) (lf 335907)) (node (lf 14027399305) (lf 1103478675795738646) (lf 14027399305) (lf 14027399305)) (node (lf 16712130791) (lf 747680004065984534) (lf 16712130791) (lf 16712130791)) (lf 1116987273641295883))) (node (node (node (lf 9740205138888510980100) (lf 1117018060974129252) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 954868681233039424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 5460866824533992112136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244321) (lf 7453277330577507614758) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 1035913683048022044) (lf 1812111379) (lf 1812111379)) (node (lf 1548445) (lf 1117009263874228308) (lf 1548445) (lf 1548445)) (node (lf 6913024067) (lf 7969876220142187741192) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 7305793463174249873470) (lf 3359067) (lf 3359067))) (node (node (lf 15944730714125) (lf 123151745466408) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404100) (lf 126452293779558) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 69826438291503) (lf 7305793435686459179020) (lf 69826438291503) (lf 69826438291503)) (lf 109960223064075)) (node (node (lf 88859811120685952419553286) (lf 1035922479141044268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7315480645) (lf 134701314785312) (lf 7315480645) (lf 7315480645)) (node (lf 1007725) (lf 882806692101259286) (lf 1007725) (lf 1007725)) (lf 1035933476472012864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292945492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1103500667102363686) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 936833390257373210) (lf 3318163) (lf 3318163))) (node (node (lf 774698310208405636) (lf 1026906483658653724) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 105561572851776) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 675614713043927048) (lf 15101272277) (lf 15101272277)) (node (lf 3375413) (lf 999907980068044838) (lf 3375413) (lf 3375413))) (node (node (lf 10537312403) (lf 94563771711528) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028272) (lf 8456454230) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 828743704692031500) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 7969903275824812474438) (lf 3359083) (lf 3359083))) (node (node (lf 2214846487) (lf 126450951569448) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1103512759717183496) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 882786895388737556) (lf 811059) (lf 811059)) (lf 85770362912779))) (node (node (node (lf 1089541) (lf 123151745466379) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674252) (lf 1026920777310191670) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 134703731900490) (lf 15101206673) (lf 15101206673)) (node (lf 3293453) (lf 891806189405683744) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 819740901202378780) (lf 1695883) (lf 1695883)) (node (lf 105015642841239) (lf 1026930672914874440) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212558) (lf 936823494652723208) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 100064014286888) (lf 10671546515) (lf 10671546515)) (node (lf 97322144410151951708749891) (lf 1117015860944044122) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892553) (lf 7231817308207136849932) (lf 1892553) (lf 1892553)) (lf 3506547)) (node (node (lf 10625756967207516225564) (lf 8412580083304722071596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 119311039013063) (lf 1103475377126588436) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007253) (lf 7674728321559367811092) (lf 2007253) (lf 2007253)) (lf 126450682626055))) (node (node (node (lf 882786900221427845) (lf 136347495645195) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040468655) (lf 1035927976967716918) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 1103500669249847366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 936857579513495584) (lf 3326231) (lf 3326231))) (node (node (lf 3288604689) (lf 8265096193911231774748) (lf 3288604689) (lf 3288604689)) (node (lf 12819341467) (lf 1117002667207360584) (lf 12819341467) (lf 12819341467)) (node (lf 123709890961617) (lf 7969786148149640167432) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342673) (lf 122058945527876) (lf 3342673) (lf 3342673))) (node (node (lf 972878684649324680) (lf 109958276907048) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 55531042054213) (lf 9150621011627589025888) (lf 55531042054213) (lf 55531042054213)) (node (lf 893035) (lf 828759097855049740) (lf 893035) (lf 893035)) (lf 3506557)) (node (node (lf 368645) (lf 8486457131592242069548) (lf 368645) (lf 368645)) (node (lf 6107553867) (lf 1103490770423824406) (lf 6107553867) (lf 6107553867)) (node (lf 2039929) (lf 122055857274902) (lf 2039929) (lf 2039929)) (lf 100064618528822))) (node (node (node (lf 900799099506311300) (lf 125352782102539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 1026926274868330560) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557713788998) (lf 7231754255613330292744) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3195173) (lf 882806693175001126) (lf 3195173) (lf 3195173))) (node (node (lf 5570224147) (lf 1008892085552283676) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 7969885257028256448574) (lf 3490139) (lf 3490139))) (node (node (lf 1279039888305586188) (lf 136347495612456) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56629748359235) (lf 1103458883646619656) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407076245678) (lf 7969885229540465754124) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726475)) (node (node (lf 1035923583015338118) (lf 8412724198492798189612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315529741) (lf 134702925594656) (lf 7315529741) (lf 7315529741)) (node (lf 2007229) (lf 999903580947726358) (lf 2007229) (lf 2007229)) (lf 1116998269764829248)))) (node (node (node (node (lf 1335429) (lf 1008922873824018516) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 8412616117599299239990) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 1103490771766001706) (lf 16040845519) (lf 16040845519)) (node (lf 3547567) (lf 999890387076431898) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 85770363011100) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 8265096218100487585864) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 7231799291609604079624) (lf 16711950553) (lf 16711950553)) (node (lf 3522869) (lf 8781623047872106397734) (lf 3522869) (lf 3522869))) (node (node (lf 14295474325) (lf 1035922479140667432) (lf 14295474325) (lf 14295474325)) (node (lf 106115691421881) (lf 123153758814294) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577847527) (lf 7453151215494289850380) (lf 16577847527) (lf 16577847527)) (node (lf 3506539) (lf 999913479773749318) (lf 3506539) (lf 3506539))) (node (node (lf 4228112407) (lf 8456585256) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 134699569905676) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 828753600833699860) (lf 2007267) (lf 2007267)) (lf 100059182333963))) (node (node (node (lf 4630585349) (lf 7114244107) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1026920777310224438) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 16443490488) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 972874282441244704) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 8486367050803601473564) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 8486511190180933402696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 7305658325498614562824) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975))) (node (node (lf 10134659209) (lf 105559156588584) (lf 10134659209) (lf 10134659209)) (node (lf 15235326147) (lf 1117018059967332442) (lf 15235326147) (lf 15235326147)) (node (lf 136354878750920) (lf 7969687071156861091852) (lf 136354878750920) (lf 136354878750920)) (lf 3424633)) (node (node (lf 319523) (lf 900814489246040108) (lf 319523) (lf 319523)) (node (lf 119310502125705) (lf 1103490770289606676) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147479) (lf 999907978860085268) (lf 8121147479) (lf 8121147479)) (lf 136347495235595))) (node (node (node (lf 319495) (lf 1026943867054456843) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 100064014712886) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785941) (lf 134705074225226) (lf 121510330785941) (lf 121510330785941)) (node (lf 3277083) (lf 972891874627551264) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 85767947468828) (lf 11879456909) (lf 11879456909)) (node (lf 12013887643) (lf 1035944469373567060) (lf 12013887643) (lf 12013887643)) (node (lf 123709958062288) (lf 972878683709308936) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473749) (lf 936859785516154954) (lf 3473749) (lf 3473749))) (node (node (lf 10404098780955983101962) (lf 116554273030184) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377215173) (lf 1117015861346893920) (lf 125908377215173) (lf 125908377215173)) (node (lf 892973) (lf 7969786150348663422988) (lf 892973) (lf 892973)) (lf 3408255)) (node (node (lf 30239321546787) (lf 94564040491052) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829174300739) (lf 1103512760656707606) (lf 58829174300739) (lf 58829174300739)) (node (lf 25233924184) (lf 7674593214670058078230) (lf 25233924184) (lf 25233924184)) (lf 1035927978913873974))) (node (node (node (lf 614411) (lf 136348502524010) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 1026926274868363328) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 5534689829625983565832) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 10403111059) (lf 1026906484061798428) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 9150611997831264501844) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693667) (lf 7969930263337716285448) (lf 7315693667) (lf 7315693667)) (node (lf 3440993) (lf 999917877283455038) (lf 3440993) (lf 3440993))) (node (node (lf 103914386186381) (lf 7114276904) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687883331) (lf 134699301470216) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941713) (lf 999913475881435148) (lf 1941713) (lf 1941713)) (lf 774704906874748956)) (node (node (lf 3288670247) (lf 1008900882987483180) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 134704133701664) (lf 1695823) (lf 1695823)) (node (lf 134156258083004) (lf 7969876227838769135638) (lf 134156258083004) (lf 134156258083004)) (lf 109960223178824))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c14d9034a13b0c54137509b9e8a3cd204bc081042e025a1c8c06907211aae37d86aa8cb31d2432c50999f9e07c284bc0ed02594256018836ca127020c0d2907ca12314f4169507580ce41d2847c1390211423605680b109813f6e20e8fdaa11709742bb463f817e1302252c4a51e85029e31f80a6a113050c1645087893a1382842c025003e420e1e08076a103039c20780c4a0ff11047a4507d81ce41ee20880c48c931c9c3245079842e09b283bc315036541d629181f6a0e701f480450718d76188a30bc05b00fe185c82c505780ce0ee482b506f810a0944062506d84f603127fbc0a71fee04ba1f3c08707cd41ae033825301893f6e1308fda8013016c00443e3810e105c1f1505180b64142834c4110981419e208906589aa12f2831c05b007a01c2340c29b0d01418620f84c0a0bf1034801505da0161a2282cc40100b60cd482c505b80b641661ce83848c7b029c31e900b00e1415e294838e801300240375055876e10e2829c05b025d414601e820500d918e631c80a6a09f3f3c0f6504b8536412a398c7510e62166a826c4c308553ffe02d8ffea097092c1008680a09309e41945047a0161a4a822c4d5096d410e02d803d00dd41060688203047e1a027ffc2011ffd40fe10080d100b63ffe01e806c9fb714ac2bb4271862a09c2340c05b1ffe1bec34081eb0022001c7ed4fff80b618ac32a8ffea07b085c13e4fe3802e029c7f1860c8d8b1ab4362463b8c76029a81dc0df04f940e680681b2a06f016c064808d00de402c319503581ea04b2819c4410951082603e8208a06309a418e502f8ca219ba1c4c069081e0ce41c4468b8d161bec31b502d8e7e1ac2815c25303e940a62ed90278be21cf43a8874ea04b3ee414a502385a20c9a30ec61d0dc140867c084c8a03f40743adc75b0e7540762dd85daa0371d7c378c7510de11cfe3a0873e8c831904053501985960c9a80bc43309c14056260841109c1404e37587030ec91b6e3a886da8c0b1714302475b8eba1d6c7dd46458c8a1d2c312501188260312342c7490d09403e0e1851303e119f639c867ca01b19bc805c7390c4d3fd602f82031fe9402602e80a71fee04d2801c08707c53ee67dc85da9ffb020404b46878d0e3ff41364ff5807601b2318c74b0c611a3e347826c9e87166c2f88f430e5d19ee31086048c871d2c343461980be400a30bc6c5014e1864321460b8cf61a0430586170c461b0c7fa50078c7a029a7facff500e11afe39c86bea00b1a0437d86c2a007070c0f6500181ea184a7ffc06d000a04b27fec74b0d213fee043840d01893fe67fb80a68c27184c05346518e7219427fbc6510e7218f2309c6130c7d1a5630b86949feb00241c2464d8e9219327f9c04b1fe314dc03b4fef80ba00f40688fed80da3f360538fcd0c45197e393865e9fd70ebc1b44fe983aa2c62329c6bb0cd5184e30986530259025604080949faf3f5c33d4fe7833604b27f2c7490cf5196e3a5865a8d771d2435d4fe38e9618ea7f0c66b03693f7e0d980a71f9a19aa7eec0ad04f919fe32987270cfd3f6e096806d1fb319347ebc7490c453f563a586449ebb021c7ae4fd38c2e1a027e8c75f0e331d4438c4fcf8d02029c30b86408d1f029c3478fcd8e9218e27e5c5bb1f66180a7e4c06906720e327a8c04f1ea13f1e2e18f3d8c0618863ad86210e9b1d342f846a98b763cf230fc61f0d513f160e481cb0b613f0e29a8a009f83126c2d982d10bcd187630e87449f673ecc3ad4fbf8b7a17627dec10b02a53eee2dd8f989f731cf434cc7510d31177639e85dc9f6f1bfc30dc61b0e7e17627dac73f0c361ac418b4fb38c421cec2ee4fb186a6114a7d7c5c906fa11da7d6c5d11f5716cc16785e69f3f17c42658f9f0e9d3ea62e885b3059a179a7d3c4c9087a1bfc7d2c6dd08a93e8e2e386048d431d743504fa1898e1b6c7cfc7510df93e760d783189f37047c0c54f998bd2181234dc69b0632186c3584f61852a17c47b0869a9f2f109c26347338e66166a36ec7410db91bbe377875d0cc13e5619085850bf217942704f938db23e463ae86ee9f1f166c37987410e653e3623b86d90dcb1d743724f8b85c60b9414782149f131d0434d4f8784b208527c2c5d91f07131c7c0c73f0e821bfa7bfc5c705f60a7a7bec47f1ef710f42294f79803a00c41b34d739ae6087c75d4f77810e10541a083e69eeb09b433d87490d1d3dce17682e69ee302b405884b89edf0bc42ff4f6d80d20e22000c009000a0004201839b08e20e0c0978f6b8d823da639386529ecf0e2c28dc51b0a4a16c27b2c0b7017a00d27b1c5f10e163d863a087529ebf01a420a83889ebb105c1f34f5b883e03127acc063079e01da7abc06301c601da7aac063079601da7a9c4d30bfd0f86043833b07c112ee2078069075e0ce41c544b78976030425b4f5180c603941e280769e9f018c20783bb07150f8620683e09e9b103c1dd83889e9717c418b874f0ea21aba7a4c5ed07ba155c7a3c4a71e8b17c43778f438eba1d322a6c5ed0aae0f742a64f418e7a1c263a887089e7f17b41ee84ac885b10b421a80c49e7b176c301873b1e771d743ad4f39820e059a79bc48f0bbd3c062e085dc8893111c22480349df33c0477c85131d0d3cd62f68441094d3cce24184271e6128d67998a1b091e28d2799c485090e2872798c37d0751) (ReplayFast.packedGroup 6 0x10548ad4ff9832e3fe4099517b85ee081c17051798b1218028bbc30722eb0a241705171a2e20cb28b9c2f7064d45c686884e0a2df079473a516d887a11f422a5167887a459a8b5c605099245a63808764a2cf11f430284550dba1d828b2c49f22c712c426d5161895e17fa8afc4af08cd457612d8310a2b70d041c551598ac217fa8abc5b322ab0bd42b185fe86df17a439a436586ca00841b751538dc21d3a8a8c11108b5448e2aa9122a29f1b6c38485030b2a114a8a6c35f08dd452e14082fb0541452639a871d0a9d451e37991458e7e176a8a1c481228344e422a513f85ee0b8a89ec6fd098d44ee2dd91398dc244de3a285d8a26b16ec2ec506d84e641b2899c2ed0bfd44c639f8f00a25f125c26c512d88f644ae08f8468a253199c893c11102e921e638e8734909f213c2ab8878909f21e42f5807b00fe01f43a7874d0dee1c5c2a78595095a213a892c2790b09448e03f807d2231448681385d8a23f01ec03c8173835e05ca88ed0330c37186c379511b882210dc062511989ce153a88bc43f0959445602f86c30d7e3f4c889d007001a07b2888c07f081218e21d8c33907623db2887c053012944360cd819d1bed41c61c2907100e1442e020805d01961aac3a5864d0c5d1aae0b8808c860b090418a86410d560c12884c4b10321441e01f8399070a4416838806ea2073aec76083a51d6d3aee1cc839f1d75440624e84de8d73023435c81b4a1ff038c7aac04f1ea943f60cf829b02591a1e1018686a1f70f4403b50f980a63ff287bc411097d3ca679484031e3143d611585fea1e712cc2ff4345868a0d0c2d850f19fae07b2877c29b206a19fc0f550ed887e129a875c1bf1ffe3f5c0f550e9864617fa873c3a700de439631686d70855438e2c085fe9fc319347f050d786220bbc86b50e18492401a86fc0c30871437600c8094a1b7014404a50d98622435e14482e6a1ab196c33681b2a1a70c2c06250d184aa06ac83e50cf83563d6a866c0fb02791ae6318866c866f0cdc35c4f5b84c63d6a865c41b071d403680681b4a1930ce4863c41b1ed93fc680586470ca23fc40374ff381ae05c40208ff29eb303947ac4ff384363fca862c3b91ed9430e2078f6ca18313140da50bf8a420e4285ec12f21773da430850b9881e10e285bc57f0bfd42d60708185012942ce19c8f6ca1630a5c16950af80660da2856c5b30bfd42ae02580dd1eb142a631c8fe0a14f114408a50a5835612e284bc33907211a2e345808ca107070c342820ca103142c1c8505b8c2a1a5a119c04b012908be11985fb045d414e1318310a09f1bac2cd50419f22129a81bc0e1012918ce0468633201601b2807c0e11ff9401619c836a9fe70234345820a9fe3045423f812e867f17c435a8318867b0cfc19e85b09fdf085c0494fcb80da3ec67ec8fe68d0f034c11e821903821a1c1054fa38c4218027b3c74f0e02131a163c43f1f610afe15f85a9058d1d7680283848eb3017c827467b8bd219ea3abc0691ecd185e20386168c1701843054755832e3fba138c24104e11d4e030900e8ea301e481b46a98bd21aa23a5c197212d1d260318ff28e83018c7f8473980d2420a39bc06921011cce0cb90528e5b065c820472b8806416a394c5e91f951c9e2f48fa280e3016c038406d80b601b2037c05b00dd15462f585508a9f17ac2a7454b8bd6152a2a4c5eb0a9112ae2f684aa894f17b4253415f80f6057a0f5c05f03d5082e03e820a82c301ec0b0438580c20e12046c07901190e0e0308382870f01841c341f180be07c20f6c05f03d907be02f81ee826b017409a412f80ba04ba098c05d026104ce02e8132825b0174096420d80fa0832300c5e90c0112b62f684ac895317b425446038bd2180a303c5e90c0d1c863a087328e271d0438946e98e821ba2352c7410d491c2e3a0870a8e071d4439b46638ea2198a307c7390c1d191e39c86468c731d2431c46098e92182235bc7490e411ad635b86b48d3f1adc34f46698d6e19a2380c7030e011bde38186f68dd71c0c37546e18e061b82367c7030d9d1b2e38186ca8ccf1c0c33343378e5a0cda38ec72d0e391c5639687148d9b1cb436646c98e5a1b22386c72d0e1918563ae86148e2f1d7438b46ad8d5a1caa36bc6ad0dad1bee37d87288cf31bec33c46ed8e4e1bb2338c7270ce118363a5860c8cef1d2c33b45f18eb217c23a7c7570be11cde3a785f08e6b1d542f8472f8ea617c22cdc7370b351ae639a859a8c2b1cbc2cd43378d720cda00bc615002d184630880168c1f183c00b460d8c1a005a304c609002d4286068805b2141428e02d819501a6080c01d816b21413f9e07a805d1fcd3e6e2598f9a8d2706543495057881e415a815c067205540ce2f690328c0b17a43024f87810a3e1a7a6c0691e99026e040809a83eb019c0fa43e5810e0f920fec06703f907e603381f883ef019c0fb41fb80ce07ea10ac085042911a62db8468871701a41c5413d80ca04f2049c0810125026604080988a1316d4284446f8b6e11ba235c5b708d5119e2db846688db16dc236407780c601da2f3c5b30bcd3ce60418f3882cf020c0b3438d80d20e321c7c069071d3d7e1a08f5ea14340e4036469380f603bc0b5815e8c4f189c39c869304e13fd60698ff483130bc41184187831217f40c3426b8482035c18a826aa13f07fc1365035833a)) (q (ReplayFast.packedGroup 6 0x34e60b8816b1a71492e326812ca2b316d48ac51078b761802653c22b04f9320614d824b1ff131d62478483108131ce14384a290d702ec05c886a863f0c7c169486b863e0c423d9c76f190631bc0b68c808edf1dbc63a816f194d1dbe0b8816b18e5141e2838368850f1ecc43585e5050e126c1c9806900c6009c00c876f2496336a3b7c39300c6009c00c839d072a441a2f0c3930bca01a403180270032126c41a85350a7221841b5837d0b37491c66d428790d61784932853d0ffe173424d87fd087a20142f2926d0ede1ecc034806700ca018c02c802700321e9c29a853924be20241b581e509ca39e465d8ddb181a39dc1bf80d50252166c01f8287231601ba2f0c53d00ca21ac2f285e100ce0b1413f880509361ff43ff926d0d3a01940319267052941c600a800720e149b603280630dc249a68b6926782160542932c4a10fa5497e250880aa4bb10f47d7525b85e209e4196524b873a0e8c29c836b1d9d4926032806302a1441e8838cd8991701a4645839d074636ca645c06900c632341ca8c8aa48f0e741d18ece9f5b009c00c850706d5373e2b285fe90d7496443587b300d2019c0318d051d3a3c8c1ce820124c921ae4358fad0a7a373c3d9806900c6009c00c853924920e6c1d383a106d233aa883c53906d5411e19891069b9f14f46e74f2f80d2019c0318cbf1d3f08147364dcf8f661f6c0348067100a1314717806700ca1ffc2388dce8fb701a4033806307360e9c65f47b3a4ba0b3c3d9886b0fb602f4055853d087201a4033806500c6330c6ef925f1d25341e033806319860814738486b8f5e499424187ac8fb721ac29a87db0906496a435c5350a7a492a3d9d25d059e21ac933853d0f65335e0ff820119ad1ece03380630a72341c6628e9b0b0615e401e87b31ce63a7c10280d30486411c0364d078a7214d40318d07040249a467f4d0780d21e743dc81e91e5e15e46838583248e49b47604d0780d2018c683851319f149b606987b31ffe411e823826c9e5f02e403480651c163c7414d85131df6414c797526980ce018c662858324d149ae17b82c88fb71f6c0f28860a4d307fc66b52498fa614d4924526785a24972932c53d0f4d498e034806500c63414652847119f5498617d8e86a4bb018c92c8ce110d6496492e525f873e11c43ff525d80ca01a47758edd1bea0e7c238853d0ffd496e41d87d703ca1eb292cc0bd017212fa92bc1f10cfe04d2435c5e5017a02e403384bf1d0221ac05c80bd097e17940348ee70af23b742898eec90d7179405e80b90942126c25f8027003214d429c880b104a21ac1b583571dad495617d872724a70c5c928c6b50ecd493e2598366a49b0bac194524b8fa649260f2880aa48f1eb41be87a6a48b01a40318cdb04063ab2921c5c9209e3eba920c0bd015610e291fc0bd004e0f9a91ec487090a1e9c21987aea47717dc11b40098c521b041ce8009070548e611f87588c17182c0f641cd8b5616bc0e65237842a48d6144923385da0b8a918c331072e0e0a917c1bf245b09340f6522b8966119a914c021004e00b4019844908d53d967b2838aa44f10741c55225816202bc2bb522380fa01ec665922185ba32aa90fc19b01ea04d290ec24503e1486e081813ca433037403b45718ae21a0a90bc20b0d1a15c635685708df71bec2b852158e6a1c742a452138e3a1bd28bbc2eb22ed48460138019202e0da2907c06500c6054a3d9c1d903a21eca906c06703ee00ac062520b85d617fa900c55b240148262238368a40f0d5c902c4e70a0547562c5858d23a9480e25884dca4030d5428151ff8a923f4430051fd89ca156c28183fb0d9e1c3a84ac01d212947ee17d83188137014c04d51f99cce39ec2a28e82a3ef126c2f350f1a1e201c28fac48f224147ce1f48e76a3e31b9423c51ef8b9613b47a1479382221e4a8f6d1ed1a5e0fa469451ed87da0fc46fe51eb805607d28cad195099147a621383531e1d479e24f85e6a3cb42ec3a551e38b36478637084529b2b0f7479a4d899b2a36240b68d16a3bf0a5434f87470bb11f362ab87cca3bb02040428236a39f0bc4040808504f2473a8edc2810529471617991c48df71bec32043db87ae0f6c7f14d59843a08646ac51d9887e11528ebc3dd0a9d475622a91d3852a474634f86e28a3314642d851cf8ac608d28e6c7350e1a140a8e5c71d0a9521e643c854aa39310fc7a451c78b820a842ec861f0e8d471604080830962063269ec17102d634f28e1c48b087e47067d2872ea37f454c22951bd8bfa0cb28ddc16f1a9546e612c81c703ed46de7ec812ca36b258c1aa894ca36708943814fc78bd215642b48fc6a363403c17a8094a35f017c0df8608a35b102419a8513070d46ae06680d718e9394e78984c51ca546a606f82291ff9469e76a83a31dc9469620e838ea347094410a51a19e82176a8cfd193018a020c173519d86b20d4c404519b87da46661f48d1a9e03409c7805105a20a0e0a80dd01b0951465e0cd80f502bd4656380874ea14f011c85345738a8a15ca8c9c08504b603128c8c25f03e919161d284510c8a01ba8c7c0ed01ea3432322c645022946362b18ffca31718343124ff780ba3fda82ed05d0411462610d9187838608228c2c1c1043a08228c1c5d30b61460611e81c10432082a8bfc0c3016207dc00f8076a2fb068407f813ca2b7) (ReplayFast.packedGroup 6 0x1e660e187588307115c649925f05aa0e7c363806700ca30ac6f58de104060bb40c18d31043e1e62615c4571926497c16a839f18ea0e4c0338027003230ac7398e3f01a2065c01e8201037e3ffc31186250c521a1433b8671036a387410b81dd09fa0da270ec0671ce6060c6af816d1c420b647518245230930ae22b8c9324be0b541cf8c7500ce034c6158e33032e00f4102806d0c5219c40da81b9062a3a1417682d7030638740b68d529857324c92f82d5040608fc1cf8393004e00641b485790a5e1ee43b4837b0a261d5473246c787260e641cf8c2b216e1b1a615d265189d1b1e1cf8399073a0e4c013801918c63c34283c5070bfd0b5622b87db1926497c1c9806905aa1b1c1d283a724da3c12363c06907263c741d1926d1e0d1866122861885ab497c649806905aa396406880671d2a31d43638f07007e30ac03682030b06440a615c06500d2380c72c819701a2019c74a80bd0172016401386230c5219c40dc83130b063b0411f872d062a0a5c77b90531e4a44441f38f168d8f324c032806905aa380c92f8e5900ce3a54211834d07521b1c34c858325023b0216acc9300ca018c16a8158863f080487542d5a4be0e943ed845719263af4269831f05aa484493885390f7a48f43d642d581a615e426980bd00d2019c03280271c9a37e47448c491e161cb414d8203047e322485b8eef1ade00e416a806d07ce3a9c3118f030a8a420a18fc5790b0601a403380651856440c7368de71c763b1485b921101a2065c1268539040243ac3408297063e3ad2938c26504063cba75ec39300d23c8c1d28ebd1e1149b674d84e0a4bf1f6c22b8c9324da497a937c21f0d1d322605580191911060e0558019030548e60ff9238a4db02f405c84c09f733ee48ed43ad8d920eb2932c027003216dc2da836aa4bf0e4c03480631a0a33ec1cb8cf11d7b136c74dc027003211941b34c938fb6115c0318c931d3613540a68ce09d37115c3ed8c931d363af40a68497072a018c66c919d8726322a75ec4571926018c93b4821a33a0d544104e9b99263a6c22b4c938fb6115c649839907460d34034925f09aa3af292fc069029a49b2649c7db08ae0e4c0348c9309aa053424b8c8b248e3b4a641c0d100ce01946fe8e8b032e320a84cce4d073a393a75ec14d1db9324e1c98497192536a62c18ebc9927322c0a68ed69917009c00c8366990740347ff47db98ea1f6c6418c8b10c1320e641828708ae0e4c92f8c7508ae1f6c6418c9300ce018c6d48cbb19b20e5466e8583199a3eb60ff87ae9b53320c0a6845699270e4c01380191926118c297836a99270e641ce806900ce1ebc0a6926d1cee160c9324c838fb631d4641839d073e324a641c0bd0172018c64184bf1a09322e1be88348fb73eb422b8da908f61f6c63a828710ca01a40338065029a491c9368e791be2390c41a85830b7e3ab42ec8c8b0e591f1617a87c49f5b115c6d48e9b80d2018c0a68cda9b5301a40318da9190633e26d4c7db072602f4055806919063c1c1d192788fb731d414388650fb6115a649c0671d361eba646c58d0529320e63a828719062192645c73d0d32476a3edc7db1907121c41a47db872602f40558439004e00641b384630fb601a40318c8719f11f6e03480671d2a1f6c749445798ea01a4033806308ae36846468c8708ae01a46418dbb00d2018c64683a71b7a322c1c98c7e9907018c03484571b7e01946428c82991346c485b4c8398ea115c0318069191a019c6d08583192636aa22bc45718ea0e4c64192411911324e10187ae99130e740338da3190f08043d74c838726115c1cc9271073e0e7463a80ab00ce019401380191906321c6c18da31b6e370c2688d9b01a2065c24b8fad06d617fc27e803d037e08047ff86250c5219dc33881dd036a085c0b480931a4205b410e8d8f05b236a2643c06500c6321626a81529907371c6dc8c7f804e00643b5c49706cd11d62ec86150e75115e0318c8300c6019c6428c9100ca31fc5bc8c87072601a402c80270032065c0a9847b24de134426a849f092e323c6458403072a03641b58fad0a0a17fc0df84751926144c12684570a5a174c4358c8905361dac84c447580c601940a984d5191e322c24b8393004e00641b580d9072a100c24f847b18fe11d41be852f08ad11d62b3806300ce32140328c7f00b21dcc4208c810d52211222bc87b104a20ec23984752272115a937c06324b2324263ac393017a02ac03184c3084e49bc63a8439191d1b0636086bf1ed2401c005812e98eb130c1c980bd015649bc21c8c74a4fb1b2c3a2527b8f1e06bc3fb4c75884e0a1c031927b18ea33fa93dc063084e49de0a68cdca4df49dc93d814d24dd49ee213927b073e49cc93e52818e5a0a6414a527f84961a0293ed27b073e109c14380670f7a3a6e10082051d36160c739527b850e31d4213828700d2019c78e8e950b063b041019274a4f310e478e5277884e0e4c05e80ab00d249dc21c8dbaa4ef109c1c9839f2482019c6d18287040249d63de92739f06177a938c027003216dc2da836b177949be2138393017a02ac93784391b6149be032806302b20e4c14384a308c601a41c98427248249b676c926787323b4a932c2031d55060e0c18092a48b01a40338e790b06491292fc4630945437608a844d0945385605590dc9a7334e470a816f1a8d))) (q (q (ReplayFast.packedGroup 6 0xcde05d80ab00d20c8416e8e37207a019c0348e2f03860914064820909e61a2214ec18300d2019414c8dd101da019c71787711fea08fc31186850c9a43f4723829d066e351c69c82dd231238da19bc1830ee20a64034829d02d2019c7178ff50c561a5411f820301a602ac00c907901250a7603480651ba203b40338e2f1fea18947ea803b072604542268c8b06a6393214cc1830ee200ec1c9806900ce01941d48299066e0a740508197033237c46ee8e011bce0e8c1d384271fea080c6fc8e030c4618942f28fe51faa322c2268115002203c40f591c7092e219214ec7710306034401d839300d2019c03285e11d26380475f80ed1fea080c3118e850c9a130c3998cb7053a3c722f0c7710306034401d8427036a19bc805866d00d90f7e2268114866f3af419b84270ee20e9c1d183df05321dfc0c180d100760e4c0348059004e00645d480ed032e192419081b50cde191c32881150e96113414b836705a63c1c24f85e08c931dfc1ef8771066e0e8c3c3818307262ea4076829901a200ec343844d022a19243148ffe8d0f0e4c0c1877105320cdc1d183a90efe0f7c3c38ba901da1a1c189819701a201a405d80ab00b2009c00c827d0ac615ec1b384571dde3c2c2ff824b053610142588613084e1dd23c3c0690726019c013801918221e1c7444ba980d20194013801917ae37e43c3d24f21c51a1e01d81970402428219bc3df05321dfc1d4877103061a1c1c983368d0f01a462a8393004e006478e8581074a17fc9278f0487bf0a641d487710306042c1c9806500c60f7c0a944f3a0163ffa1efc3370f0e3cba19bc06500d238040338e9301a23ffc14ec19701da034401d86250c523f543388115036a11342618c7285330ea43b8818301a202ac034806700ca00640b4817102d60a647498e011aea388c0cb8093042e0a741148ea91ffe06fc122905c853b01940348e0100ce3a4c75f8c871fea080c34086231dea1a1416e91871d510a660c1817102d201a4055806500320a6404a8d2a853305a40c1817100d202ac0338019053202546a74299832e060c07681690ee20e8c64283a702e21dfc068803b00d20e4c02c8e15175235bc5d38d771926438c6ad8c871fea080c39686810c46189414e82991ad6193416e87331aaa01f43438cb50c72110c1ef84f3066d321e034823f0496091475a82dd1d4132160b480690156006475d477f87521dc40c18069072602ac00c85fd0efe13846428dc902d205ac75183a3190e3aee04a8d389d4701a46ba817f1c4537261d485fd0efe138426187710306034401d806900ca1e1c6e48e011d46065c7424dc98ee2060c3bf83a90bfa13843c38c850986034401d839300d201941d18c871d4601b43148671036a065c0ca8dc89d470bcc17a80bb01563a8a643c069004e00640bf876b1add32161d485fd0efe13840c1817105de1e1e23d8497093e1e143c3878f087a16fc23b86eb226d1dfe1d48771030600ec3bf8f17011205c46428ebb084e321a78bc3a91d7a1dfc0c1810b00d23c5c0c38d391aea3cbe213878a9e2f1dfc2fe85f70bf61dc40c18c87084e1ebc33690e91911321e03480671d26388c0b5820105de1df23bfc77100d205fc3bf8d75084e019c0348c871a9d3af60c1810b24911dfe0c1817102fe32143b8803b00d23aec21382ef05da0b643bf821d1d513aee0cb80d1017602ac35c878b1d0a085c1798ea384fa19b2642c18300d201947008d2b084e32120bfc0ab003205fc1768092990b05c4177878a87530ea40cb806500d238140c180630216321436343a9872602f405583a90871077e32880ed0e96077c3074ca7a162442a644c0bb0156329a336c2011e5d0ea63b881831d7a19bc1d48ea32016034401d806900ce019481f8ddd182203b47f88e9509ae32221d4c1830846042c03280630cda442475d815308f6125c24f87850f0e1e3c2df85d90e861b241a983a88cdb1dc40c180d1007619bc805806d0cda18c42fd85f70bfa3c5c3558217248a40347ff8f2ea01b02ec05590e904f93c5e03480671a9e3fd42c18d5a9d7b130c3b880d1036a3aee05c8169004601a40c18ea302ce34e2751c1691c2932d603e81c30c191dc6031806907263a8c75d8cf70ee233e41d08ceb09c232860138019095e0d9a3b8c1831d463aec24b806300d232d4031806919ee03640328ca1032e03b40338cbf0726009c00c836719d620842978059084a0d4c3b888250f52078c0f286129d773a8c0318069171a060c0858393017a009c00c920f09ae125c1b38c8919d631e41f383f119e93a9e2ac91209d4701a403180bd017212e467d43ab8bb249f41d54cb78906121c1438864996701a40318cb3196e0e5465a4cc3872a330a66acc7b072a31da667cccf072a335264fc06500c6327c1ca8ca290430e4c4104e9b85361cb2742d00d00d9388605d80ab21d243d413e4e1d837e07aa6ffc39318fe1b1a6f0c0b900460bbc0b34c93804e006463ac46106cd30ae2df85d88c3b1874229486b835e133a3edc0d3040608fc31c8ff70c46001403646c78726490222bcc5505ab0e8c62441838726115c3ed8c9324be0b541ce8399073e1b1c0c1858309c11b1e74d8f1309a63c320c1c7db19261384649925f05aa1b1c1cf839900ce01940c18e511daa37fc7468ebb01a2065c3968203047e1a0414b886b1de5) (ReplayFast.packedGroup 6 0x17ec03280631c42403463882f502e21e2a1bbc5fd0bee17ec032806700760e743638ddf0402374c0688fff0c46189431883771bd238848068d2f042e1aaa1bbcfe500ca019c6ef81bf047e07b41bb829d1a5e05fc6e5807b01de46ba14ec17105390b5e0238ebd0532060c1c9876b0eda0e6426b85fb05ad135e3b784d7216d1dbe032926517a90b5e26a80650ede1dd40ca81991b9a0b5c6fb477580ca375a3b7c4d500ca1dbc6eb47718c4601b23b7c39907261dbc0558065003246c463f8d288edf03442fb803b09ae130c0b881b50d7219bc10b900b00da403410283990726019463f8de48edb019403180470ed61354652476b87260a640238c7f0e4b019464f8399073a37f2343c3951a01141e23085068cf310fc22945e1887e1dc21d4cfb30c01077e0df9238808f192c0238393004e00643b581de866f3ed42ef41df8532192c19b804703be0e4c0138019084e20d41be88610a5e0da2191cfd303d9077e1c985e10726018c6808c7f24b1011e3258337008e060c055801903be46c41c980bd0156018c21c84d5092e33c46f0810b00c61dbc0c383530f09077e3258337008e0e4c05e80ab0872135c24b90b700c616d44108b8a822b16dc2d984a2808f0cdc14c8063022a011c03c807b19aa05fc65583951951011e14c83370752018c0ef8ccf047e32cc06b8197030603b402c83230cf2018c02c8ced0662011c392411585320cdc1d4806303be333c11f8cb301ae065c0c180ed00b219e46768331008e045434383230e4b06fc306468780c601f403d876d199632ac16e8328822b0ea411f80d700c60c54673922300c633b40238331032e0ea4076805906463f5465a8ccb0d0e0d4c08a43238c9e0c8c31d467985320cdc1d4806303be333c11f8cb301ae065c0c180ed015600641ca84270cf20c546728725036a05a40b8809519a919e611f80d7032e018c02c81b90cde19e4328807d00f643f46648ca905ba3392392c19701da018c02c867900fa01ec66482dd19511a1e031816b244119e6337866b0ca218e4191c379025d077e19b864b1d7a0a640c18583196617940ef858100c617dc2fe8323191240343bf8cd483bf0a64031833703063af42c1857b0cf2102c1d48cb3032e03b400c81df19da0364343807d00f233248d48c768d0f093405d80b900c601643098297053633941efc3210621077e14c8063066e3af432585830af619e41d485e519660e545c890e307be14bc3438299072a0cdc325847b00c6340426881df24ea1eba343c063003201f403c8ccb235231ea0efc183053201640ef835510dd19e6681839519e50f7e14c833703063af4325858307521794659806300b2144c3bb87b910f6077c676842710c2134467841df849a144c20580ed0662011c0ef87250aea06fc3088f6921fa407a1d4c06700c6330c65e433787520cdc14c83990c960e4c03383df0bc238b21efc3370b060cdc3258dff07bd178605e80ab004e00642f043df87520a641cc81830c963af40768e390bca3fd410186230c9a1ef487e901f0f810ea619b82990732060c3258393017a02ac02c83a90f0e10e4013801909aa125c1b38da887530cdc14c83990c960e4c92084970c961354033919d1d1d0cde14c839d0732060c01d864b1d7a0e4c3ba86790d0e0cdc068877d17520f7c03683a91a0d0f7e1ce839900ce0f7c7454ba981a20e4c1cc839d0eea01643c38fff07be0ea475c43df872600ec07683de8f0f065c06880ed1fea080c11f8623201619347f2873306fa0de4889477d8efa0e7405e80b9097e35fa3bec5e501a20e4c1cc839d0eea00ec07681710efa1e1c03686251faa43723c3c7871a0d1df6068803b01da01643be4787a1c61604191900d0eff085c653477d80f21df219bc39307320e7401d80ed00d2019c02c90991c620cdc6a4807901921df60df877d1ffe0dd48c5433780ce38c401d8201037e0cda3bec1bf040201e40648fff0c4619347f291af025e0ddc05081ec8d0f060c14c8ebd0c9619e41cc839300d2009c00c868718ea4262343c64b0726324c34347718db6114a343c64b1d7a17941c986870966128a343c64b1d7a0a641cc839d0bca11ec0c180ab003202546b881710f1649cc3c74679873a0e641c98679194213447874679892e130c1c98399073a1dd433c86870ee2467472790e3191235c40b88c828ee300ec0558067004e006471e8eb91ce203440cb836b09fa08047ff81bf1d0a18940b481710cee35747f781dc8d0f1dd403382cb0d0e1dc41008e708eeb499462647718646438a343c31300761e743d487ad025604443be90a105e62ffc8718e3c8cf30e7433c82650406341a33cc49701a600ec03686231fca19340768067233a0e741cc8e8b1c9e08fc39981bf06fa07b2336c17102d634fa325c1830216483a19bc0ab004e00641b48ffd066e13f410b864b0c9319e40ee45e18ed610e21efc6251faa0cde0558027003202541b3816907bd0a7610f808c85331dc40c1806900ce0a647218e2f053a38ec19b84f3045a08040558019012a01a45fd8393017a388425884390f5e109c72b44f3815600647fe43a98b02388219bc06900ca374407680671c5e00ec1c98059004e00646a3807901920cdc7ff81bf0c4a18347ea834f022a39342268366866f01a46a380c900ca37440338e2f1a720cdc723819f2095)) (q (ReplayFast.packedGroup 6 0x27740ec8b00843b0d642ab874f19e61b3c10e83fca4eb48b45018a1106b217a43a786e108b210f44f2527194264964505526d8e6a1c7492c4fc38bd6155c39a871d07aa49145038a0524b23f0a932c48109162c6292fc0c30162489a92cc4ed0ad21522927c557248b0d64920c4e70bd6473291ec1d9142148ee1758289060e0b8a916c55b0abe280a913c27d1c31488e1a4833b0a114886284853b06cd48762459219822234a290ac0470fa5484624288d2867f06bc19f520785f60cfa8fec1d51341475627391bb86b20a62694d1d51a5146c62dd848b0bd6448234dc2fb0d350c6e33486b5035e0bb47b982e102ba0bdc0b9831b0112099411a51ab8916469e2ab8ce4a33b139c1ac82991e8244d28c6c56921c53a16108820f051248dc1878e84919713b4465518b8b763e1a70cc40d1c3146262f491878b76156c8144cc3884e330a8aac1111f711a7634e869f0dc217c42c88458a2a7341c22c4ef98bd63be2738c5571ce13be62ab8ef8a293454c22d5147887a47027f9cff316a145165918ddf11fd450e1ac8f7aa27b0d642ad91bea26f0d1c1f351198bd6444e2ab8702a1b3059c86c4f43850211047a1510989022382881c289061e0b827c7cf8f21d943d62da9132a1df011c40250eb85a60542871c5eb09ce155490a50dd890a2c4a08dc0870892119c234833b023600d2866c5c50cf542d606083109f6f3edc26450a586764292858c71b0e164812852c49b08cd426624784871635420e0238812a0f3011c40847e5808e1f92838c047101941762df8ccea0b71bc489e505381ca01da825c48b0bbd40fe21e8720a01b121456e4ff9840e33ca7fac55522313fce23e8b249fe333cc59f4fef82ba445a7eac5c705f6180a7d9c6e10e1d1f1e3a68d751f221f1a6e6cdcd0ec13eb6240848d155d3e96245848d15813e76140905b23b5297617b82fb246e29727c9c1a101fe059a7c3c48b224134a62ec873d0d321b6c6944f5ba3a21152797c34d0a111a6e34d91da9e2f17a46d44ef99aea1cbc2ca8fa49d7f2dcc5a385e91d1d3af68a2871a9d770bdc7ce4eb58e7a177a754c7030e5e1cf47c48c8d0bb53a8e0ae92329d4306bc0bb4e9fa2a61162747cf4521d93a162d985b1246617441884e7189da35d254dc485091e2a6a727c43f094e16ec8a34e4788a611dc1ca84c69c7b10fc88b8f9308a538e608888f09c6f0bdc80f4e2d85f63be2711c31d205a176a6efc43d1bbd38868d38cde9c3310642c24887910e056213bc277047138562f5828123dd37fe7c085de8eb71d6c2ec4df186fa14526f4c4ed0ad215426f2c11122d937861ab8f7c9bbf04442df91429bbb1b8c34f91da9b9b1cfc80e4dcb9f120a526e4c72f1f12476a6d4c7030e7a40726bfc05d1ff135d62f591489ae30b2c15f4d6b8912122c5654d55891611f44204783808e1e0a6a7c0470ff9351e03b81509a7f1224245847d156134ae63484c5180533ce2f5855519e534a622a8d078b320a52679c4e72291339e2f485bb2241339681385de99ab16fc8904cd385a630f2667c48522411ae606586b8999706a409e477f81aa1dfa3b5c0d10ed50a7606b829c999317cc91d400981aa0022661c35523f932f606881b4996f092c8774cb5847a3fca30bc0d50c2d1e160408784996715549034cab81c24632355c0410d5532a622084ac994f091c104427181ae09c23a9c2490ea51d4601c875098e3072463844bd834a12f2652c1a502cd328e06991aa993f0bec3934c978356414a64ac0e123611d2606e87488e9701743a5473981c61ce2279c51d09e51f362af87cc9927012c90c4c8b834a3ce2644c0512169321e289860a8f8f1654256479b8ac615843cd81d503a21f1a3dac41f04ba03123cdc7b503b21e6a642c1ff0402334a641c41b076131fe08f846c98f717a42f6885a907f01fc41f8f3510a531de14482c098eb17143004c7384a607ea638c2a503f12fee2d782c497533f640374887a19a056a430c0e1013109ae10c826a8c1741c43054835883e4292410c1c32439207e2af89d08cdb19b48dd8e188f8b12bc23447b98b9216fc2e28b708f17039c26f47878ba60e32319c0390c651e1603180dd1eb51dfe1d384c508551df633f81328eef06fc12581ea8467037411943a98b760ea23bac521244d1dbe0e38f868c670324319476d84023a7a3b5c19b1fc23f9a25ec41709791c9639281d103aa2292392c88703b2225a363c4b122a90af60438065057a0ae47e285b1069200d2325c1a70621141e179832689e716942cf85ab1f8a135e12981f686ef014c04942d780f603d40cd8fe28533156c28141838306207c24288168307122c240883482ff0a047a140978a2648b2023c64b00ca018c023829905ae05fc04b8c97072602f4055802700320e643b784390e4a141c1b3409782fe0b5c023829903060ddc1c983990ede03441ce803b00ca02f40558067004e006421c87251bbe0d9c1b4846109fa438c6f48201037e3ffc31286310cee0a740ee80971a5d0dde031804700ca2dec0bf82d705320e4c36387251946324c21390e31936018c03280671f5a32620bfcebd05ae019403180470532060c1c980bd01560ddc64b817f0872328a0bfc063008e019475e8183084e135c64d876b18e205fc2798c9505ea05ac3c5476b884e060c0b8821f0f8a3cba26bc5fd0bee) (ReplayFast.packedGroup 6 0x45dc52e8f47254129768988b6a938f05a486c8fef255d1c8e77c90d720be1c8c52e89c72406229c0ec88fe938f435c4e385b30e46297489984b11d7d435e4e385390e46271c7bb900307ca02c42068021067614f403b90d706b23c3c7848cf103aa0e744ab50d7969e47a45644b43967a2cd45a18cc315713e565b48b5d16de330c56a49c79df2297439189c720be480c75fc8ff03aa226a742c4f90a1139c62f489f1167a2d1c59a855d2315228e9168b4916d22dcc5ae85ed087e122c45149f99c9e3afa4e3cef90e460f544e38b3d16d2393c5b3461d96922dcc5b78ad5087e3e9430e49c787aa271c4fc89c71c9e156c75f49f9a3122d1a4e3cb4916e62d742f6843f091644f2451c359237d1c8e3918a5d010e0f547388ef9138e417c74282eb2406400c1f285570186030420c8033006214d410a81671f160b9c7ca85a90bce11ec4fc9283087e228a4fcc90311da3a9c47e49c787aa400c1f285570186103420c925f00660cec29a9299042a07dc29e90d709ce07644e6835905321c1c38787170d9e49641fd89c7084e27e24e6c9ff139a330c50650d78a7a0bac2ab90d71e223a9c94381d114013a9e21f85eb09da15a42e192591d4e1c6c3af872123fa180a86bcb53159a26545b28a5506a6109c0f28e8a9ce31c8c2d98a5d07aa0bb4899900307ca030c060840d083200c429c91250a6a435c25890d9040e33cc73888fca1af0bb41ea900307ca030c060840d083200c419d91250a6a14f486b924f23923c465998ab71e222cea86bd19d22e91c8e77c872320be297486b83d5248a4a74901927511514a762ab84df08f6339a451c8a3252a23b2922d2031206076445550d794ba49141ea900307ca030c060840d083200c489282ed042e49e494e85570bd61d3c86b92a2a53b155c2b58b3ea48b1c8c801840d0aae4a749228b6aa53b155c2f587030e7a177c942c47b09bd46762ab85eb254a1d3c86bc2070dee436488b815d21ae0b928bad24f16813a9e276843f0bd61bc438c8731222e4a746f445519c9e122c75385bb136a27bc27685690bb21cf439d87191e7615447ea8603040e26a417b91749f8715a42e186009e2315a41a984271e211c8e77c87229f7f10fc8df461d86a618747df472387aa1c8c95892b3233a3f0c7a39284a57315542f58f44a50b4a544f9519d85d60f54942917b233911d61408474a33b467495bc1d913d54676245919ca56b0d648a752859c9e16ec2f58b33250a27b28bdc43f09ce16ec2f590ed0de61bd437b87210e3a1d9413f8ff522f63eea959c3d5256a4abc21f92b29e8f155421f85eb1e8d4ace2f5900307ca155c0618033042a45dc89881d9256627fa898cb532262295295acb4113eb07644fa52b389164a0e1ac92830dbe114a958c72314ba0f5447d8557248a4ab678b8fc291f7400c06183e50066085406085570bd6021c1ea92ad0e9a3e44957911711f6057417790d71f154abe5b5929514254ab65a092a1a52a27d28a2ce1920051c8e52e91450e4547f617b827f05c145161ea92790aae085c2b592a08e470f5480183ff0e4647f45b5472385da1c8c5a98b39087e45148d5c481163d1c8e8c282170aaa122c2f58cf30e5e438c39f82491f7e15d43918643038208228c2d1c9168123ee2f591ab11f545162aa835908a61b7c366871d07fa3fd40448207046d297652e8ef9a4460f9252eca5d1df246148a252a9a47a2da28c2c111255217a480183e5245a461406180330e5e08547c4917723b60764529514594ba3a1692f90028d3706bc34d4a5d87ca0d2419d850902d20bb41f280312006030c060840d0832449486c8ef90042048c0b3833b06920d1c01992a90222451470c826514ba3a1495583591b714aae546925514a529762f48b67152a156c52e8f4aa28b3be40b492a90bd2461c8a252a996922da42f6843f0222156c1ac8e9ea53b081c94e52a782ba0b928e1c1d5124614d448f4fef822217ac8e185590e5e1d347c48f9123b6076452a8b411fde48ea8e1c5eb140e27d44ff855523854a7e87689f29f8717ac5028b3f0ab23a3a77cc1110bd605a480183e50186030420680330062059c77c9223042a155c397873f0dba497c17582e70b46482c25a84df08f611542c5843f0bb23f0c0ec81d112f93be61f2833b069200c48018419081a0304061811102d20f54176912521b2081c679929f0a124a8c29a853d1ce23be4590847f158d4a966798e7116c94a8e67992a1a3922cfa94fc3d502d2400c2068419224a0f9401880c101860bb486c820706760d2408885eb0a124a7c6d4c5571b514a7e6798d291ce212345b2853715994a760ae827f05cd43660b390d905c94a6e0e88962a4eb4a5448051d3840e3fd2880c4332201461608892748d17474c22d456b86b217ac871873519e615ac36683fd07f6076c8c280cf0d154a661449177060e1744166876f05814a5e0ea8924a52b17ac10e529383a2259a28ac37d090e14527adc47f087a3d6a28ac5d90e861c5428a529183ca0df47364df189da15a46f8528fa01a2bca753c5e91d4d391e38086eb0dc2171472348c9891a122c4644e47887a391a6eecddd22d94a3621e928b9eb6476a944c481091a2aa2753c5bb1d4d4a1e29a898ea2631cbc2459130a50b15647c352838e1a4812940c5bd0bb549f62f59028a4f3155c2f58da8a4ef)))) (q (q (q (ReplayFast.packedGroup 6 0x46e10e8ff107ca0d241a38033200610642068f77092a0f5408d85631fa227bc64681fd138214d48ba8e1904ca14f45a18cc31f2a17b479a92ab0dee34062ad874e93830f545b38b470ab617b44e041fd8182030c5448b5b0a6a45d45ae8b550622292c0fe8e2c991b27bc08d8495191a2d248c48b3c991b12541f28349068e08742db85ed191a2da42ad90290b7217042d8828914bd32368018419081a12541ea8fd105da3234680855b1519340680e901f0e7a1cfc17d87090de2298c25382890b2a294c2808298991b16ec2f6902893df488c08d49a59e1e3c7c1cc8d0082370f9424a83d5134a48b408d8c8d13de14d429e8b430bda426c661cb231652330c5574c8d93f607645a749ef941e07645b3411b892a0f944d2922d0066400c0618215069200c420c80c11eee087404383d5191a0bac8bb811b02ce3e2c8d882f71d1e17b43a68f911e6a2cbc4f7867a82370f9401989a5245a0cec1a38021247e12cc08d846d08f6042c95485e91b95323624a83e5134a087489f922d07ca0cec1a384b3191a17b4747c9f103b22cf24e0c74d1f222702506c11f08dd27362b191328ccb19943348f890be2164c14a4723890a123c5574495843a283439184af092a417c26c4723941a087480183e5016200841a383490a6a45d485285f90bfa12cc04a853d0a720f5474789cd07aa1c8c0ec85d707aa46348e149cd83b21c8c4e64e8fa2623a3c8bd5131964e2b345a984832261429610e8a0d07ca0d1c852517b967641fc59051318bd62d045938b65159a295422084ed0502490a897c2cf18ed436617d8604923707640ea891a9fe312bc82f912e98ff07644f94a0d87ca0cec1a3821d18fe400c20c840d22623f4417683e5006203040618a0d07aa436410392450aae3fc48bd91a0a48b44c4911c3e50ac6488a898c21d22620f941a3833b18fd44c650683e50062400c0608167134a155c01980c3042a0d2420c8f7707aa44fc1759177236244c42f587350e3a07649384a4394862a0c17d8b4aa2632dac502913116c5489e06f8584a3fb07640ea8922a3d3155c8144c7f896631fa8d8cd750b5214b44e3876f04be0b926bac2e705c6096c10a4a0d843a35d41f2803306760d1c010923f141a12cc08d846d08f6042c2ab85eb1b953af67808a54941b3e3c801840d08323f441f28033018608541a4803101820bac7bb816724760b9c2d489c7081a10647e885570bd60f548d881d9141a3af48f0c1d5123d46c6397873f203a176c2de8b649aeb08746ba83e506760d1c25985eb0aae32326bac3e50062400c06080c30bd60f5489f82ed21b2081c2ab8d750b1240a248cc1d9123146768ce82e4a34343648cec2071ae9462e0ae918585ee0b92646c72f1f12119c236847b02163234890497b83aa25ea8bdc5951e91388e0d78e22a27f0f9401990030186085401880c1016243642fd92269e833d042ec4a0d8bd61cbc39f81d925022832892c10b23b527fe4ff81d11319372e890872f0b1a372a4e1c9c3090e2782871c1d113093fbe24c8ad69ab32d7c92c8b5694d306bc8fd4a638de61d842558a5d9f76057489f421d87ca08744d2c5612445087610e89a514ba27640ec8afc94bb08744d28aed07ca0cec1a483472006106420685ed0ac629742848afc94bb158c8928a6f0ab6297458491750b0a2c2c516826505f63d2a52ec72f0e7e407458549a594ba087429c89a52006106429a840d1fa214e42ab83d50bd649dc9368afb03b2275a4d2d0030186297406083e5068e0d248ba83110a6a008401880b1043a0f545318ffd24be155c4d2858122f6438c0ec8d5916020bec5354a638aae45d429a80c1018616cc1ea856305da44cc70c82650a7a298c25890d9040e45ea531c5570bd63fbc5318f4b05f62c040ea896a94c729b45358a63198629a28bdccf31aea13b457d51758b660a242e885b09d0b3a1410a51318ab227e2871c9d503aa245286bc5c11ff1269651481d913493fe62ab927c9fdf28c44fc8a2a9fa3158c8924fb59f6a176a52eca5d1f1f158477c4e8f8aae27e2738c5eb15f22c1c55385570b7a47d252eca5d043a39c458683d521c615a47478b049ce3297410e8e709d7b16ec2aa8ebd24b1297610e8a5c9f073e0c89a4f4785120ba2788c55523424812753c44115c539c67388e8f8aaa17ac39a870d0a6e48140ea91b49ce315547388f17160d39c62aa85eb0b7a40a252ecb0124f22bfa4fcd2591fa23f0a4f7c5bd0b7e2ca24e0cb2d1e6a2d1a4d7c357196624468f0870e91f710f458a48a383b2075448847239ff208da2b5c13d02b108763919003081a17e426e87230ac615842a983d5043a14d42b588a311f607644fd8a09198614f44e448fb8bd23a3c59e48a38a7a3e522b5c72307ca400c20c821d0a6a158c0618033042a158419d8031081a03042fd855307aa228c2f588fb09ce15ac94c853d252a270421f8ea7135e0a042e38f8e938327ac4f78cc3138115ae86c8169252a15aa47dc5eb0a7a3c4421f8ea7169a2b1c1a98489237d228e2b185610a6a0f548c2853d252a273210ec7230ac2158c2a983d5043a228c4fc8e70843b0f5439185530bf6158c2b088fb0bd64ab452e92b9043a4a7a52ed17b14b93afe27385eb02fe26aa52ed1b1252a27aa4e3c1f50a5923ee1ea9003018603041f28031006608544e385eb11f6) (ReplayFast.packedGroup 6 0x17a4381875f136a0bdc3a68f9120663fc40ae80851f16094416883248cbf0bbc2aa91310aaa197c0ec89de8cbf17a432f835908fa2b8a518c349042628c4522c4b314ad28c640f9299062605a47be874d1f22435439784e7148a472451850d596922cbc5859033207f1cbc36e87030dfa11f48b69195098e1a4c0ca80d921a928c65728a3108820a042e68720948b2c5c5228af10502173481f51798cf62a1617b90228d971b2c3874a579f82169c8e549b58c0a1c9c51c49a9a2f2152a1a4c21313523df440f89b50692295c177870322621d7c5918c9f23ea181252bcb6920fe2c9a1a4cb411622171433d82f705f60d2451f49b5951a2a3c53f83dd13f214d454549a9842626a47be881f05de2a144da91310e061d7c64f8a57231707644f24a578e9a3e44381875f05de181479a82f7094a0d24272853514ad26d640f874d1f2207645088d9513d112963a68f910e061d7c2e28605206626d42524a8585de2a140ec9131137126d617b815d04fe0b8a4d4c2131efa26d44fa81d913be171433d82f705f60d244d44ff1a066462c3024a8594fa2a1483f8a968c0f1c0c303875f22f1181e381874d0ebe3e4438b8607227e152c17b8ff0a3eb0bdc1a48a52a3a717142e38a36a397047c24d8468a363139c2a551838bda17ac4f8515d8bda17ac59e511d8e6a139c8e5451783ca145a825d2130a913f1e22c8fb324092ae62f68ab8936b07644da43fb87ba0fea7dfc1d112a93e961ee83590cf238f436f815d0e3a474c1734f7d8aae48b2797c345072135662df911c9a7f030421c4abf9f2212a255ac4891f423df2553cfa10cf1197e32f89d0953b0b9c8ae82e2949f00bc019844a944709a492a42138a72084a50ec3531ef91a2650781d1133908260e0860f0d12082232fc1d112bd084e29d82128bc30fcc26342c79e02339c527421384260b1a2a8c58b224115062e09028858f3efc1778551058e207c32f909b0e9e1c042a08abb09123e5a2a0c74f0dee178424485408bc31784569465f903e122c32f8553225e38b42dd8a1d0abe155c4d84a1d887e0a042ec873d0db61cc433c89ff89c63cba32fc48b103e3c0432f8ce71489197e2458f0113820d4c51189ff14410b1e1778fbf0aa239c41638d3f166e3d245ad461d82be197c30842c7903e1874163848d1f4a2ad41ee89f90a5e2afa163c74f0dc23c0450e82c71479154640f89ef15ce15445788a9d15de16ec8fa455195ce15446ac848f20962a9a6acc81f1e0228b48988a3095cf157c2ab89d893df2bdc57c90ef1e2d186e7a2913e8bc30f74876454186a62702109c5411f7e178484d828905de186c4f78ae71aea007c019821306ce15847424ae7a31a1d3c37b86e102ba44fc55d83531efa2c524f7d09b231a1d3c37b828905ce0b840ae82f7227e2aec7e38353091227bc21d91be8c37426c8c6874d0e2e2cdc5ad83dd0a5e35622f0d09b05de2bbc2a8cb0907ba165458645418aa2150491d8ae70c36178275ac01f00660d9a30dc48b02ba44bc71685bb0c352b9e7df8a9b1ce2339c30e45418aa248ec7df815d22ee081c57382ef05123ad42a0912e9d6b412c92f8af11d6a2c2a838c5ed0bd62cd2573d25f15ce2bd48778eb587ba1f1a2a8c5610aa1178640f87030e7a178478b85df091641c22a8c551069a178475a4b398b1646fa4f7c5b51671178640f85e1225e27ba2f0cf17203a39c4716873d0916178275acfbf05120bbc75a504b99ce123c54e913115453ad640f8541225e2a9c57c8703091e3ad259cc4f5230527fe1ee8e4e93df1c0c30e873d2095207e2f589ee8c3b2b1459c9071091a27022a8c2890aa2207c177801f1aea0574297861c8c37186c89f461da36244bc30e85eb0e061cf42ef848b13fd46c678b901d0e7a1bc489f8e2d8aae38b289fc43f095139c62ab855f13f5207e7df82ef0a5e39c42a0c5bb203a3c5c39d873f103e3cec53186010a824a4c4ec50ef8aae2bd2738ce71161541c61a98ac48aa30bbc14492450a5e49c489f84f909ee46c483890ef008e204c40083dd0aa149c67df925f0a1213e427b91b120e2205c3fe85571c31497e2f685eb15d9494e2e085bd14553f1e5a58b4713e63f1c5a2524f8502170414f4d3f966e10fc57b4ae3887a46fa54fc42101892a6e54f8d3f15362b8a921c28f05c12a7e54f928924852a7e56d8af7090e2a7a922c083005635d2921cac308fe2c72571cae309062a9291fc5bb0b8216f452d522385c60b94042828ea387020c04282e4a3630bbc147803502ca35d277ec9f32066279a725cefd098a392a147c28f052200d20c7c0830102063a8d0c19101ba054a8c6c5ed0bd62d1a8c2c5ed0bd62a028bdc3dd20b529062f685eb14813cfe3a68f911e7d44fe2b08508a2630f742ca512f8aae157c5084a0d89662832852c485091e2aca82dd05b1e69400602e9000a137155c2af8a0e9fe3081c9534fbf89663e9e17791589f2b12cc08f849908dd3a3e08f81909c5b157c4f84e198b7e121c8904dcb82ba0b8a661cfd505f6494a2cac5eb0e9a3e4439a871d0956129c0ae85950b16153c33d82072309323608591de968712141d443498ba20a241778348941b126c50649ef8bd217b45a449c18bda3efa332c703081b1abc18e4177835e19940bb43d588fa3e9a1a4c2e10ede44ba1a3c33b07c907f62dd85c114bd)) (q (ReplayFast.packedGroup 6 0x6141778c93201a0b4c0a9828905560b8a6acc56b21aa15842da82ef142214bc28485ad09ee13e42518091192602046ac9079006a05947b9822923723afc7108abf12b13afe08b8ebe9ab302446498d5902b606148994d59992602041698d590216045c01a8d291a9d35666ac815300ca00d286ac5610b6a434e1778a1104253e967d28a12a19b0b04858c1470591410612f81f6a037098c2bb50138b8e452a47dc0df1e850b1e16388fb15dd403e27b85088ad715842da82ef21e614bc2b085b505de28442b582129fe30b4c14484a3067a0acc0a9456b80a60d9c7bc808f0ac216d41778a1119263fc485b8583087206140c0823101860304807856b067a48cc54e82bb02a115ae251856aa01f00cc1698289094648dc19e82bb02a540360c2815a9fe3014c1778c931fe2161413991a90bfe06140c08f7305ca0a2432590ea953f0b4c1569237096e058c54f4ff180a60d9c7bc82ef1422324c2bd85ff0462060484580c1083e128c2b59233067a2a741568a9b1dd515ae14482d30ad50a2e2e9828b0b613eb62ab8b0a9f4b07444d04f9b85160b027a1d2250b090a3624b84e085170a2c1464f3f80a6403a77ec1a902b13afe1698d598272054a55fcd59157d0a3614680349d7b104421c4ea7808e1e9a727c26103ed1f6e02f87da9b9b162c22944cf884e133a6e5c4390b09356610281ff19753356417847d1089333e2208fae999b04ec0a94c7f8296061a5b5ccdf0c66359a55fce6904023332551c6a50ec12a1625890ac869316ec1a44a5783ca3dfa519c5bd1655284625885fe941f373488349e98612434a4e9c019004e018c034836d07a526f624389e493532b542438b2e92f725ec2468481137d25ee4e7848713791f2e7d68aa3090e2b8222cc35724810a4e1498458892b0f8c24a47c9815e02b4188461d83b2282a303c431086e467a2a4c4e70a91165612a83108a8f127480b44eb8ec23f52254c43109c1129655f874c86b717144f48600869317142e38a3a858f10fc7534213894a11ec163821306b62d3c2f589f70ab20d245a884a90b5e09fc7b0810b24ca2bcc259846889530b1c109835b169e17ac4fb855905de2ccc5a984a916311296163821306b62d3c2f589f70ab20d245a88cd516310d6e163834904260d6c5b384a5090a2c8a252c213058e0d6c591821306920b1c1ad8b670b7e4574916912086b7084c2758557051209fc2d7835b058e1294259912d0bd6181c2ca87cb0b76176422085eb0e7a1cec37887190e623cec2a38f34894b0b1c10984eb06b60a2430e84a50c0e09fc2f587c90f9610f42dd85eb0bb2393c39e873b0e321cc479d85478a8e150c4d447cb9e0228da3e4cf011451181e2f589ed0ab2181a30ecb0109161652303cf01147d16562f58a070ab23af2275c35b058e084c17784eb0ab2281c4f189ed0b76121463f44eb86b617ac163821305de41745889131164d1296932900c86b7084c1638349140a15641778b6b22622cfa163c35b14ae16542d784a5096644b4163897a894b12941ad8595051215540ec89d3135627ac2e0843f1d7d0b1e1ad8595051215542f582c686b716542d7835b096644b42ca860709d60a24109922d03b2460c6ac44eb8c0e0d240ec8a0e86b7181c252835b091607644ec435b8b2a0a24252860703fa05a440f81d913e228443e587c913b226c421f84750bb213a4275873d0e761b6c3788f3b0cf2115489f8fbb06b6043c0ce861c934f101412480a68c0f28cc4bd85550b2a0a2430381d9134e11ec6674a3392f615542ca82890c0e076451989a692f70d2427385550bd6165414481d91366279c2e68f4313e516562ca897b13f6157459a907105de2c6c2548b5c93eb17ac79f497b83aa16544bd907f12dd12a6220874f219a1bdc17b8dcb095127a680984788b2b27d44f48485231624642ca8555150916562aa89e908f624642ca8ccf896617b4177811f1f3611a40ae843b1e7d31fe2208cce93d327a448c89f5042631fa6accf01136131fe2f681d913ca48b466a49e993ea31fc4f44ccf94ba17624f4c91913ea15542f681d919aa27a24d3c5ed19aa3c044d34a5d8e7a1cec3788f3b14ba12a23adc5bb0eb531fe2aa8ce69467121424589ce93bf47c439d46078c0e07648c18ccf13bd27d64fa85ed06923fc43a68f91146631fc0ae81d91df931fe17782e305ee43340ec89e694670d240ec8a1293eb0d2463f49dd890a3562303c5bf0b8228ca2cac4a505de1654245923d1f4a27d22cac1d913b9129680d8349042646345b58aff16ce28142ac82ef167e16543038543094a2c9281fc2810b8e1c8280dc3491fe2463417781d91426283c4f984e70b2a12944f34ff18aba15545074fc185ba0b22571d0b1236111d62e08474936b15742aa89d88e0f41043834349936a0d241098b4f166641fc58c49b5869226d452bc1d913f528c617b89e0936b0d2495b907f136927862e2844120363e624dac1d913c1197e0ec929686930d2494c821305de05a432f89b514622cf4591922d14ad28c610983492532197c0b489b523a6155c1778a31150b0bbc8984a3193da15648bc49b5903e0c4c5938b4116d2281c52a84410ab20a043a691ef1f222d9481985cf207e3f04580465f84260d245188a450cbd24660ea89188cbf197c916865f0bd24a6417787030ebe2a144da4a57a532) (ReplayFast.packedGroup 6 0xbfc17e85a9109a3f0c42845a98bb21d14380873b0dca1cf4378844113ba3cd4263847900f6100480042d781561ebc2dc85d90e8a1c0416b8181008e16a42d385d50fa61f8c3c086530faa10f41778a5d0fb117562dc85d70032019403185d4899b1d1c35a87450e0206c426680db06391116076844508f1194e0328063093240e43c081530502323216bc0ab0f5e00642dc806500c61f443f2828105ae1f9c24c8fbd23bd0b5e2eb85d90e7a1b6c032806305ae45b2055c019015616e42eb806500c61f5c2eac28123be0b5e08590ea8157174c422883b075215a441e4027881606fc3994019a1aa02f405c84bf0f5e21bc2eb83130b72018c02c80230032009c05584a3072620042ea86530a1617643a28701038a1d6c1d483c705ae1dcc640881685af0c4c2dc85a90366206c22082eb14b907162ec87450e021cec372873d0de21b6c02c8845105e21643e0916d087a2dac2f68f352066131c089847508f211dc06c8197066a101c0ae8e1f038a078416b4801804e16e41658d7105ee1d6c42291391f6902ae03280630156194c16581588ca71f8c3ea86530fad02ae0318d0500ce3a747dd8eeb0eb63bfc1908ec90f81009e05e80b9097e169c055806900ce01940318059004e008c00c90f510020e4c24c8e9d1c1a3414791903907ce02540b38f2b1b02389c03f8335080e00e4064819b00de188c35d864d0c720e140f48fe6900302f405c84bf0f5e175c2dc806700ca018c84180470bb20ea43ad88010e7a1cec3a2824f05ee11044ee86f10dca1c046b8910d1e6a11e423b84c70baa1f4c285829b0c2e331a87ac84521ea1264882c0470ffd43d603480671d3a3c8c747883b0ba61f5c7dd875aa1ab21bc3d790b1890a3f0281cc4b322553eee03380651d3a0a6c70646538bae175428583130b7217640d9c43d0e7a1cec3a286db1e761b943808e4722da3dec7dd910708ee131c26481110662066420580d90366194c1c24d7180ce01946b84d0980d2018c67d85131a11387e0338063198e387c037816b2071423e08891da9fe303dc07684549f83011c3ff853b0f5a075441c48758ab64172299c1d50a6621d27dbc4991f6b1ebc032806324d220ba789c43d08ed3b862b383a89d1f144c1d449df8eb60a6c4ef8c2a9b73019414d8df49acf10f4034806700ca018c74e8e0d1e4632443af87650db61c047238453098e20441a6842307a532462dc8f990c020a6c28987e10ba621ea640c24f098e132420280d90332029c31c86710c4606cc0b48111024632440048db890df0a1c3dec7bd008e204429d81d510dd2dae2458fb694673f545518f7e90cb019c03285ad0b4a0b12402ccbb0a26336a3d7c8050f5d217638c88651465201602388050a76075442e4865840e08c20c1c183105211f4432429d80820a722a4c5550a912a7e25991ca946715548d847c58aaa48123c2c1ab0f091aae06586aa8f73174416791e687b701fc1ed475d80be3202309c05d0c250c160cc83048d83017436047338a261d7404b465b832e371a004c3a3007e01ba002c009073a3da43998013000a4412206c65b044717bc11191b30819196e38186af043e0c72282c4c722d23e621b3c73d0db6287213bc05506cd087632d9196841f125c3e24181835e1322047c08f04ed05f606e8ffc82cb196c312411d8302435417a811d09663a3a08ec52f21aa0bd40c08561047243543dc84b1023a06042c184a3153612dc789411da1aa15842da913321aa08742b0818105ea08dc10884b123723de408e9079042e42c40b485b50a0a43fc2518a9b02ca05f4107411d823a3e9a3dcc56121e9112e27c90b6823b04742588181089608742518a9b1ace3b841f88ed4843b0f8c10e444ba1aa047425882f5030215840b484a31536085c11b8239237243fc0b2ccdf16d6080473f411d8896158480790b102ca420c169844b21aa06042b0811c82cb112c2b0900f02ca16ec86a90b105a6112c0c0856105120bd411b82390a1204748dc82650b4a01949358fb482cb435485882d3089606042b087e5201e047617a8289227e08dc2848211237216ac2d2811d006a059408b908e823b0a2408e805702863f040c3444b9ef242c486a85610b6a05f422547878f7228ca0bec2d3051212c417a8021067a0ab4171817d1fe23d4403b827b1e85112e1b383e5003e0064282820f889643540c0856105ea08e413d8237041e42c41698289227e12c42da85b10b0615ec3c38a9ea33f01dc0a9518b892e136a8bcc56121a528461778a10a2970df4598513f8106021417350b78ac242da898d0f90b0944b60d582e2816b02a405a827ca1f3030c87c4d3f815a34fa7eec0bf1fb943e6058827ca163158485884b10b6a0bcc2ff4dcb815e030c6e54f139b023c4c1fa8f2c9d93080c7644b15962a0f745964e2d9c5a3c5a85bc01f00664882858c56103020bcc2b58212a14704bc00586389b8f03b4097456b84f208e20c0c56b0302496c86a41818ad60bcc2da8561241606048588a110a5e06142598c93094648ec190830903f60c4c25b8a9b1b8e3b246828e271cc6428c74e50b18ac20b8c19485ad04f2037c87c8508a01b27f40e8898a9ab31514105456b9ab212cc2b58561023e11b623685ab0a113afe85882d29c4309a44c04d598ac216d41778a11153615842da82ef1422356485b84a30302))) (q (q (ReplayFast.packedGroup 6 0x2e2a21ac5f5086a138243ec5b711c2044456d45178b96145a43dc0fd194921be2db82f521e521668a785dc856b16c42968fc50569215600f90ae856b097c15a81f490a30694896484d806600ac012801f05de490a422c5bf1f09210624b846e907b12c40b3417d809605f2383c43f09ce0d6414c83dd0e0d20ee659848d1e8120e602a8466904b3dec3eac43d1f191f4641287d10fa920be10f80cd1ee920a62fb85f5031520960b887d4903705c40b58d32901f102c6434801881e0e3a3e3c5eb0f8d1fe692891fa8fef1fdc5f0817117391fde0b7816b173d1fce3f9816f02d635123f9cd3702e2384a3efc7df1a391f663ec8d108fdf430c3f3c02100ed1f8e6918d9102da36723f0cd8b02da365a3efcd9902da36323eccd8702da364a3eacd4302d634d23e8c16f1c211f060ea81d113591e562a2880e811b47ac0624039807202323c7c0f5025d1e060e39074892314742d843af88e212421c4c3af07111dee01c806e8ef317042df8a1a8ee712bc24b815b09b6054c23482cb0352486a146c4af05191d8e00e803106d11d1e7a884e08e67036486046e79c963bfa329c1c704b207d2322c41506820e4231ed115070a005600780150eb113ce27985088c230cec7ae45e1880a131a151c05d00be0a8a0c4c563031116a615185a900ba42ea221c6510c1e110c6e345d584c207ea2dcc43d090244ec22a45a9853e0a8c0cf812e8a871c543b1453385e24122288c563241513d62ad8b66899b0ccc024861088e7016c31e41658a52425a0b0c03b01de05ac068816102ca01ba1bfcc7107223cbc01982b103f10d6e201847124610a1e0728063035641ea141c08504b203120e2c3af219106ce07f8ca4836300ec32240bd89aa3af2055c0d300e1016600c80ab10de06c414187af00b202f43e0887d008e14cc40940bd88f630ac39d8f3b008e175c033860507520bdc2b381b306260b4c1448ebe80b30714055886f03620a0c23d80bd017212fc0a680591dc20a1a02cc47b0f5e011c02c877b10261f0424c882f18561cf436d916d0226043c21e873b0dca16fc5b5847908ee1d2c1bf864f039e1832143c04700ce019403183a906b6378c71a8cc7050e369a1adc06900ca144c6848e5b1c0a36fc143c0d10e9600ec5d441c5803202ac43781b108f61ebc615873b1e76011c2df80bd017212fc0348065050207142f4860521b20ea42b381b3050e0a6c2898e04850f01a403380651d2e378c28684730c2906ce2df847b00d2019c0d982870f4e202c29684f505af07544044287893214dc41241c5852e02ac43781b1050611ec02385d71026126416980470b7e0c4c05e80b9097e07143d7428388f630ac39d8f3b0e7a1b6c02380bd017212fc143828305ad0a1e23d8c2b0e7a1b6c02380bd017212fc14382d79f6e204a143cc2b0e763cec023806900ce01943028edd1d020bdc74782bf0fbe14dc3e9428380ce0a0c30241b1815621bc02387ff108a11ec673855b0a7620e2055d20f003202ac14382ad108a06c408587af00ce019408f879505ae22142df91df185609fc14087470fc61ad416582c91d761fe216bc0470a7a204a0d8c7af090a06c2143c0ab108a042c3d78cd5105e45b43708745108a30ac0d8c287110902ae08580bd017212fc3d78067015606c4931828703063a7473180d105ae3eec17ec24b063d0b5e3ad9167105106c6055810b0362205a156c06500c605620d8c7af050e355469488408157006414380ab03622102141cdb91d0106c60d887d70b7608760858fb88363019c032901f05ee0a2416440ab850e02f405c84bf0156215405e80b9097e06c422085c5050e17a4085811f043a1f8414091db0d2e3cec7c886150c023cd42a1887e836301a403281b11be9087614380bd017212fc3d782cb24f60a0c73141b19dd611c476e40aba4c617143d780b900d2019c0328023090a3c8c74e8e0d08e6277c055816902ce389c7f386551fa61d6c1008776815717143d7848500ce3a740328e0d00d23c8c23989df0172008c08f8167043a389a00cc019015611ec03280630bc6056200cc7af015642c405580190b4e1ebc15681b124f50ab60558283908202f405c806900ca12fc6eb84711cb506c6420847b2072060a055c4cd01560a1c3d785b9110a17a40d885d5105210f423b86e70dd21b6c38186ff0bc23dea0d8c019015613342d4828720f2126426682870156006416b80bd017212fc141835b0ba621ec1c0829700ce01946f185a9110a1de43d7806310520ab417b82fd05fe0afc0a68e351b4e06c40878612855b459c743810b055a05421adc885017602e403387e106224982141c0bd099a02e425f82870156221400c82d70ef21ebc2dc80bb00ca018c2ea882905061f8418882fb24aa33a46fb916b0a0a080c11f84030ea90a0e21e85e90ef216e402c82970ba621ec1bf85130a2218041ad875f0eca1b6c398870122da3fc414184c9022647922eac01901560a1c2669079093216a605e80b9097e0a1c44287af05ae169c034806700ca359c7918e9d1c1a20a464887650e02060481c878e899b02ac143884085af0a1c3fb40ab8f5e00642dc85d90e763cec05582d70ba613343f787f91f861fca266c4cd0b7217643a2870103020a5c39d86e510b211044ee8479043b3f9c10e864e899b16e42ec84cd0ba60a5c39d8f3b0eb6) (ReplayFast.packedGroup 6 0x305429486b798aa0e646c94575819215d22d0c5b30b6a0e4c29f857b01aa0e742d0839d07460e4c2da85b707da0d946258f5f189116862858baf174e14a45d0857584023ffc7eb922e89ff10641f34137826e3132217c58317550f1e0288122877b014c2da85b706760db209cc3c706c904de1f88c5c82632ec43558b9a822f17dc13d856320da41bc0408236821316d42db90950f2609e42d9813705a60a5c084811701fa03ec00e827b02720ef40988beb17aa3f9c7b486290b062ea4821413981a2032404a8b9e826309e42d9813705a60a5c084814d01fa03ec3c980eb0bea0ef41d290430c4618b432686d70272405c5a8813117920b56132857b179e2f7c202877e82730b5409c43bd84f216cc09b82d3052e04240a680fd01f61e4c5f68e0d17b63ec482142d58bea0e942c184e103aa238209cc03d0272160c2fa85b709c22ea4630894d0916254a09ccbed1f962f6a09bc793026e03445f94137821203ec3c985b5026e008c014906d07fe01ac018801d0b6616dc0ac842f18720ef41b58c3302720e8c2ba4137821203ec07e8be70f2600bc1398137035630fa0abcf77186d04e60048583187104de5e8859d0b460b0c61881f5181608040df8cb68213160c09c85a30b4204dc08485b3034a055c2fa85b709ba128c139802f0272168c2d081370212068c2ce82790b661e4c035815105a60b2429b81f68273055c6fa87930b6a00bc2d985b704e60b5409c814701fe07d45f9882917ce2dd45dc8c0b02d6080444b888f11222274444843d0b9a448427f847485ab168c2d0810901d616d43c9815704e6008c014906d085e38146fa8031003a00bc2db8c65077a0dac16a45758c5a1b5c82684a285ab0ffc2da85b304ca15ec29f87ab05aa188c8218fff00120e74607852918910b562d985b50a7e142c1ff864d0d6e311c62d82d5082a14a460983e9181d0b56285859f0b3a271c14b812d0142067c2ba875b18c20e7416a4c618b6a16cc56581d512b1316e2858c531836411c2948c5a988f3f94326820121fa48bc30c8c4705ba30923d5c50b17be2f5467480090a52188c5e58fe5040248ba1dec793007a03ac018801d005e16d42db8273042e0e4c1de806f0c4618947f2836d0af614dc0fb87ab181e0fa460c841718251eae33b803d00b616dc10081bf03ba3184624835906a21eac3064c61812e314c63683e9082e3182632c793007a03ac0ab8273004600a4836842f1c0a00c400e802f1c22188c70983bd18aa319420b853718ba07dc03f8335235e3052709c3ff0b6a16cc2db836b189a14fc285904718aa106c6324e118f2600c400e85b50b6616dc8218fff072630541b5853f0a5231341cc8c549c0b03540688bfe885f16cc2db842f0862128a0abcdf50f2601ac0758279007a334c14b813902ae2f6c702812d1ed218a4706806f01aa160c6314e0d8f2600c400e85b50b6e0e4c1b58583189e0e8c6314e05852e028404e819f063e31141548c1699a716cc6694df588f61e4c0358023005209ec1398df51bee031409b81529bef16cc2db842f08622a6a6fac47b1bc717d42708c809b8f03548734cd5977221f65a88c868f2700740118029005e17d413d827304f21e4c03b83930b0615ec39c853707a243fc0fb8dc720da0ffc66a8dd7027e03fc2a38bf3105230e461e8bb9098a2d4443e4cd581d617d42d982d30292050c14b85471902318c62b8bdb18d6305c6008513049a03640cb884f0c2532066f18b518b6a16cc66a8c8109022d440ea898a99ab16d42d985b708fa121466a4de38b6a321c5e18bb3196713146594dc78b3a168c2d985a1026e375c16981491b8e0b226ebc5b51866310461e8bd1186a302c19884710a26009c0ea8b209b8f068c0844dbf883a0e423c9c7931b4f160c5c8479384f6369c3c94db98b660b4c5c34da7822e00c400e85b50b6e0db404a8b8b07ea2dda3c9c5b504f600740188023005216dc1398b9506da2e2c1f483f5171e2ddc20b8793012936665cc8bc307da2f025fec3ed02e22ff26cbd1b9046d364e1b28c4c9b230d945d2482d80a620b26c6c5b50b6e0d922b9c2490ae5362e7fb86c100260e0a6c3c8a3128536060718d71809e01da6b5c01f00660daa4fac55713e9359e25885469aab04447b047e387ba33ca336c66d0fc5124e24990168ff31fe464f4d4587ba155c82584a69a83091c3094665835e199269cc16f1a811f7e69c87de9a8705b40da4d378d7e0e1269ac563215934ce11b8d2b81be0252142c285021a0a52684c5a30bee44fa682c111111133a65e78bd717aa03548234bcf97b2160c5e74cd595fe07544b44c919206075444f491b9236438c4fb4c87990e16d42d98c91091625dc663c1d5164932462fa847b190e16d42d98cb31922321c22881d50ab649044ba4cb39fd225ba648cb25091a405c5554c8d82e21c92643c5b50b6e25740ea8adc846b17dc2f983c10e72324c11a4c818b6a16dc5798c7183aa25825d4c3a5074e31325cec1bf16d708fc0f64af788f634ac5ff84c518c92b6e1d98b8a957b067c6e34aa189ca4732480c0d500111c1e2da85b30b6e242448088f30e0e236a4efc5552481277647c811115ed23862da85b30b6e2af46b58aa0912b013c802482d8b6a16dc8024793818a0694414418f821617d42fb85b30b6e063c3c9882c910b044444a487f86ca)) (q (ReplayFast.packedGroup 6 0x17dc13d85630e82365a098c13102b10b5607c85f50b6a0b545c9858309c22e445a88cb285ab160c0a482d51bc62f1216ac1490b6609e400082d305520abc10b813717b60b54622874b0452193c6118643046b070465341378292160c6f1400181f2085c0008b81026e305c605814902862ed45e58c87221611c45d08c110782324a09bc14f1815000607c8001026e04c40f9c147170d04c607c8b9302622e1c0a0887d16f104de000813f02862ee400081450262050c43e8c3c826301942fa84e109b610c40d481168003085c09b83bd000204c40a78bd12216052c0a78bb88263053c5d14001877a07cc09b810904f2085c2178583000208d40988ba717ae442c5df413181b20cbc36a86d30ca218c40988133832e11c409940018b6e0524026812302d22e8c5e88c351872065c26280010d7110be2ce85a319a60b540a482c4877b07cc09b80f90b3a168c13c82171b722dec5c68b77058a065c065910b16f205345c984710266195c36b8da7065f100c262839b085507ce09b80f90bea16cc2db821703e60cbc5bd8b7722162de40a68b930b0613845c883f515b62a6a197c13703e605240a78583042e0b5411a85f509c221f45cc90ff07ea2ef216acbad17b6442c5e2423597562f0c8858bd883e703e42ce85a304f609e410b82c51b722e8c5e8910b1772013403b83bb076a30e409cc3f5186504de09b857b045203e42ce85a304f20b146dc8c930e920f4487f81f30726375a09bc137045215ec16a858301f208d487f81f3027108d62fa8b7b17062e44197807d01b210140a68d7f0ea22e4a0f9c04b046904e616a85f50b6a167c2ce85b30a5a14fc2a38139065e0f4464081f2865f2dec5c18b9116f2065c03e80d9080a082e076861283e7017c6118c5718c62f6c03e8753080603640cb8fce827305240a683d2826f15ec2c1822901f217d45cb804b19261d2411a83d121fe0e4c2a38c6b1bae052464040f9821216cc13c8137045203e4169829702720aa415581f301a2160c2bd820b063e0b56122824d1849082e068805b180e2f2c1058c15183601f40cb8f69134d082e2db8bcb0e963f9c5da8be302f20f1a0f9c0f904f216cc169813905520a5c09b822917e22fbc122831f01aa10ba09cc0f90b6609e409c814703e62f240a68bb301da2fdc0cf82d505a60a5c2c1857b17fe381460284050ae907ce16a807d01f204e40a38137007a016c13280d103e62f4c0cc82470af62f3c5ef8405200e402c037800907260e745ea882d17ad07ce06882d5038203e409c814d026e085c0cb81f31776091c03e805b0b0615ec5e18bc7080a18ec80386432016082c0048545177a0ef45e041f3832e034416a81c100fa168c2ce82790b6603e41698139028e0b240338297026e020401e805b021216d4076874b0c9e3da43068629065e01bc1c9853f0b0615ec0f98529006a014c2d08c4318ce315420585748b4300241ce8c4885ab168c2ce82790b6603e41698139028e0b240a68297026e08a401e85b5179a2edc5f8874b01a23da4314806f072614fc2c1852918420e7460f413984f216cc07c82d3052e04dc114806b021216dc2d0867702a60f1c0b4817902722f945e68c2317e21dac2628583184104e609b806b0b6609e407c822905a6168433b81530b6e04241e38179052e085c0e082d517ee2f2409c8be085ab04dc03585b304f203e411482d30b4219dc0a985b702120f1c0bc8169052e0b545e98be9188a1dac262858318850b560e0813700d616cc13c80f902a616dc08483c702f20b4c14b821705aa2f6c5f6813982723f9a16ac1c1042e1dfc653868d0dae0b523bfc199026e01ac2d9827901f2054c2db8109078e05a416982970bea1dfc65e866f0ca204cc2c187508eff06640e082790b6603e41698297042e130c5a88139026519de14b8141055e2ecc5db8bbb176a0344123831e8b4309e42d980f905a60a5c09b822900d617d40858153199a019415781170b4221f46fb84e08b4330046118c1701a2091418f457580fa35020afc4051b8d04e63278643194d03e65f980d1026e08a460e81c100b603e41008c0b0b0615ec0338c391882101409c8623208600241c9839d0b4230ca09cc24900fa085c34286390416064c2a28117187e105c61b40f997e6034409b8229183a070401e827b04ca085c03686230c4a1a1432c867703ba15d40b48139021605e45f38ca7032a428418b86af0d320a5407c815e82732dd403585b30b6e056c23d8139186614041ac8ce512d104e62da85b7027116864168c348aeb443c04a8c330042160c61c83e507d230da217c58317fd04de01e82790aea04dc21180d500de188c326842f174616cc16985a1052e2e643bf8147173e1d2c5cd477f8b422e642fa8bad190e1d462708b508b4316cc16982970bea05340a08bad173613843c98b9e885f04dc1fa83ed085e09e42ba82170ea205a409b80d5007a01bc1fa86230c9a108c08485f50b6616dc16982970b421dfc091814d028201542708bf9189e2f543c9cb51032e04ca3bfc13707da0fd45de8347178116860b88bfd068e2fe2217cc33068e30da09bc575021216dc10b85a10efe048c0108055085e160c1f281368eff05a43a8842e8b4316842c18bc28b4315d410b858317561d440b88bfe8aeb16d42d985b70726160c2bd853f0a1616845d58c670aea) (ReplayFast.packedGroup 6 0x2fc0fa801f03f6064c0568d17024e01dc356814f07263474691840b08e2362c06c83cf1a41049e63787550816049a1bfcc6f01a234640c980bf00b60dfc14b865303f6344c2948523040a34746938d1508160a9c8059043073a2f2e2c18d2086ff31bc0688d1901822e641028d151a2e15ec6938bc91a3a14a41bf4bc98326093c2058d25034a34348c78bc780f6184a5e1cd1b1a3e0fa46904bc18ca601f46894bbf8afa34523b8c7590c72001c3b841278a523472012c1c71a2601f46858bbf04be34940d5850b211a342c2388d231a4a06f40158025018a104420b8d211a3e049c306c68118dd049e19a8061007a416430b86bd024e183209dc523038e344c019802b004a36fc68e84711a4a348c86781ab0c5a04ec0744bbf838e344c01580250492349c11e90cf1a4908f61248d27047a3454291862c9777069c09e4bb78482093c68a8d2701ce104c8354bb58ca6344a5d9c32f1a1d0a1e12f8d0f0fee0a1c6924bb187761f9c7a74baf8af63452006c19f00ba0a6c0069007201219f400881f0801b002c0069256974f097c3838d10974308ec12982551a2234640e1829b03e219fc90f4b9f845e08641028912973708f410c826c9707130c0dc462d81ce34845cd80c701c631bc0738d211a1e2e0c68880af0c5a34745cf81f68c5b038c63780e71a42031c05880ad073a410c692862d0dae413425f4b9f806602c41c84b9b8802100c5c4cd1f0c8a34725c1c07d032e0914100831f0eaa49fc14b84051a2e34646928d2716fb0c8464b4b7583fe2b6e2c18d1494e31b543688651214523861e0852922fe0e2a3fbc01b010e02a468f8077079e34841e087ab1a390ace03180e301890a9e03e8247200d01ce03982b3054d193e20084051a3a347c69385210c890ace0a38d1680e70514039413b88264192039cb9900e6348409d8d19056e0aec1598d1d0816193c1318d2685670d147a64073828601942018401080a347468f8d27010e0d043228f5f0fee174c29580731f350a9e1ff8b9902b60acc15382ab1a3204ec6908403080a347469385211e5d04ee687813b00ca348c47080a9015e039c0728d1518de056c18a82af05960b3c6888203129224f42428487128210b449c48e18276019414b8d23173208d4637815b055e0acc1538d1111c234741a289a78772430a470c09f014a0ffc1cf84070816347c6938087018a097412b8d131a2a070c10188c383d63f5c83147f787fe021c20184051a3a349469383411eda01d486747ab8fee1eac68a47f7a1fe466a3e8c57b1a4d1eae3d58197046a342a3d5c78100c201fc20080d90c721b4434080d9065e348a3c0c23b047a08fc1218d131a221e0469347999a2a081406d8243237209b410c8d128f2704f4685477f880a349a356d08501620f040198f6c8d233db405880768c9f193c692468d81aa01c22b9c219213d10be1578d1685ff10bc395426f8a8a08f403e918104321a3432186ad0d2218ec2b982ff04dd1dae12492168eb70aa468b47539fce34323a8c07d0f311d2e689874985ba34323a0d0671a491c1e289840b01b619dc6378d17029e348c687832f07361b5435f842f07091b4e6918681829e345a33bc0db049a080c339c39d101d193e20384031a3e348404382868c6b343c0748199219e34622d0c003001a43c22bac6811a15147e6868519832a343a217c3351a3e0cc468d86111a4910ae8dc8d12878f0c5468c43bd9a2e0db60a1814718de0e7c69142d59a1e06548be8d0c846b050c68b41f38a260cc420583868397147c28c417987661dd20abc15719de0e747864157872a0e6467f41398fa2362209bca710222230a098d19b1b6d045e0848dc107e23482084c3f501f30fa468f40f58066072c85b836c800303e40008b7f000203d40a78137180103d65f9800181f204242d985b704f609e4000829705a636e407a804d027e01dc091814b17a20e4c0b48cd3032e160c61c80d9098a1ccc33986d7065e10ac61a840102ad03d62c182790b66000414b82d31772085c07a8ba301f236e42fa8c39022e2f440a28cd309c2335208bc6ab0c6a19c40b880410b660b4c2db81970d721ccc2618cd309460f2409c40f584f216cc000829705a62ee407c8db90bea09ec649804b0a8e21f487d8cd2800303e413c8217000207cc1de8db916f603d40a88b790552442c3a58b8916ee193c1148643046a2e0a07ac27901f20ef40f98b7b0b062e446dc81310002019c084859d0b4617dc13d82730ac6053416181170a52365c0fb80f500660ffc1c841178b3a168c0f9827901f20ef46dc8131029a0b0c5bd858317220004033810904f62e3420180f5000203e41de85630bee365c5bb8583172204c4033853705aa06ac08b841707da2e3a07ac19701b216dc0408229078e05e45c18b7d00fa03d43098249172e433c5ca43bd8262052c0008131029e07cc2fb8563077a194c8158bd1177208dc60e81bd00ba03b43a58045192601f432783bf0792183461a833118650ef60008131029e07cc2c1847b00ce17d42da859d0b4617dc13d856305860bdc87d804b046e064416e83d105aa06ac08b84171b321fdc383875b19210b562fa85b30b6e137425141f3826203e40a281f28263160c2fa84e105aa04c41de813f19aa30f21dec2d50262000408485a30b6e05540268123077a08a40bc8f72877b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c68e409780be09ac1de811b01fe343403d8103020204ec01886410d2a3f4c04b8d1904e2343a04bc0c304b6344c0e18097033a34721dec0ff0a3d06765cc83bc8237040c08080311732046c0ce8d1d077b146c1c842ab9a3e142c322419d979e349c0ce80290046049c08d80c5018e1cac68880ff1a1a04ec289840b0a320ef431e419d8052008c093811b018a067468c872b1a22040c080803117322f4c68e8757078231bc1018d171a2a0aac19087c897a700a40118127023603143958d1101fe343409d8031179e349c28981ff1a2a0acc0738c6f1a1e34840ca861707cd2f3e08d810302022e640e58576979b0aac68b4bc98836349208dc62d02352ebe20b8d1e8c5b069c6908bd31a1d046e0ce8d190236345c15582d4823718b420b811a8c5b03fc686807b02760ffc3958d1100be18b469390070d7e347c692841b1a3a144c19a83bd070906760ce862d033a040c0808b9903962eba5e3c40707cf0f9c68f4bc39eba347a5d7c57703392e266df8d1c96eb008c0148127018e069c06284131a4106760118029024e067439bc0c7034e031469084111a49067669387370e563444018819d0a263474470c645071a269c68f83b3233234823bbc40b08122e2239bcd270a16067607f8d0d033a0bdc3958d1100be040409d802f0e6e344c0e18777041a345c2a281431a3e31bc47082010ea1238601883ff07cd1dde03d813b0c8618ec20584091a3a3ddc68f4737a4660852395c42f005e07d209dc72b047600bc0fa872b0e6e349c127813a8e6f1cac11d802f20e91cae11d8023005200bc0938d11047e091468a8d130e5641b410a472b9a22093431acd270c5b107c692442b806619141c68d1f0766466a20ec405081610246908d1d1a3e021c39b400b833e402c02e81a7054e344c311800b0c72092c688852323710af60cf805d034e00f41e3862320161aec326812d0016004c15e8d271fb63474201872b054e142c21543c7834e2e640048d1b067a01bc1c9839d1a3a14a41c642bd880a093c803415f9a32066468740ab840602aa02bcd1b1a3a0cc42018061010e0e4c0d38127082e15ec6938d0f00ae018c07182b320d641bc12a8d111a26346428981991a6e0a9a02bc087082e15ec6938d1d1a36049c5cc8c6f02be142c2898d1104a641ac02b91b918e607dc689802f0c5a44dc15e8d0a82bf100c0d390468213069c084832f1a3904266928d1b098a0f040848c6f1a4e00fc0af4109898a069c211841d00d209941e08521212e31bc0748d1b001218a43388109010e18d486783c703711d4e2858645022d1ce620e812704ae0acc00d87388d83095c808467f81a201ba10cc2491ab1009e36980e508220d6c68e8d0f00c6049c10c8d1521fe1fdc68d80c520d60cc41cb82571a22349c5ba802684333d44072841106b6347403181271a360cc41cb867f1a3e021c0628d170f02343c06b82650286342c0cb84710d5a102c693826104ba3444689822f03fe0862356c6c1070519fe1ad8d1d1a360e5c3c08d0f01ae01fc2038d170286342c0cb84711b15086610c89128c9f0d0419c8bc286b7431c1a083391a36045c86380e50fcd07c6093823b04860acc68a41a19fa62082093c1a118de049c1c9867f1a4202b468b814f1a4635c41d08d1a8343049c33f8d210eee347406083a707461ab469141938012346a093c67f1a42049c3bb864e824f0d6c33f8d21034e06845e781271a22017c33f8d21034e1d4c0c9824b200e19f414d81f10022184a3a9c07b1a1a069469242e98fa234520d3c0d91a1d068628587771a3a068463781a7076a346c3bb8d1d0c8a19fc08b41a78eee3474060838e8343069c0d041e9a336347a0d3c1271a22092c0f481e31a321d4c0d341a18a161ddc68e80c10342425c68d41a18cfe34840938d1100be064c01f800905d2188c0f2864d0c7201ec0058d0d025a06846854777979e19fc6908403024e34440c98d0f01b234940d581a51a3234348c7824b05362f1a3aac23518dd19fe692867f0352342a33fc1a51a1a06ac68c81271a220a6c81a867f1a32049c6888b750eed1d4e7ec90628d5b0ec468d42e9824e344402f81931fda01ec68681a103460ba21bfc62320c50ba62ba8d18850f0edc400426b81ae343a0e3c0d320a1069e0d381a30ea6342a093cbcd024d04ee3ad8d18826714a40fb4127824e1a0414341279a1e342c0a98c6f026603440938d270eaa071c689803d00da188c315864d0d2a04ec68c826b175d04ee0c981a30276463c097412798de1ab401e8133024e03440c982e900da002c8db42e980b604cc0c980d1024e3f2c7f68d0d049e068c68c428782aa349417482a5055202fc0d28287038e48da174c0bf03ea194c0e48d2503560a1e0d282e8826704cc685823506fd04ce143813306fd0a1e05f81fb0a5202fc0fd85231a3a02fc0fa801f015a0dfc03b86531a2601f40c98d27081609241c98d0f07a20f3c6918d2108e203646c541338266148c2948d271a3a0a5c68788e11a420a1c68c8bc917a7035c56d48e181b22f241adcd1903563492099c0ad017e07dc0fd801f00660a5c03b8d0f07a23d5447083cf1a46346c68e8d2102663dac1ad437f86fe2f3e6858bcd835234921bfcd2503560dfc6874755817e41d2356c40b080a102468e8d211a3e0edc7af4127852e194c689824900fa) (ReplayFast.packedGroup 6 0x348c197847114e104261cd8108825b0f0409d40579a1e1fdc0968d2700ae345a096c0271a42343c0938739025a34743d58d1e80af343c3fb813521fe009c6908d0f078234743d58d2500ae347a09ad0ff1a3608d4685814f1a4604d42388d1d02770d6c6924135804e348469183a11a1e131420281a7046a342c0cb8aa909be0d6c68e87ab06621ab468f841703e104ce07287ee804f0f3c0138d24825b106412b82b28213065c23886ac820f347468887070c690416215813282070e4419c834103d103ae63980e71a4202ae68b809f852e0abc15482b1054a342c15e8d18812f080c135900b20c500b6685819f0ae900a613085232419008e19c8178801b039c36040099a1e31bc004800d177d002600a81270012095c83e4015800600ac00d802d010e347c2038d1d0a420ee47b2400d813e028c09380671a221cb474d8203008e0a5c68c9063192e18a418986710372130c00640099a1e31bc68a8009024e446c006c3ff097d002613082631a223a6c68c40038062000c68e800907fe2f1a004cd0f0012003469381051a4a042408180971a1604ec07581971fed003669280090212040c0558d0d0006347404b8d0b027603ac0118029024e003468a90931a42343c0cb800518de0acc20b8d1f00fe3fda006c0031a3a041c68885131a4a00240848103012e342c09d81ff02360052004c103020e34440018d1d012e342c09d8009025a349c289800d1a32095412d8d151a2607fc5d386191a421a0c36291ad03e6347c1f08d1a8013030c08181071a2234940018d1d012e342c075809d034e09ac6908d150012095c12881351a4e344c32a8513034104b608181071a22025c685813b01d6098c12e8d191a26067c14d9072820734940018d1d012e342c09384711a46040c0d381091a42030c8324103812e342c08d81071a22000c68e819d1a32040c12a825b04c634546898d2700fa070c2899238820704b404b8d0b020e34440c98d17052e067468c80031a3a11c4691805d0276049c803900b039609c41068203020509c60838d11027606fc3ac41cb83ca0df4831860c833b025c68581071a220a6c0c9c0971a1604ec075812d0c25041e692810704b2344c03e813b04a6345413580971a16017412f8d19033e18e433580c3024e343c18a819f170612e2083c0ab1a1a041c018801d004600a40178b9903ea07dc28e828a825b3494018807f178504260118029024e031c0d380c508223482082c03100fe13fc68f4015a22a00541c340ab9a4a00a40558d15020a008c09381090259040e0a78c6e8157040c69380ab1a22025c685819b00f6000c68e813b01d6008c014812704ae2dd408480c501ce34842018d170c26349414b829b16fa3462084c1030c69041613581031a4e02ac68880971a16000c68e80310186098c68c829b178e0412081c0ab1a22025c685819b00f6000c68e840b033a040c06180031a3a02ac6888513012e342c093825104aa344c68c8ba1053611c40848d251a46069c8328d208207040c0018d1d081602ac68880971a16066c03d8193033b067468a4193812e342c0558d110212345c14d8d190326049c1ef41098006042468e41938006347420580971a16066c03d813b01d60a5c3098103804600a40938736815700bc055810304d6135c68a41038156064c01781030209064e0018d1d004600a409383ff0816349c6928261025b423406240ab8c5a148c05580031a3a349c084c40b020b025c685807b033603ac09d8612815700bc093829703ea030c2608d248007025c685811b012e342c001812d1a22345c14d8d19021231bc08280ab0a160a5c09d81270326072c106c3df1a29072e09d826b020a02ac285810918de080c3a88d13012e342c001829b1a32077c03d87488327095412d8d151a2609ac1018750825b14a40554109878200c400e8690820b02ac0828d21080a1484693410580620ffc8624009812e342c0118029024e0022055c03111c1002686880e71a3241ac14d8d1080072f240188f6d020a3da4314810918de02ac68880031a2a0ee4690826b0012059468d4003805e049c0018253039502ae0848c6f020a3da431486551fa60e4c09d80ab025a345404f80028213041432b86d707760ed41df8d0f1a42348c0848d1500061ce43bf412d87720ecc0c98d208157080c055800703d5041604b8d0b020a046e0cb8d0e820b025c68580eb0259000e04b8d0b00ba04ec018800304a609541288d111a32344c0cf807d0236401c0d390c51a41000e04b8d0b027603ac01880230052049c5cc80c50566031c6378d0f032e04b43098f6900f6000c3148d0d00de041408383930ead072e20e8d270a5607da08dc67d21022082081c29703f1025e01880971a4e040c5c4811b012e349c12b8d1504c234440e582631a3209ac09d8d17028631bc1b690630c4e343a0e5c2030ea9040e04b8d27020604045cc81ca812f0ef408d80ff1a1a01ec081810102762e6404b8d1504a6083413883e70a3634721f3cd1100be102c31d81a7179509c6106811b012e34541298d1100be03fc68683bd00f604ec3bb863b046a31bc0688d0e841b046c04b8d1504a2344c1298d110386030c09d80310c8608342a283e6812f025c688802f0202040c5cc8d17055e07e42938490812f07fc04b419d84d6144c0ef40978062025c202840b1a42)) (q (ReplayFast.packedGroup 6 0x31c0348fec80e30a6c0f54069805a000c6858d19004e31bc10280691a220a6c3cf4069978200b668c802d1a2201a403f8d1f00fa344c00a80b1173246e468b851d0ba60a9489b85b080d30a5c0348015018e009c637805b1a42039c68783051a2901a601380ab18dd00b614b8015018e009c18f8c6e80530e9c83140038006049c09e8029179a3462014c003024e04f414b80291a220054063802705fa31ba014c003024e10bc09e4015811a34745e4808d1a3a00a40388d11002a00b4685819f1a32049c03491931a2608fc13580730c561a542b9402d805a34840468d1d005201c4688823f004e31bc1018003024e04f414b80730c463f940f7850b020501ce0168d21011a34740138c6f005201c4688820304d601cc8318d1b072642ca00ac02d1a4200540468d1d005201c4688823f004e31bc101826b010e346c01f83a308e6168403f82aa810f00540468d1d005201c4688823f004e31bc101826b00b60ce4043900700fe347c04b850b0b420e4c7af4097811a347403f8d1f082a425a043c08d1a3a025c7b68097011a347420a8d1f00fe0e342858086812f009c637802900e234441c9809680e700fc1d1868c805b15e4039808d1a3a027c0168d1f1a4e023468e840f024e01a4082815f2326344c2a280711a220054014823f004e31bc10185710c3104160168d1f00fe021c0468d1d00e6027e2858800810f005401480711a2208fc0138c6f040609ac02d877080e70234082402d811a027c68e4015805a0054690402d9a4a00a40388d11047e09ac0138c6f040601cc0168d19011a347403484050802349c68f8087219d00560468d1d002a349c2048d1f013f0ee47af40159a4a00a40388d11047e09ac0138c6f040601cc0168d19011a34740348015219d01ce001812700e604f2046c08d1a42027c07cc5791a4d027e0138c6f005201c4688808d1a4208fc101826b024e203c1cf87411a4502361b8802900e2344411f802718de080c13581270cee041c1ce84031a4e0234689808504ba03140328d0b02361da404f408d80e234440138c6f0052080c11f840304d60e74305850b0cee349c1b88107011a406c68c409f80b6027a046c0711a22070c03e8403004e31bc1ce8029047e080c135805b011a027e31c837e811b009c637839d005201c4688823f040609ac461819f037101c6014826b004e31bc04682591a26027c69080f91a3a0e7403840f9826a027c690808d018605942948d1b22b603e209ac08d00520964689826b004e04d4637409f811a0964689802904d6009c637809f026b0e4c038410587723472051cf771a3901c601e820500e218ac34a8b9a813f027c82b8d1c813f027c05183e11a3d028e04682591a260984693840b04be3464014826b004e31bc02d826e813f009c6378d1b0732023412c8d13005209945cf408d80ce00a40138c6f024e027c6908ffb1a3e081404f8d2100ce049c69284110506031468985790119027e014802718de028c68e809f0a160414102802718de00f409d4105804e31bc31186bb05fd027e0518d1d005209940138c6f024e00f4102813b0c561a543cc8635241900a668a802915b6348404f8d1104a6028e2948104813f2b6c6908d15005201a40938193013e10142008d271a3e095c04380c4813f34543e88d15026a027c689824515b634840d3802718de016c051807d200e19f44108297032600a40348003024e05e468f8087018a09540d08d1882f3345409a809f1a26091456d8d21034e009c637805b02f2028e0c9809f1a26070c68b8d15005201a409a81270146057c12a8321018a15ec13e80871a4e085c68f85450ed5064e68a8bc9005105e62a2807d0df5027e68a802900d2049c5e4906e811b349c2a287ba8053160c04f8d1d004e31bc0938d210052344c042906b1a2215ec0ce8d268053347409a802718de34840bc8d1f20b21b0c7e98029011a344412288210326185c0dcc29705aa342a046c029040e027c093806704a645dc046402982f2347c68e802718de34841ce809f024e06e46888253241a00a483585370f2a349a0dcc135004e31bc82c86bd0c86070c12286170af6349c0af821904aa40f20d0c29b0f25064e201802718de069c02d8d17064234640af829b054e19f441041799a3a34840138c6f1a4a100c0d381350c22411c68d409f9a3a04d40bc85f90bfa027c2bd85831a4e34840d08d111b2e14dc2978193004e31bc0d390590d7e1b541f48d1b06ca11845d98d228343009c637819d849a08040138c6f034e19ca04fc1350af6349c0138c6f0b0634841ce81a721f20ffc02d819d1a22345c1908d0f1a32027c0cc86531a26410c80582a6833b009c637824d1a2e0c846878d190332185c0c9cd1f082e34920bccb99032643e42c081788327160410b813507fe2e642bd8d270bfe089c68981c10ed634942a28bae82f343a468b413b873a1a3209acbcb0af6349c09a8d110a263474285813b22b6347c1f48fc91a3504ee1dc83b30ea6346a09ac50b024e094c9068581026a43e41768d96826b31cc8dc9176825b3f140fb410981ca2ec202bc243200d009e013812d1a4e015c68e83c10c9e1dd202bc0571a2a1e0411a8d0b004e348468781a70da6003e2018197073611c4084800f1b1504b602b8d150f02009c69081a71a1e08d4685819700ba10140968d1d0d02) (ReplayFast.packedGroup 6 0x7443e1856500ce019405c82f70592169400c8509194244ca05cc0b904be0b3c023880b1026049c2b4880c84bf15ac023825f1022011c3d3853905ad15d62f6872e841b12141064573887a17a48df4571893a10cc2b8425d8ab609722b8c53b13a515ae84880b884bf097c05c45198ab62a82188c49d055902e605c82ad093a016205cd249021602e483c806500c60c446a7815908f634a2188c519017241e40ab87af2492011c032806302b2047c23d87830ffe06bc106415780ca018c24b8158817702ec2468487102d02ee3ff84810ff902e603380650172055c43291748173146405d80b90a7a0c442b585350ae20bec8414571808e019c405916f0f4d15ae29e92148a57173c2f345279bda3b142388eca8a3f17ac8d3451d840a3312249c4af092514663f2853b0f4207543f545158b7e17043eb45078b7a1704499416f8d3a0a542c985991d3d05b6259846e819f033c0b7816d1b35033e001816b1a9103360668d6501b6355a066c0cd019e3aba27fc5f70659135e7298f0e8923065c0cf8e4888e701e403f8d3a88b301ec800443585da0b82217c11908d504168f681051a5a0fd4704442b8902122c4b7441d80ba01846f34419880610142008f1a882f0b3c2e891f6882b10dc2c24071833e0a6c3be8070881702143da407380e601da1fcc74d1f2236521f3d1d123b10f7e0a9807701c6039476343c7811208ba1dfceb103fe39fa1dec08902e50ee616981548763080c0814391891a256a1c3c319205a40721bfc0310042048a1b6c36d0cdd097e2eb82d2805b00b412f815686db194410d419d8b5a06721adc1af23290d06536856914dd091e12582471ccd0ce61e78584865f0fbc1f983f91af104060808bba863f2cfc0ea898082430d242e68a60823304640908034860b470c7c542a5832a0a9217fc55b25690bf623f8e4682c306540b04071849601c2007c0d9001d0ba606c832e811f0bcc04742dd8bd240fa137c59f04dd0b56064877a831309e40c442bd893a10d2155c5d705550aa62b182a88567038488742b18bd2481a157c5bf0a290aae2dd878685530bc42b542a78aaa2b8a152c0cb1a85086e0cd878e8073086c01c429380ba067c320428b819a49ba141c1a32325055e2d38bfa804f009c0ab839f07360e5c6764027804e0a0c1d283a119ed0a0e78283a719d5009e0138f0684e3166c76c426f8b4a16b4051426b84be07ea131c3391fd509761ac848b10b103e63a789c10dee03e4253425b869a3cca12cc499229909163658f32847b158c43742358d4a0a7a113c2f70a6508368108c2a83eb0b4492d41f389ca48020f8c2f3203107be0d787f883db12c417991710a0d07ae24b903883d316d46e741cb8aa628420e4cf632401070e257918a837316dc8b04027804e3c72014c2f1005106c60ff882e834f157c38141a18d3e341a0cec2c3058a097c09641938e26145a0bcce6d072e39aa0b2c6db05261cc20afc485185504ee1e48364826b06ac8304127808e41e435488128237065c0da41078aaa1162082d1ed1bf5040e8da810306a62552081c359236903e61f483ef1ecd03be07781b081d70634028818a81d31cbc2c7850281570d647e340a58ab6155c5b440a180a240da04fc09f0142126c59840a1813e028424d8fee81470d141c640a18142027c257847b0146126c213917b1695028e24d8b5e8143027c24d8b72813f027c2578b5d08f6126456a8b2f084e211204fc81f0aae11ec67240978abe156c4f6408d811a32bc1008e28811b08140ff8cac810f155488e406d895e1382034c2eb064d015e2fe8326805b169c2d782c2805309e4192402782ae0e8c67c401588822972005c481228500262f6861a800f035c02b400585e60ca2001c005052e002468880031a16001c00a823d176900160138007002a001468a80e9048603e2002c0091a22001c0018d0b002a001411e8d12800b002c68c80050006342c0138c6f002a031c16e8d0d007a3f2a005c01501ce348400280031a16009c6378007014a0284063824f007a349c03686230016492a012c2d30bca054a004c009000d001600380051a22002611f824d05d1001600380a5002a02a40138c6f024e001468c8241176e345469080ab010d001600380a50009001e00380270052005407480091a3e009405140098006342c0138409001100a600380251a3a005405880af024e039c20e8d210802349c68f8341217d00960018d0b004e100c2058d210013349c0048d24800f00b40038d11005200163ad80031a16005406380af004e31bc0fa81fb040a345407385291a42343c68e8025000900a60018d0b023600b40348015018e009c637805b007a3fb2003c02d0006342c034811b0052345404680031a16005406380b1004e31bc02d8639200e3fb43ed86230cfa001c83181ed07260df4285838f1a3900a6046802d005201a603e807b0e9500a60018d0b002a343c0cb80e71a42031c058802718de016c31c8fed0c4600fc831802900d2346a046c027040231ba034c39d1a460ec468e402d8006342c00a80c7004e31bc68c802d1a220a6c18f402d80d234540168d19010f009c637803d002a03ac0018d0b01ce34840cf80c700b640ac32981c91a26149c153900b078d01a60138c6f040a009c637803d00d101ce05781f480d3000c6858d19033e009c637805b002a))) (q (q (ReplayFast.packedGroup 6 0x2392391c5c10bb61cf434c91db0e121cfc391908f0ea91c8e39888ff11b211442ad80e888eb11d42e085db0e7a1a648ed810b0ed511d62f090d70b82176c39e86990bae1dc42b2872308ea423c57a8e23089614bc13282d312ce07e455f82ed0a761526649823888eb152486b83010b82176c39e87230bde1dc42b286db11ee2364245847511c91c8e3b885650b8217842ed873d0d32435c8ed810b06020d7c14085c10bb61cec35087730e4614bc4c48b5514ae2d72391c5c10bb61d1438081af0e4613223b9c5c10bb61d1438088e511ee23342428f968a931dc418090d70bc21dd42a085c10bb61cf434c87450e0215248478af50a761dca2a4c6810a9223623bac5e121ae17042ed873d0d32476c08587710aca0d7c18087450e021cfc2ba88f10a822cd43b9c1af0ee50d7e24c835f0a1216ac23547738e46133c00c4771a1ae0c042f087730b82176c3a287010ab623fc5a7877116451dce2e085db0e7e15d447885c10bb6150439f85750e8a1c0458990710ee312140c045e18bc20c0486b88c10b82175c14090250216044412c8a6e8bc3435c2e085db0e8a1c0454485e114f2121429d8f9714cd178686b8a8d0ab617048c2902882bf17042ed873d21ae1a6489286db0e7e175c0c387cb0aea2bb40af854106a6006223ac43d08ea3dea2a4c5c10bb61cf436d8f0102be0d4c29d801886030c04214c5d70ea50c0618090d70b82176c39d8f3b0e7e10a42ba8f17169110a62ad80a521b22c8a181c48101750c0686b85d714f20c042a48d670ce62a3453787cb0b8202ea180d0d715121fd43f88169152e170424285d90e8a1c0439d8f3b0c0a31d47c184c906060c042f084291fbd11d64ff84748a2f13b42b485168bf7158c8ee45499ace0472104c3dd041109265808481164d082689185491fea0924104446d8bfa17ec236476b8bae0962354c53b15350be664990ff0471096616982588123047c0c3809082570be409582a08a970f741fe4259895e125c354846e83d717ac2a5418b85de0962048c4b105ea064404881eb092e48240b64187896212741dc917d0316061c26d84e10352325400e813c84b312c408f849704b2062c0b6917d06c646848cf47698aae3e1a3adc5c124f91d6688c873c8eaf26440e88a028eab2bf40ea89668bab31cc0fd85d51b951d4e29d811c8ea317ac672474b899e27ea398c73111fd1d262af835302bd152e2ac870288e715a42a54443871a0d0c23341578916055a090c5bf024100e6064803880cf12c403342b780f611ca080c2b7020103de07b8442836308fc0d847478bd621e23a0c05b1fd902ae2ad80aa810f17ac04340f5803e03d239cc24d101d133603f84cc8893470c224473794a607644d846818d02122c908473181762362385c5630371018e672806324bd0a2e03c828a8a071cbc814870b0b1216fc2e08503146d1cb6457848111611a762f4869c8d071a0c24591aa8e57155c5a747138b5e2142383c7d9103634e470746fba4ca4a3a36bc55711351b4e2af855714111b2e088868a8d8b157c2ab89c88d871d34360cf3b193d1afe17d895a82bf16440af46bd8d2e1a847bf45918b22114a356ca1f091a28a2316d1b90c5918863108c748d531d1c0ad469d8bd6267a316c1f704a608c2215c42b0c59046608c820e8d230d7c7ca468d8aae2bb2341caf9090a2b92340d10911ad19f690c890a8cef06bc2674673895e16dc08f849702da138417789cd1e7e064232bc55707ba49b232ad1b9046115de06085768c9f05540ac804d20a5191644289608c7b1c8c5604635a1120b02316c95d090a2582313c0011fb911a641c84688c373df438146198356031212fc25f09c101a6183806883db0b2c24e81ec8c2f17a479e420d835e0832306cfbf1389182e2ad85f08c0f006489041eda38a07b48b14493892623122eecf930591174e11e821283d3156c0f4425d84ba11a22d0c4b30321166e2cd85a107da0fa46b045a19da20fd46b1459b9aca3b7c1f88ed28b1f0d340b6458b83b2244a2a8c9c3090a26fa28ac02f2345124e4678481118d11562df90288817037c04c400b8016102a217c00b085d046600581188507002c14141ed801607b2006c00b001911260059242885b002c4f443678016181a147c00b051d0c46005922285ff002c8c942ad8016433a14cc00b21a1031600580c484bf002c2164035801600d212ec00b089107a62ab8ac883072184913809882bf15448df415786b209742c4858b12220a6205dc2ff0bb9019e24f84e080cb2a941ac8aca80b346ec7d99142803317ac55c400b8032002c168800b04be0162005c05900161ef403282ad08f60c440ab87ad0f521e9c2df83670bb1019600c82cb1d4e14543ce821d0925018e2c385912281002e033800b20f1011e17881e88017018c2c780670176011c6a787ff18561cf436d8047003248640e887830f860bcc25881e900162022031c58f00ce019403187af1f82060c251815f1a9e1cf421e86db1f7a11522c7c067220a019c2df80590032018c0ab87730596042c0238fb90fa5160624288448ae304446ee456b83fe2e02249c49d241d06ee7378205198106de0dd809d036d0b5e21e91e284bf127c15641278d8e3ff205cc2011bb1006600c806780b2124c2b84019808e1e9c0ea88090a5e097c144825f008e1e9c0ea88090b6a) (ReplayFast.packedGroup 6 0x155c2de85d90e7a1c6423988ba836f023429781b70a7634a40888353115906de0db873d0bb216342de86cb116906de36d915111120744450408d8a5e062c22581f90122072c04685c10502409408885d70dae074412d8279055208cc29d88c903b9023626185c10502072c2ed873b0d420a8c39e86db204a043c08885ef0a5e062c22581f901220c4c36b81d1039e087429d825b05e209e41548c931f1e0ca4046876b05ee06dc229924f0ce21334642425b8aae229a10ec1110b8214bc246844f08a214ec0b288cb119907762518258839714bc0c580910396339c2e085d90e7a1a64847873b0d42227c48381e503a2493c11388aa8397175c24681cb0a76124a0e5c5c122a906b60888ea8831714ec0c541a7893210ba0c5c18b01220bc43cc82a904f2324c0d3832905ee28d423d85c10502176c39d86a10542049410e8152834f02440c582a91926069c13c856505e21e642ef873d1df20ca40d681dd223228e40e58a2083bb446452541ad85ee177c39d86a1249e32142ef873b0d420bdc92781e50a5e48fc3a287010e7a06b40ee8f970c0d07762ab83eb0b022ca20d6d1190b71069e0d3852f0a0e176c39e81dd091e06b421385811255077688c8956835b077429785070bb61cfc0d68575112506b60ee80910316069c0d6878e83bb02440c581a70aae255c36b81ad8a5e141c2ed873d0d320a148ed804505021d14380873b0d42085c27e8427099e06b429982f7249e471c0df81dd0cea19342c0812e834f1e6449785c10bb61cf488c89888317069c3cc818b04b6123c362855084b7069c0c587991ce215420c5c79f0316177c39e91191361062e3cf818b230615020c5c79f0f3a096c3cc8e710d8a14bc63985c10bb21cf434c91db0816109c0c585571412229c0f2817108d91e7e0e8879d8a5e141c2ec873d0f3a4464490479d8f32157c34e879c88db160c6a8425b8f32069c12d846d0aa307443cf446d84b611b48c18ce488db07440d3425b8f32096c2af85510f32123c738425b8d8a157c2ab89b10bbe069c3a186c90122157c3d085570e761a8429785c11f72042c50481e5249e0bdc19489e504b611b23d0c7991ce11e7e3cf848f003215044d1479f935615042f689ea834f14bc28381a70d3a40a20d3c52f0a0e176c39e81a70aae24820d3c5ef034d1e766728541125e123c4934799812215842da84af24151e5666f82051d611e4e2fe82388f1f006467245918b221c0a2eec5dd24651e1e87f8f431ae11e0e04c922503051e06362848d15cd1dfe8dc8abe8efb16ec2f48f7d20511dee2dd85e920521de62ad855f12391dde1a988248eeb38844f94773913a022c491476d8eda32fc0ff8cd089eb155c27a476b8ed6234c22088d48ee33fcc57f476b887e10f446f451986b214623abc08b13cd1d56215898b12ee11f44b44751827a054a3a5c8f911b611f44734739a2962b5a032c5e100c91cde3f987e100051cc66a58d5f18fa354c6988e9b1ad91cbe7e1856910ba1d7a10accb91c7e39947198e591ca2328c1cc8738834702fc10a81a285cf2b4c1ee8aba83470b840d182e68e5b3bf44434723818642d2384cb09160a15a4586434b8b4e16941a5460382fa064211ac5c70c0608d43b047078e0e0e6c1d38cfc8e0f340c1cf8f208d5b17a47d146918182221a343cd33046117861aa835315fd16e65aa898903ca292a281c35315e5057e28187b28263057c4ce4117822e04c46da452588ce17e4284451d86ae2ad2281c2010e0d0d161a28cba88eb12bc7b7435f80420e321a2ce79073a39f2180ccf10d0e33ea138d02b23220ca212cccd70a3a39ca0c3c801030e269a0fec7cb165a2c2423f8ad2830f14941a2415784e2055c9338cdc82bf0f744c04157a48e0e5466c4107945a259c0f28b02812307f40ab855302be041c04888b7030e157c4d882ed037228b490c848d0a7628820c3c15f020e061c52941fd820e057c50c8091116e292c1068a388317123c2678f811e6d061e2ad8157820e057c0fe8a4120510246083815f02ae297c2eb8a390122062c51684810b7244d4085873d0db628740c38a208123041c0af8a3902ae07f42eb8a53060628b4048873682af041c0af8a3902ae288452581cb884e16020abc15f020e292c0ab8a2d0d22294c520887482af057c0838a4b02ae14ec5294107820e17ac2ab90290a5e48fa083c15f039609642ab85eb020e1d4481485bf0b1a1cb46aa8a24820f155c2f581070bae0c040c341078aae17ac8148ce50d5a16fc3bc8107144909660e584970aae12bc2f58ea902160964237430182163aa212cc34d0a05072e0af85570bd61cbc39f85db19ca48fc29b8a3482bf435c0e581d10b820a04812815f04b2226c088896684b30a042e0902502161dac1af41cba1ae0a042e08301204a042c0af835f0bae229c088825913b1057e23a835f031616d40e5815e86bf435c18084750b82176c39f8281204a042c10985e10e8a1c04384855f0aa627ec453921d035e27641af86c5091e1d2a384d0d7060215048c181d10bda25fa2f0c9b90abe15d454044758602435c2e085db0e7e1d5c0ec89f11efa15d2074c5db0e7a1cfc38480e8860317042f085db0e761a8439e86990602435c14084750e461cc4847852f12ce2c0c52b8b0a8e63435c18084750e4617042ed873d0db6236429d88cd143a)) (q (ReplayFast.packedGroup 6 0x155c92c45758d021d2a2afc2590ee61cc22a8c5610a123d4487f85848a9b2b3c56b856915a5150e11f81ff1c3906c60df81b103fe2daa2a0c8a31b0e07444db4107a5362752074c0e9020e339228fc8510981141e29091a4817302e410281ff0eda11c464c450383fe3a5205cc76d08e202e464d41a38346059c6ba44f9815e437a27bc38d1db506864cc899d09da0682279c801071e469489840cf819e385c0678d3d1b1d0c064d28301073a0e8c78444e386fa1dda267cfdd21f213020d0c977130206844ce40f58ac213cc07a81f6899b17b41ad44a589da351224cc5c51f86150c6f842fd85fa1d92096c1f7149e04b2249c3dd1af5122e088896888e7276c08888a888db11f4244894e88b317148b9867a848b17a48ca41f386aa09140f9444f887a11fc4d7444b8bd23d9a214c4890b86102e1be882487ef109c55a43bd8e722dc21c8c9df154207645044387842221321a8c0bf0aed0c3e2589086861b013c1b540db81b6034c66e42bf83aa10aa0f5c1eb18ad0836018816684130c4c048410d93c205ac3fc40a5821a029422a8208821b0434031915c8413029478b810d00c62c9a052c3070abe155c031830d014a018c047810d151a154c10688ff04121caa106c10d00c60afc4fb820d13c50c362ab8553021a018c5918f7d11fe377c17681b915f9082614481af05da16ec80e83871c461cf417b82650cc648cc11c815d0779076e088850122a504362ad8f1703b20abc07481db06a2207c814874d0b7e1c5c4748843165e2c5c0868208860f023c04840e981d216242c391cc857f157c45242af9d52161c2c99024854717a436142a18bd6195a142c5ed094903de02e80f68337066c22c41ed8b8a14120f5c399189d06b627681a188823512083c47b0b1d023e04782a100c6041c34e898d014a0aba083c06303aa45745a980a50545023e0f581a103da068408382a103d606b44b5899f23aa1c3c370808f07220a120d6c1d5020d06860f582bf020e0a840ea889f015725ac4cf811123aa02ac0d08710820f0a840f581ad020e07b62db84b10a21041e0f582a100c606b4052915d160215040838a5503da2b320d6c063014a240c0d682bf8b6e12bc28841ada2ba06b458042afa0ba25e2151d05d164d0a8615081ea800b38dc002408f896247142b184330a66137404782ad1fa10a8671b8532850b0d646e680ba844f096c4ca41eb844e018c3bd81ea844f0754113806304b70744503422780c61df20f5c92503b226520e7c14908dd062e1aa8502823342343c54107891a0d4c11340638a5e14ec0f58062811b17b42f590dd20e1018e031808d0a760aac0c585e923d2426431e4063811a14ec15580630bb61cf488c89a880c7018c29d808d0b6a3c5c257855f0aae27344de86c4811b14ec08382ab0bb21d14380808d0232073c40f90290aae0fcc54b890b10d62d720e7c2ab0bb21d1438082850e861b247fc8b6f15aa3ccc5ae4119811a018c25785b5139a026e89782ab103e40a2046c1cf0136023408382ab0bb214ec14482ed19ce1d14380873b0dca155c08c825b002a239455786771635096e47881811669073e031809b0b6a12bc4e6411984b62a445338ccf1501026e15585d90e8a1c04031853b0136073c27b84f90b560a8408c409b8a760aac2ec87450e02026c0e7c1cf1e2e3e5c738409b8ac2142429d809a85431f3478b409b8556018c24b8fc901360d342ec87430d923c5c36286d30aae157c4f28f3106fa0fdc6bb4285963e29f4559867711d1089e113873d0bb2161c59c42278db61642031c2ab00c6176c39e82270d063c5c14282a3090a43ba142c48b0902155c58d42278556041c03185db0e8a1c0414282270542155c57a818111b10a8e88c8ae0850b0aac03185db0e8a1c04113853b0aae486447b8f971199018e03185d70a760a142ab81fc84b7155c53c406384b60bb412d8565054614242d285ad09c614ec083808d0556176439e871900c60a84225862d0bba0bdc187830d06ce0cdc13282310b0a081c2b38729055e1a342a68b0a855f0afc90c8907055e234215fd21911d10a8e04682ab0bb21cf4031881f0db60d3415182890d1a3eb400a8adf15b2195c57042a38cf23dec90c88de8543155c460921914dd096e29d85d704b61e040fe85eb205216fc2de8aad091a2b7a12dc25b00c7018c67285ed0bd638e492f425b95ce1b142ef92190e7a096c36d8748850b207c81485bb0b7a241c0d68b06844f448467385eb0cfa497a0cec5ab0339041e29d8106843b3f241a38420831742940c58ac4820f041c0f5c5d70239041e0838279011a0b2c183917724761dbc7c982be83bb12dc77541cf8d8a1e3a0e5c14b0c05041e046810705d60c1c19241bb9ea21e1a0dbc3070a65062e2438b1e820f0b2c046c429031614bc0469253020e3fe45164107820e02340c581cb020e02440db82a9046609e4046852f0316112c0fc8f170a5e2c1c58581e515e23e3c1ee81ba820f14bc0c5808d24a6176c39d86a1012206dc2ab8106836f02340c58ae7036e072e3ad8966836f14ec0db818b03a225ea0dbc091036e14bc0c5808d24a6176439d86a10a3e041e0838227249d06de297818b011a494c2ec873d036e07440f58966836f44644ec408d836e1204246808d0a76286a0dbc08d0a5e02440db8189040e486445b88b509da) (ReplayFast.packedGroup 6 0x1bc65d805b00760344079cfcd0cfd01be0088e77007239d412780351cfe3a0435f8c0b076a39e4030806f1cfa104479f82b3078a03c617a85631ea610e2037c199050639ec03f86bf01b213148548169221d004601c8e75049e066401a8e7f050639ec03f80131b3e0d34228806f197600440308e7907e2353407883e9046639f40b683bb0ff503c61c98c9280230a0c73d807f006a39fc01c8e750332093c0378cbb002203640658e7d21563532008c2831cf601fc0cc824f00de32ec0098d9f200e18ec88886470c8619ac1f88d4d009608cc0be8169042e049c8538e69002246a410c8e6680df016c1d280d11f9a03f201cc0350026056c01c8e771d020a0c73d806f1d061e14369406f807239dc74081ab0d7e01bc20882ff050639ec078829901021b4a078c2831cf6399c2a280131b3e1afc6058e69079e070465a8d4d054a10e201cc06f025e01bc01a8e7f00720e7c36240398026367c01d8e8103561afc037841105fe399c33f86250c6203c46a68171007206d2078c6230d0a06ac35f841105fe399c1418081055a0a648fc80bda30239a2037c0351cfe004c6cf8e7d098a01bc2dc8cba80df39f41418e7b23e60f2c064806e810739fc1c983a1073639dc8648e78806b3a0416a8159006a1cc4064834500df324c6a640359d02056435f80bd0026367c740817b197600ec068806f0c461964805808305aa39e40648d4d00a600d46ed8197036606943498e1a806b3a0404180c91a9a014c04081590b020b5473c82831cf6101c19a80131b3e05ec65d803b01a201bc31186bb070a1724805806108f601fc35f8c0b181a06a40d981950202066470d8e7501fe45f415682bb1d060cf42868035037a182407880f3209e11120d9c081050639ec203806100fe1afc31c823b0e2e0314734841f1d0616448d48e6682f706cc041c6bf010610440ac84391cee0a0c73d84d502f5020e73b828301050b561418e7b0d7e320c73b817b0836135482a42a584661b1c0be428387c63a0213bc21f1cd2160c06442638872086e257836483671afc1e48d70819339f41fa80c91ced049e06b90768237004c6cf81a9034a376c7158e1b02d6046a07dc3a31202035487240838cfa39f2009c083002639dc0d980fb1cf2103c10d8f6d01f639e4009812701061b5c1a1915f06fd086e21986d683671a0473e417b87d239f207ec03f0cfd03ee35f808321b635340938e7f0dae130c07d8ddb08e23a0471580fd10f6386a07ec36d054903ee0938e7f002639dc041813f19763a040d987188027004c73e817b1cf2049c73f8f5119760e7c09380131cfa3d4465d8083056635340bd8e7900aa39fc16a86230c52193433886ed04c6113409180fb01fa376c70d84710435098e0938e7f01061b5c26183af1bb603ec7408ca504ed004e0bd8e79024e39fc04186bf08060e6c13186d50da2402c86d8d4d05aa32ec09f8ddb1c5611c40cb801284ef0e0c70d426382f639e40938e7f05d238aa0bdc17b071239f20bdc17b1a9a0fb430e41b58b0639a20bdc6bf0106436a093c1590e6239f40938e7708c6049c73b80830d7e443c13b833b1a99056624e86d6824f1a04041cc0b0dae020c6a686bf00a2049a097cf511975020e0978e77010639f4064c6111d01020e1318e1b02f638ac0ac8cbb025e39dc36b84b1010639fc23183c30e71020e04180c902d2130c35f83891cf20e7c16a86250c5218c433881b503323a0473a841105060a6473380391cd1098e7158159197604bc73b80550dae130c152866f20160b5434687311cfe0e7c73c84bb0a5e098a398c6d709aa3a02346c4b109c2480c641834482b338ac0ac8e7d0dae04bc73b8731029639fc0b484c309be0ed473c839b08061a340cb811b08e2004c33543b5876a43220acc12f1cee1afc0a583c5027e056239cd15906c91cc60658e2a8e33386c36b84c3074a0b54314867107070a94715412f87ea0fc473e905f1cf5004e35d864d0706004c09747178d7e001c1208e83055a39d2340c6bf0d011af614086bd23b51c460d4864e8dc314e41b241599ae2056236bc4b71d011a0686d86808da70fc46a646c98afa39a2362c3891cf10cee1f6833b1cf504060cc81971cea04046ed46bfa11a3a02346c13f1bb518461f686111cf5196e0b88fe10cb51a061fa8d4c8cfb0fa473d46758726141a316c3a5073e39dc0118e788c3b3ddc73d461988fe4972303c43f02223e7218dd23505ee463419f42b196e217a430c860715261874482865716ae06bc2b1862d16c6156c2f8833f056219a417b8a59246a0a240ae831b16da05cc1038cf307da3e7a316c6570c5a19d429d8ace8ceb2d5c2138619152618744828b57035e2dc42f48f9e8caf06e4303463d895e210230ec61d0ba618f230ec65716c606e430e465789623e9a0dcc56305da06e431ecb05168a10fc7a48b6c8c3318b431e861914b22dc42e382f70cf518f629986068c5b155c5b64619836e181e50581d11331180e35f89268bdf172c2e18a608bbb1b1481345db9172044451745d995de0d4c55d45b98076371a2c9c4110c31164603e90e08b1f3acc10f8d688b1b47f44c981d11409162624d894c80d30b3403445878b8e0a7c551872683b71b6c34c81db0e05160655785871556160455680190a722ac42de91e88b0f07544a74581929e14bc0ea8aaa8aef)))) (q (q (q (ReplayFast.packedGroup 6 0x14d456340f584f20aa40c48c930efd016e02d816320d103ce03185390a5e29344c582b10b960a040f2853305ee0a7c353871516be145c5ad40f1a21e0aa2077c1e5005209ac00540eb88c20d9205fc55723ad02de6d885e51b8502ce3ab88e6813b0f1c0b9409b93b611cc0b7403d80c600f2023c5390ea500f605f852f0a72026c023865701661d4c01e8909119e236c47980b706a615dc38d871f0dba1b3c04e403d813614e429780bf007a02cc32b80eb15a60df459640eb8aae195c15085d915de0356088816e816714e401e852f01360ef204ec55707f619e42119284807b14bc04d803d008e02cc2c18561013a04041c740b3813a026c29785611002161204ec09b0a0d00f6023803d07fe400c07885791e52100478f403d8a7214bc03180bf0166026c023803d0af615e404e82e702620c0475a8e4f0ed9027601e857b0ac245140238f18807b018c05f852f0a72011c2b084c301e6161407580f501fa035401e809d1e323c7c1a380ef1e1103567498e9101aa03bc1a38e88807b04bc07d83471caa080401e80d10f7e1d0207dc4c301fe395c07d8e4c825f093477c8f1a81ff034426180ff01de3be478a40ff9df23c0a07ec0f50ac202cc77c8cf481eb15840798585008e480c05980f519ee0fb41f48c7919d6037c88740f58a72018c09880bf0a5e1584079858501d6011c1008e9681e7011c2c18ec301e6417c0318539008e3c64102813081e702cc0238cfa81e33c642048f2681df24041d190e4817f011c0e140b986a6160205bc90907ba23ca059c539016615e402385510ea61584297809b1eb216b400e801f0b06324c05b814f09b617f411c81a2816f018c32b8561008e02dc1768238816f02e477640b38a72018c04d8c93008e158426e828d09be480c2fe814b029e02cc7aa82f91ef202b441e8139113a074445440b3808e137c0a785611df2026c649859a81374404023c5b50136011c26889cc808f02dc04d852f06a215842da80470b0a134c4e640478a7202dc04d852f06a206a40d280bf0a76432c02383e30b06018c0dc84e1034203cc25780f5058e02cc1be8e5d1e423a647128e07083203640f181e5033502de297853b219614e404d8047211a41848348063037203cc05b84af09a20b1c059837d1e423c9407f83a11ae23c2a05bd061013641a47e8856101fa02da059c65715a6129455d409b8a72026c84d80b3008e1584267853b0a5e0684865865701e203cc05b81a906a2161426a8527025e03bc2208a82825f09a43568a12816f418483485848167011c1f18561016614e429787530f0602dc0d590690b0a0c847718d6907da3ba205bc5390ac21d4c2da924d24160bac13a8305034a059c28a812e816741842978350813714bc0238a0f013502662bc84e0808f011c05b80b30981011e023852f00c614e414686570a76026438440eb84a603d204cc54d01e203cc1be847f0eed011e2c180630ac2159c2c2852f0132134c02385390cae02e67d285690d1102662b385610a7202641698585086214ec26084d50e2102662b385610b0a134c2da89cd0ace15842c284310c7e159c2b084150a7214ec2c2811d01321354218852f018a164c0d281a910023d1c0758e850376018c2af86570a9a056405c80f381e62cb20acc99d134212644bb412f8bfa0b8417282911079046e4e581d112b1040677c8421043a09bc28440ff8e0e3c9207ec5b50982273487c40f389da03c45988b150aae15a48ff40f18b86172459840ef952a2a0c54c84ed0ad23512075c1fb23723d1a064c7c1121e076449840bd8cbe089a049c725123606bc2a0408396f221f45c9406f8b8a10f423e85e9232a451c225874f0d5a19ec0cc80d90dd61014127820b08f1016e0c680eb1955012e17e90d88077079400540398a7a01dc00e804d1776055201ac80519c5004e6388af30a7227ba008c3b31f9100362de85ee801738ac1418e7b1d02004420384011cf239f400581c51ced002e74082831cf600442038e79080239f42048e830cea004c6cf8035197600ec33f86230d0a1afc1f883d907ae35340b080811c360694005800d017a399a01ac2831cf600442038e79080239f42048e830776141a008c0351d0200e400880831cf900460088e83006a39fc01c862d1976012c7a88e768097004474180351cfe00e41c983970a0e39e201cc0111d0600e473a8199006a39fc74082831cf601fc0098d9f0d7e012c65d803b01a219fc02d86290482091c3388e69001601bc08d81a51a9a131470d82291cfa05ac0778f3f1ced012e0088e83007239d401a8e8100261afc04980c90096091c00581a902a9032601a8e81050639ec0308e79019239f41da91f28193018473c8e7f0026367c0e283bb218639dc91484510ff5024e06c80d70191012e74080111d06107c01c8e75033200d473f82831cf601fc0098d9f0d7e190431c86950cd601bc6a68081009603c40b4816b0126386c10b81a5018a095c84e8e6881e306641418e7b00fe18e433581270e660326734857d1cf901be0cc80131b3e05c406481270d91016e02d80f2802301bc6a680c90026367c06580111cee00e473a824f03323a041418e7b00fe071473c80610c7618c413b86aa80df004473b80351d021afc605806f0726020c73e84111e7e03c4159406f807239d41278199050639ec03f80131b3e) (ReplayFast.packedGroup 6 0x1e6004807900fa220c80e873d0cc621b401e8863223e011c3c6407d801201f403fc71b0e7e01ea03ec00900fa213c2f5852f1b5221da03ec07f00fa13b42ab854e80f301e4047800880f302e403c87ec8173018c004407b8112177a03cc1d50f450026004807b00fe01e409c885b0f2e02e40dd8830817302e409c886900121e5c42d807b00fe01e44238441095a1be43348175021604c209cc0b9027201ec424807f038232a441b41c1817204e463d86f70e9e155c431413998f601ec03f807d02721c7c37b883f007a076c03f807d19e6212a09cc13903c620fc03f807d0381078e09c807f00fa1bdc01e81c11a0221b205ccc7b001201ec03f80b90f1212ac37b874f0aae1e3205ccc7b00f601fc05c911f0cc219a47c884ab03c617c205cc0b900f601fc3f484ab0dee1d3c2ab87f4838337a40e04131895e0a3424b863d041e0acc1f084db19160ada004c1390262002410941c18a6a213a004c23d038214e400485570ab621b2004c00900fe01e40f9881d06b20ff4366836e83e701ec03f807909561bd4366871d07fa448c1ac8826801301ec42580091045070663d807b00fe216c41891171f2207043a641e38aae214a0edc5570f8d04c6177879b150902e605c8131026b127c01c41318172076c3cd88810172448c38f81e30f9e04d4098882a83c7074c3df41bba22e1bbc8934135826a1e4403d8079225104d60f181bb017212c4179830b061214442b182790b460d9c90181350b09078e3e780b903b2076e01e8870837714cc3e781d10f7d02e60ed80b90273215c2f6807b00fe12ac7c881bb0e9902e605c8039093620742508803027220ca05cc0390936128423d807b00fe078c40c80b91c79078e22080390942126c0f182eb0de61ba423d807b0a6a213c7d788151462408a0f1c07b00fe445c79a881883b7219c424886900d21f7441b85c7007211ec03d807f088232a437986dd0dd2128424d8477100e004c1be8de1109e14c442f41c18aae220a0ddc557110106e6224820d05c906d617d86e68367034c11f8f750a8506b61c3821283472ee42ff41a188de013c12e41218692048459841958ca631cc118416d8b92173449940ef83aa05b201cc2d10071015e08c803a807314e429e81950a563ea401c80fb0342068c0778056834726540d1897080af14e40ca8fa900ae032201cc0390a7a06540d581d5035a25e40f9898c835b07540ca853d0356076492d8917093224820d5c1d50051068e24c8990834328dc52a849914a506761788d34832b14e4295819503b207444c741958a56065492d891e832b075401c852b03ba2c845a684830a7a03ea0c6cb2b14b62c1c568843d08fe4a2a01ccfa9031a1cb40338fa90071063626d84df0b0646f208fc90702222c1a08cc26b18e60c9202bc52b1f520794005826b18e60caa01cc057237a046401c40e9822222ca046c2ad06510226044808d0ce60292046c0e90902497c046855b08a90236074848124be023457e855708a903a62eb80e9011a022408f8b2303fa2cbc570901d0e7a359c0ed88e4823f49e41248ae50aaa277c22882ae81d317b42f5818c811b00f4044c089011a018c37d408d857e0226044811f01490226052808d00c602247be845501d225c40b6c1d113c50226031847b02da0d3404682f50b4202240ca873508aa03a43668b230a962c420cac195090a066e2ad872a832b155c2ad8b22831b2c4c2408aec82fb080466e417b875a1b7a0b7c28105f649540ff858682d705ac4b180130a6a14f44b281f3005105ae2e88fab02d6261425080291bc214d436c89870dca18620b5c53908f614d4250802902d605bc4b5899b06ae1724205416f8a7226540b5c4a1005214d40b584a1005204e425080290a6a07cc4b2416b931e258c081842882c706a40a98f5508de11ac2fe871282c317b4303415987ce476a093c199024d04e61a983f68203169408041318b6e11d2097c5bf107504ae1e582f8821b17a431041018b3e067207fc55707f5019e24f87b909c2136c39683cf1eb2193c00e8cca80b7087c1108176805300a407f82ef020212c4542806700b64592080c95b0b02040408686050ec21a943af86f10d32249c14085c50f4a04bc49c92550ff2476c09590131efe011406b8129047e06fc4a8844107b6129a097c95b12a61604080810d0c0a1d7c36d85c5005203fc522894d08da19ec7bd83f30a09043601482ef01fe0bdc3019023127104064a880ff059e17442c08029003211042e985390bce253407d847b227900a608080ff021a249c2e88953005224e44468019025e0d6c23d8faa825f03fc097853901f504be2aa8956821b2234080895312b600a40f78938820300a449c80ff0f72180c493895b0202476c34b8f3b0e4d040607f87b9124e00a449c860312b622344a8810d0b0100a607f8029093e16044ad8953111a04044a68111005211ec07f8019228e459c17b82d1064e0bc429c8778820300a407f844d0b1100a607f82d10a7203ec4ad8fa9124e171c2ad867b05ee00a42c540ff92b2006403180fb230e256a07ecad3056206b455d40fb8c1a03ec53280fd03ea2b2a07dc0ff01f6082456540fb95922b3455b82a101f503fe14482ed159a03fc56385c303d22b242b484ed02020bdc17082070e8d040656680191e7903fe29a8acb01fb2b2493c8acc81f7)) (q (ReplayFast.packedGroup 6 0x642da85b706ca036401f85b30176037e26a84a281b307ac1d2839f189101662da85b706ca313c82b83b1182d00fe0748c3f172a016401f8bdd01b2051c63440d981d200645ca85b50b6e0e9406c403f800230bc2da85b3007e080c29f8c190a52037c62c403f9806065c0008c2f0af231b412180d300323634628803f0732086462c84091ebe317a074c059079a0164219811b18d1037e2da85b700320e6406cc36518a1016602c8bdd01b2051c61f40d981b231a205dcc49189a0e745c540818a4214fa02cc0d9000217cc2c285670b6a17dc2d980bb00b2020429191b9046216341d480bc80b3049400085f30b0a159c2da85b30b6e037c29f80e9025e01644b4412f800217cc2c285670b6e04bc1d4896a825f00042da812501be0aac2f985850ace16cc29f830301d316d42d985b71326258c4ca92191686225c187898481bf00042f985850ace16d42d985b70a6e148c00c80df1326258c4ca8b4324322614901889681bf16cc2db80df12d2113c4ce40df8b3a168c2db830705920bdc394896b025e267a05dc0010be616142da85b30b6e02ec29b8523003202044b8897712ba25d44bc83570b763c4205dc5b301b216d42db80df12e225dc4ae82ab0175037e00085f30bee02048dc82310b6a03ba06cc5f508f6136408d40b581d228a2047c5f5210d020e2408c8681030204102856a810300045c28201181101260008b85074a30a2000c57b010216d42d9853f016a020c04080190b6a167c2ce85b30b6e160c00080df0a5a0dc47af808f172e2e445c08b8f0812163402f824d037e25ec05e8b93170e16ec0a3814d07562dec5bf8b790666012407680d9032e0832047c5b5010216cc071807700423db487c808f0b19037e000858304a614a406f80e3035609f206fc5b5016a020400c85b717222e341ca887e816b160c0408083003216d42d98001016a3df42c680a5017a05a42f486331c3203ba041c083042e020400c85f50b6a17dc2d985b70b06037c87f8c93174a2eac03283a1014a072c5d640df842e020c2c180b5010216d42d9857b0a7e167c2ce8b770b1a037c2968253011e40ea06fcb9101023d7c4168b8f07d22e2a05ac081003216d42db80b517560e8c6c840b5810216d42d9857b0a7e16dc05a80df0a5220b460a8c4d0402040a06fc081003216d42db86b6816b037c04080190b6a167c2ce85f70b6e0e741d183a7016a115c296837700a6094c1b5903b006630d419081f104e102d606f80810b6616dc2f9882d189e3ff40c184a30042431c90140838b6a085c04181e8810b02942c64083844a3c5c05e4081810602140408cc9035602d2041c083000206ae04781e881f72f6c6008c63182e311462b8bc50536036412584030415034637d8770810717d4313808304a6034424e825e81a316cc2da800101f61632041c00101a216cc1c982650b6a06ac13e80e3057a020c17b811b0a820cdc2c64083852e16742d182c1219a020c16440d1872617d42ce85a304aa00040d582970582433431a82c90a8e020e0a0808301a2046e2da85b30b6e1d545a881d50df62c92068cc01182e3114068824b023507a62da85b30b1906ae31385b305a616d42a080c90b2a02f417d8c30823706fc10088c281f7084c05240578a16015a00cc1ab0a72046c07d80190bba01ea07dc1e901e203ea0f4c11b00f61cf427e801903d21c0a12bc3dd0955046e08d81ab835603ea08dc0f10235093e29c8adc844f123411341ed89e213bc324801683771a4c819417f89ca05fa08ecf4916cd016615884e500b104366ff84c881fb155c52940f38a0e1612078c53b0a72047429d853900c6003401e80f1121a2d7c54c8ad71662120c33b86fd22322dca078c03d0a72018c29d852f056203c458e8ac309322d6a078c53900c614ec29780f301e215345698557021903ce0318539037503c629c852f00c60ac424184991f2e1bfc3748ccf168d025624181ec803b0acc47d910e801b06dc0788fd101fa108c02385390a5e00f429d80f305e215942da82a90a1203842d585ad0bfe322404a84b5014a34fc00e846b0562059c23d809f001a0b8c17b850481fb011c15982a881e303f41548579008e14bc2b288fb01e103f629d82490a7603f42978579007a469429988350601092664982a881fb14e4297853b0ace160403180fc848f0224672418d831a0ac403d873d22322ca20c6c18d0a722c820c6c1d512e5047e08f818c847708ec5368a6f14e60d042e185570d5908ee2978a6b03aa24ea119cf610b324702053c1990482049c33880a682bf0d74807402982be1f7c3d9866d073e00a2114c07b0e7a1c0c78b85ed00fd089e24780128013002485e420b8012082a037c00900dd08760048292800f0024003421980121d02107c0090b5103de00480f6841b00247f141df8012077a104c0090eb907f6004861283eb00248d741f380123fda053c009014d005e004801683c7002430741db80121a3a054c0a91ae1070611491bc837725dc5988cc7165a06ec58a89f90a5e0ac20ddc557165905d624d80388273423c0888f5a826307fc75640b9966e1994541403b947e2cec01d897c80ff260c03f80b900c62d2a05cc9830a7201fe0ea8b4080fb2d344c281e5148d01e61bd83810b01002603c800900fa177c39e86f1107d01e603c800900fe448a03ec0890011) (ReplayFast.packedGroup 6 0x75449e40e98a72037e53d807b0e7a446453c40018002061a06cc0010259028e00080a281a7000428d40c580021b1a05dc001056902760008510812f00048694089800244ca042c0011f89020e000833c80eb00042ff4049800216c200bc323002d00ee06b81da801f022429c803b001e01d201dc08900920bcc04282d1065a020c13c85350232246401d408d82ae0062042c0890a7202344be8089010a0b340e8809713d902360468088812f062415481c103390216007893f0106075453f407f8bd21462007c07f010a0a8c2ad800e810b02240078085011b1ee40464085810a003a011ca9f0b5e126c25982ef22ca12a428f400f811214e4007807f02de25f2007c00f00460222007c00f0f720222007c07f012e020c04e8089001e17142418535082e2cec2718ae8813b022429e8018812f022429c8b32811301fc04b92790111025e04b80490ea62cf204bd18901130c7c041c0f1000245e402440578d821a5a024c07f00ae00f40448097167e1ee401185351676172c024808305f619ea04bc0570092020c04481d513021ee4496807f0d3a1b0a024c057009200f403a40838106025c04185390112015c4f9855d0139020e0448057018a000402b80830aa644cc25787b90a7201fc05d85350ab623b451f8ae916760444068c1e50d79020e04480491506156c04140c58ab6027205dc55b12f902e61ab8018811301fc044805924f22cf204ec03d167d026600089cc811300f402b40838a7229fa02bc08300ae14e404488ed1666026451f81ef00fd026629c8b33035e105c574800f011f04441ea408980ae0224046c41703aa14e40b5896c8113156c04481d511250226041807f0bd217c435a80890d8628f2044c07f14d202160ea892c8107012402b853900eb29fc0ea893e80af012402b8a83009201d4540405780ae2cdc59a80758eb201ea02bc05700ea23cc024918d168e03c44f985590105015e03a88f30092463459f8b470aaa02e4132877511e601242aa833f05ee1c0c37e85f10cd206bc02b820719e6290c18d84cb02ba0fb40b940839c4202e203ac07501e238b403f4075903e01ec39e870300ea155447881af0112043203ac07b0e8a1c0447681af0112132202bc2ed05ca057404e40498092029402b40598ab608a2024c0690091015e02b81b70093029402c8049063d01660528049001a015e4f981d11301012601c849f0a72012402b8059162228fc2b888ec80b305d429c8ae880af05d41688059144e14d457581d913a20bc402b895e80b3012403f853d003200e423d835700b21b2c0ea82811259016646f84290a6a23ba024c1750a7a00644758a3d002604e458740238a7228fa007c53916210006011800f00ea17dc0248023029200042f98c930bea064411c85b50b660212024c0190092008c02c8c39010630d41cb8f511865020e0118059026630e202cc01900920e6c1d08c3500b230ca03ac0010be60ce2024c023009203941e78023000217d42da85f70be6324c03b8239009a02340a78083175a01d4600408d8be600042fb82390bea16d40d18ba317e601d60c88c8c8093003c00085f30b09003e03a802307a20234007808f190d003e024808d031e042c03a800f004600042da85f70b6617cc1e783c10b1a08e406e814318022f6c0cb8c69055a03ec2918654811f01d42fa854716a10236007808d0107008c0a78082811b01d401183cf011e046a03ac023000217dc2f9854903d2012668480490132042c05d808d001e008c03a8143083e16742d182ad0592098406281a510520292046c02300ea003c0a1814f000217dc2d983b91a12023205dc099003202ec0078023000216d42d9814f185a14fc649850b0a462eb40d88c168177121c6434099801e008c2fa85b7017600640a78149178a026411340bb8176003c06f8bc50b6e159c01185f5141e0f3c270868281770f44011408382922f12024c02301760f3c0078023029e003c06f80bb0092020c0688c690b6e114457b801281a3037c2db85b50b662f1421581d501a1020e2db80d315ee004c06c80831779037e0a4802281b30f2c01140d380460f2c62740bb809216dc0078019044e31a40a780228093003c01185f5029e136a007c0490176008c1e58c3307a230f41e08c35079e30e40008c270bea17dc2d985b70be62fcc27f84c5002611440d1813f17a21d54007847104ce29d205dc5790176141c61a40bb987200646c683951865016601185b50b6e2252024c579004617d402483d100b230d429090cb09b90166011804907a2006461c85b50b6e0e5409d8c32809317d4270403f87420062011c5f5007e008c2a384b6804700fc2da85b30032016406c83a50176106c01180d3035207147b69057009200c46078089027a080c4c9829703b206ca05dc059003203641d280ba81a7016400c80d9074a00fc2da85b700460d942bc804917aa314c5fc80d3032e432c7af90570a16312c607840903bd008e00085f30b0a008c5d440d980b200642da85b30b6e36345c580890bc1016602c8b93007e16dc2d980d9171a00646c68b8b072a037c5c840d9807e00042f9811509aa03ca02cc0d9007e00042d985b701d2016406f8c2c80b3036402c80e9800217cc0794059807e0364822805881b3006401f85b50b6616dc1b280d901760e8c1cc85e118aa1354939818a8177))) (q (q (ReplayFast.packedGroup 6 0x24c3fc419b83363d82082cf610aae0cbc092810514a63a2c14d8ef08453032c66d40cf8cda1ecc06580ce844f04c476c4225825a0b5a111cf490121087e80a84da843708340a68219807a06aa106c213029b0314007814d01e2047417780910ab601ec1ee84e7233905360ae814d012203c408e855b0bd23d1412b414d801e02442e991c9029d022e045814c840f04440a341db83b60642101c03d026a07ae00681aa83d3060c0e880a483c3075408e41c98ab60a8a00cc379003106e61b98018836f0d3c00c418b872a00620bdc425003105e61cd801882630e6400c412f873a0062094c39f003104861d18018821b0e9400c4109872e0062065c3a7003102ee1be8018812b120c00c408189120062035c0cb0cb5012e29c80ba80030edc000404983fe2e72004c05d001100b60c581af02ed006e2118f51005a012429a81090af2160c1e78f59003e006c010804d009600e4035863d141a11bc21785fd1a7e16bc79c8a9c80d7108c7a8802d009214d408485790b060f3c7ac801f009607e401b8c93003214e40358081012a04341df81430242107471f8ec11ce6357c6f581bf0192032c1bc837503c2065c094820c824300e4090812f04d235cc1ab8a8a825f47845004121847609a44eb410d803214e423f8120812b00e41be810d0a0611fc11d82690129043694887c0812b07544ea4081803202541be810d08fe24540818080821b040c7834095931e247c4b2835708fe35ca035c0490a6a14e4035810d0a7202544b8807f12f1025629c891503b2258a035c539009201ac04a412193ae074c57d406b8a7200b402485350af2160c2118f5102120f3c7ac801f009600e40fc8c93003204c40bc87c103ca04bc035812082f30d4c74641318a7200b402485350af2160c2118f5102120f3c7ac801f009600e40fc81d5025e278c00c8f51146e07940bc82690a8104be5288a0116ca288c545409595ba074c4e7406b86ae35ca025c1f91926006429c806b08f6179424d849f036e002c025818d03ca07fc5128a3706ae3aaa025c00b00960df4098404b8a7205ec528812f15f62d9404a804b05ee0cac545417b82f6074c4eb417b9bc20d5c0bd41b783f2006429c800b036e06e44c789650a3a261a0dcc01906fa040c76741b7831a245c4ae89710b1e0d5c2898ece834f245c0ec89708243075450040498b060f3c024402d805a3d62024cc9301f60262016c5d10a6a0b3c2f38121028a0404016804882430b3c2e885e7028a007c0fb82890589043648f81d9131d03fe459889703ca23f206fce430bca396205dc53d10a902060868eb680f7020413280910bd60bdc00680f1023a01ec7a5809f83aa04ca040c0910bd6020400c80f1023a01ec27381c8813b03c408e8091010f081c3f1408185da03c408e80910ac614dc0d9872f03d101962b18238801b14cc13c8563010216142b3800d010e0274032811d05e208c410382a70121020604091cf086210dc2164081810e0204211809d001a0194007811d01221f1438786cf01fd020613c8563010e003404e83650492128c2c28081004d02760db82f10e16021c1788279001a158c299809d0b0a14fc2908075106a0bc42a4830b00320c0423081a6813b027407082a8813b09e4006808705e2158c299809d0a92037c048849506120c2c21182f7239e10e485c8231082614fc1088121013e069c05d85a70b56271a0d3c4650ec61d4205dc42f069602ea04fc47b0a0a027a043c09104f20bc42b18231040e14dc006811d010e06cc2b481e881bf0244007907f033902fe07880910bd604742aa83130e6a1c3427380bf2402006205fc09101e204742aa85d30bd61cd438e82ed0bf6139c00780bf1e92007c01083610876069a05fc0910bd61c0c3af874f0dee0bb400781eb040605ac06f80d7017e327c19f820703460bdc88181b88407003c04881f18bd60fe20f5cd95033907a60ea818683bf01ec07881a480b706bc02d4005800a277208ec0050239076e002848a8243001409040b3800a02ca0e5c0052019026e002809a838b001423941c1800a176a0d9c005056106ae002858c80cb00140324137800a04da0d4c00523190696002909a8347001451d419d800a2c720c8c0051139063e00288f8831700144544189800a28ba0c3c0051341060e00289da82ff00144fe4177800a26ea0b9c005142505ae0028b3082af00145af414f800a2c320a6c0051365051e002890c827f00144f34139800a25da099c0051291035e00288e6814f001445c40a5800a25a204bc00511b502460028091133a03c40ea811c81230014344407b800a13d2031c005007a0d6408e40498512012202cc0d7014d005608381110e49001603180a5000a01642588099012e154c8ae8246800b01648ae813302720054048823d04f2001452a8b69160217043b44005800a024200ac13300f60a2409f8015001d04fe02c807b0e7a45748898b68802b1cfc17a8059002a298c1ee8b22827301645a985bb22ba066c814413380f61cf402c915d0c3504be29c8b4c825b11fc00c411d823a003a02dc05b081a05da08ecb2508820472092c4270031016e1118ea10cce1acc02d831c81f310fc07c411b86a6006208cc4410b9205fa08ac3550031043610f8d6e804f009c1e9801881f717e43c940f38436138205dc44709f602ea074c0e914ee) (ReplayFast.packedGroup 6 0xa044bc85cd0449028624f800480f7227c0558005082e24dc4bc800f00f614d44cd4087801e007423d84cc802b00747e484428003000400a896a80f717b408c4015800a000429c81d516010006000801500d200340b7823a802b003411d81c90003001400085391452156c01c4001801a001400a823b000214e44b589630f7214f40098095035e09142aa89668003001400087b9002500060068005002a013404a823b035e174416785390a6a179c0c087050d6a40c418c82f7051231dc16191b9028a10d40008bf513aa26d41c84015802a093c0024069800a14e44b14039801a08ec15181d5125100560ea895c801b00141688005002a00e44bc85e9004a063429e8539001a25c201cc005002a01ec01c8539017d00e600280a5002a14f404380390a72028201cc00500d2173400a853d004a021c01c847b0db21b8c372869f211e226405d8f12814b0014034801500f604d401c847b014a029a034c005002a04d40598069125d02ce00280b3002a14f40128087007211ec03d80cf125224cc444816d01761f546f240cf80d2001205fc96324b6076448a40a1800a00e423d80a08167001400a80691255029e9468012802b001429c800503aa14f404380a7000a04d403d81d1123603bc08380151bba01a44d6401580f60052053c02501e90296101808700f61912050cf7b1bca02e444b409f922a15744b1401b8036001204dc7370fbe04c43d9409781721a2a048c36502063b4a045c38b0119021e92d8005026a084a041cc9318fd01ee0ba8004808f011c76b406f871a023201acc9d19b600d4238818c80a31b84002404799c204c476e4029800a14d41c740019962001409081311c8a000406f401d800a14f400285fd0bf200a400e85e70b4e0144232812b02b50076002806f005212cc2f1801d000a14d420b84af0b5e117c0518083008e01ea041c00508ba003c25784b7082e12cc2fe85f90072006c2a48265010e020c0744087812a135c791818b1e59020e00284b70a7200e426b8083048606bc730818b1cb5020e28085af087617b47a5828505ee3a8a037c005095e105c037800e80f7486c0a9406f800a00e429a853900a601bc03d8a47130a05bc5a9407b8bda0032037cb59130e05bc5244053950e07544a04029800a12bc2598039082e14e411840258a6a001200ec0050a6a17e4028801d000a105c01280510a6a17e42fe8687237212bc25b853908ca00e411c85e30a7a04ac2c1801106d2020c16d82df005206d2028c46708d648ac029805080ab225c4a1898512621a6c4ca4053814201ba028c005009a119c2fe85f9004a01442e785d10bc6014c7ab854880a7009c348838e80a30014026846b0bce0524013805101a6028a028c005009a11ac23385e70292009c2838025245605042fe85f90d0e003c085915f04fe16b4292841705b6194c2c28d2b0bda066c0138f5f052a1a7c2f6860b0209013629e8004804b001429e800508d20084012846b009a014429a838c804b11a402980fb0b060014234805301f6013c25784b306c6119402a85e70bf217f411b82510072105c0128005096e00e4325917d019e06d202ac0050bc6056a028c05500a2009c037c58301f5018e29c8004808f117469f8026807b222c0ea88bc800b011c002803d00c605da01ec00f034a17b4037803d041a01ec0ce80d7035e3e7c29d812480f71104111406f8356011e002807a801b156c006402d99be3b540988eda800b07ac2978004801b04545504005801a003c00281eb0a7600f425b856102be0e3402381b307ca1e0c016806f059602cc05d8edc80df124c048402d8122069425b84930166022c2208e14800b00b4002806f012e0b2c002800d03be021c04f809b03d1027e0ab80be813711f48a385e9014e05ca043c087000a00340e54097800a00340e281d103b5021e01e81eb000901be043806f000a00340ef81d103d205cc0bf85e9005a07146e48188805b0014006802c810f01bc01e81e080df00140068219014a04e421e8005030e17a40ef87552382116417981da80b717a421e85c50c29001610d806f00b6001404381df012e03540a380d70aea15ca04bc14f0026053404b408780f6016c037800503be026c043814f0026068c04b4087852e03540a38087031d01be01e811d043600140ef81d900f6026a02dc05b013e047202dc13303a203c40bb4005800a01bc0bb805b047501be002806383a204ca002c21b0009016e1ac80f1023900b602381aa800b01ec0ae8063000a00b4037813700b607440c841378bd2029e0e8818680df077c05385e90e061d7c037402d838a00b41ea813e80df04dc06b814721b201ba031c06302b9055e2f4816a800b055c2f4817f03be00140ec82330d5204720aec07b0306025c0d48013014a00f40ae811c8353077c0a781a38bd21c0c35781af206202920c4c17300de04fa0aec1d3030505360f78188826f044402d40bf9b92068a04eced702423382043c06f01ad01ee007807b010e0a2404e8434810f021c0ae80f1023a02442aa81a9029a02fc09b85550be21a7c68389f4817f03c408e80910aaa0bb438581f1017e03a2043c09100f603c408e82ed010e0b9209bc1c1026e0a8c053c207029d022e04580a6836b324412388b311ea06d445e424783aa22240e4888a8487240c4599255117908c62a080bd0192)) (q (ReplayFast.packedGroup 6 0x10c41318098800b00140164029809a012401480ab01de0082024c0290092160c0214049804a00a401f81790012038c6c0803580ee0d7c7674029805203bc055402980c600a4017c02303aa2d92014c023005e00d406180af0046018c0268029015603c40fc8855003e01dc0028794806b00d40fd804181e202aa01ac023005f002c0f2802300c602ac07881d514a9006601781dd0036010c01a8179007e3b3c00c8028806b12dc0ee802f0036010c0bc802500223b72017c1dd00c60094055800901e2010c2bc857f100200142ea8d3f0ec643dc09e803502523b72010c04d0b06010c00480e31b0201dc76a8021031613da015cecd1d560c5472040098056002400882291db500ae015803f01963362015ced50242337a013c11b024a004a00cc1791d9e106c76b400982f204bc66f4005800a336c0868ece800b04240948cd8800706f4019802f0056007c05780ad0162031c01380e501c603740318025071604cc08a81fb009205240a1804b061a021414780410006001400c80088097009c0248149003a012c237404980c602ac2d38049003a21542334049805e02b4099813d02aa00bc056802701ca00cc00f802b051e010409181150359006601f8179098a0062020c4e10bfa20f4083401985ee00bc00f8095002606b40918019009201040278db28093004c00c80411b56368418a829b014901060cc806b02222af46ad902f024d006675a8df8801300246c28d311c0602446f5400980ba00247398da51aa6021c74a40098332092c14d80091b7a05ec10540098536092c0cc8403043a08241058fd3017601246d740058012001471f8d9d1baa38cc2018241033e03b414d81fc801305e404a8e3b1ba238bc0ff80708007009c06e80e5018e06f400180191cbe374c7188d491cae025424880ed049601040f981b90011006601380dd01c6039400c8d511afa3574697829b062a035c04080a48033009c0728003003e05c404980951e3a0f7c00c806100b1025609680950025024e02081710332009c07180e5037a3ad40498abd01da002432881b70cde049c75c40939c1638040848dfc81230184043c40302e20162042c0851dee3bec0c58ef2810b021477a81091de1021601f81791ddd00e606b811101d1009e01380b1006600941c5802b003e00e4043806301e601962e9811901bd00e601381190229009e0318d6b016200cc012838b004e0194177802f003e048c17680e10072026c3924039804a019407a80ab015e0b6401c81cd01f607ea01cc06505de02c401980250716018c6b5802705da3df42bc80f301ea02ac07080e7010a03ec48d80390102096404982148073000446e8039012101960588033004a0e2c0318d6b004e038407980e7015a00bc00f8065026a0c441098166826b04cc08a40f5815a03c407a888681cf02c401980250716039c013806310a904ce07880fb015503ce21b80f3004d014e08d80d6801b00340294055801a015201ec00d0079037e0068230800b037c002404b80960012049c00d0125019e033800482570034391411da2ae001208cc4170009045e0068540822b00343e44107801a2a72082d175000903ee167800481eb178c00240f18ba20012077c5cf000903ae0068a8c81d3003445f40db801a250a06bc00d0475035600688bc81a7003454340cf801a251a066c00d151502fe0068a16816f00344a240b38bca0012055c5e70009029e00689b6814b003450a4079801a2a3a039c4a10009000e00280b7014a029c6dd8129191e3d5405680b100060a3425c8dc48007001402180b7014e36ec0948c8f014a050c6c18d9b032e324c00182cf21fe36b4030804f1b4608fc0ff81b100f20a2a027c0051eaa02bc027807303f614c46b540a7814a00947e440a5800a36dc05b810d191e324c0848dbb0a6a456c08b409f80f60d92048c00d000a08ec151853914510226000888e810700044574075801a11f4074406f801a03a2021c0050a7a001429c80050112127c021891b00de337403a81a7000a0034044849b08f630ec2638f670dfa154c04f86db1ef614d4279822680eb0014006804300de3374044849f02fa08140058eaf04a609f47b88ee680df00140068089093e126c6498e450126020c09d859b097a3b9a021c089042e010c757806f1aca0334117807519ba05140a58df31b623914885829d052e18dc3298695001608fc84f4075840a0242037c2171926001466e81c70c561a5410280db0a6a2e6c1368ea5047e46e40054043800a02240218d65192608b4115809102fa002c12980750a6a07dc075803300dd010e00282170112010c29a827b04e602940a2814b1b0201dc6f98db11c8a3b4c00f802101da1aac0fb838d0c5e002c76c833103e902960028089093602440be800b03ee00cc6b5806e81230014044849b0121022600285351dca0294053808919b9029e0528029071a02c43f340a59db20014772812919ba042476985391eaa02b405880f3097e3b9a044c10d1f923b4a043c28f042210d203dc49b0009008e00280230a7202f2011c07b12d6008c11e889e80470034002899f0a7226542aa856300f625ac011898d1296021c044407b92f2008c4c6843d08fa018c34e913d1329008e34e8063132a156c03d8d67000a018c4ca855b00f60294011896a814b00140318995022a267c27387b9126e) (ReplayFast.packedGroup 6 0x1340318025000e0004002800d002600540b78002800b00040178013000e00040088005131e002c1408cc303fe28ca002c0130022001c05c81d50bd2004c00089330f6e0a0400485c719863f545198113021e08fc3af800f000a10fc27481648007000c515401580062592006c003160d002e000801e800f001c000802503aa02da003c001004a0332000c0130006006c00a8001000e018c06b800b018a01d4069400b802a001c00c80010036018c05f81e50a16002c03982f50ac6359c0ca84b71d39002e00180d7001e0314069805301020494553400780c6000c00380190002035c00d80d50222423c34b80030502035c28580790072008402d40078002006c013400180c6000400c8015000e0034062800a801b001c00080150036031448140078026006400d801d0b86001c00b8003001e28a452386010d5a1d7c37890ed07d60fbc0068a36803b006c5a9800300362c0400e847d164d0076001801b1602004c00c800f10e629542f681590502044c0878023003a03e2011c1e50b9610fc2f6845323c61b6436d84ef09e23e4435086fd03c6083c32e81bb099100761f983ef20b62c9a000c0030002006c031801d002629542e5800f02c213b45b4401d8006000400d85e9003a1a64381908f0026018c07e401d800e018c00d875f1faa004c63a8a368033005400d801d0046018c00c80131261006603187b101b6001c10b8fd50ebe1a648ed8045021e003c0f6843f0031008627680ea802b0054011801b00c6096a00ac01b0b86001c010806301b624740098931002a330c11086168043018c01080130f81009e0318013017d0086003801b05020794519806303a2029a00ec00300d2006e0ea80030036007400782a112cd007600d81d5000625aa00dc1d500fe008a00cc00705ba13aa00bc1e505f63f5411a87610b2e064a00ac0db05f624c2004c05723b500160df80168007006400e80150012001400180a908dd00560268019003a018c04c80650032007404c8063004a005400980f30386087c0b1810b017a03248ed8057022d000e03d801d000a068423780031ae10046012801b000e00445b08007019a155c15140118036001c0ea80b70022265a00dc0070036007e0128a508037001c01281d51265001e2b48007002624d40318013000e15a40ea8a52800f15b42b785c30042001c17d801b00be079400f4007800e15a40ea80ce80430764003c569004e495401085c30ada00ac0168f8903ae017c28781e70052404c2f482810e42476c3fc819701ee001a016c761193d00a617d85e9005100ae17d82810bd23dfc014c6a30d4a1ac418b82210e0500862b4802102de009e03180ea8043008403180da80430bec2b6856f0b86018c3d8801f803e404c3fc9255032e00ea00fc61f0ece3e6200dc28105f6161a002c149000900660598004801b11f4006401381f60012008c5550545002e002803d01f60754459828105f6009407f88fd046a15a447f4009800a01ec00e83cb039d001600280a1004a018c002807300f60144002807300f600440048f71003d002600280730016002421c40118026002c00280730b060064143801b001210e47b88ce08013002400280130016160c03d80f10186004406c8abe803704c41028eac803333641028eaa80230014039807b00160144208801e801700240028073002601ec07880430032006c00880a321960ae40058063004208040138cd88043001403d8073003f040c76b401b800a01cc009808d00f6014200cc009000a01cc009807b01e20a2405182c50586023475a90408027001403d800901e205140808289020a0b141618a4f208100260028073000a028425b8009028a01ec012801300a2011a009c38d071e00c4060813c801b3e847bd4009804a0014039800d0032018c00480230bd2004c3bc87030ebe032408b90d9034d004e0318169042e08f408e8365020633640a881850c663582004c063000a027c004800d00c6004c55f858300860234865809c802707ec0fc80c309f200cc42a808a801b001403d800900e6018c1b2801b0026007c05780e3022a07ec005807d06b200ac006401f800a01ec004801900e6324c03183650036004c0b48077003e00dc0fc800b00fa0d646f78e411ac2065c0ec86b88037006c09280428033001403d806300120094014802d006a006401080d7000205bc46e4021800a11ec140803f1bba025c010403f80720754593403980de03440c64019806a001423d808303aa00640108a37017e06bc0474035800a11ec044802300aa17a405c914908b61554371869f23b624d2016c029004a001423d810b005a00d40448d050222224444c88970b9a02ec05c8824806b002c01a81d5016900d60f2811f02de00e2016c1fb03f202bc00f8d46805301cc0024021948e4a3458c401991c622cc6ee88f480130284002c04d0032008400480251002018c00d8431086e001413184da804300242698066801300940318043009a00640048021008200a4064811705f601b408183651d9a3b540958179071e3b3a010c009008200a403180c902de045a004c04d004a002400d8043005a00840718d8102f200fc01a402d8032006c2b1858509be107c649908b045d002601280090086200400280630b06158c2bc8019082a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4482 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z973 18),Z5298,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u7 Z1981 7),(R Z6334 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7273,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5628 u109 109) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2245,Z6732,Z2245,Z2245⟩,⟨Z3505,(R (R Z7594 u28 28) u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),Z5045,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1571,(R Z5778 u127 127),Z1571,Z1571⟩,⟨(R u18 Z2579 18),(R Z6875 u47 47),(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3762,(R Z7795 u47 47),Z3762,Z3762⟩⟩,⟨⟨Z687,(R (R Z5170 u84 84) u109 109),Z687,Z687⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7031 u47 47),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z1089 18),(R Z5450 u117 117),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2024,Z6474,Z2024,Z2024⟩,⟨Z3341,Z7349,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z314 7),Z4922,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),Z5666,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2288 76),Z6757,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3572,Z7636,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5069 u84 84) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1637,(R Z5802 u107 107),Z1637,Z1637⟩,⟨(R u116 Z2645 116),Z6896,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3818,Z7826,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5192 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z6050,Z1829,Z1829⟩,⟨(R u121 Z2952 121),Z7100,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4614 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6566 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R (R Z7445 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),(R Z4987 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z5689 u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6812,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3647,Z7714,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z575 76),(R Z5120 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2722,(R Z6933 u80 80),Z2722,Z2722⟩,Z3861⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5250 u109 109),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u116 Z1854 116),Z6146,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3022 57),Z7158,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5508 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z6670,Z2173,Z2173⟩,⟨Z3451,(R (R Z7480 u47 47) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z364 71),(R Z5022 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5757 u107 107) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6845 u28 28) u47 47),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3713,(R Z7755 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z621,(R Z5150 u84 84),Z621,Z621⟩,⟨Z1753,(R Z5853 u117 117),Z1753,Z1753⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6993 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3883⟩,⟨⟨Z922,(R Z5278 u107 107),Z922,Z922⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6234 u80 80),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u116 Z3105 116),Z7223,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4490,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u29 29),(R Z5303 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z6406,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,Z7278,Z3317,Z3317⟩⟩,⟨⟨Z247,(R Z4906 u84 84),Z247,Z247⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5634 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2253,Z6739,Z2253,Z2253⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩,⟨⟨Z436,(R Z5052 u117 117),Z436,Z436⟩,⟨(R u93 Z1581 93),(R Z5784 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2611 u82 82),(R Z6882 u47 47),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3776,(R Z7800 u47 47),Z3776,Z3776⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5174 u84 84) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1813 u107 107),Z5994,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2939 57),(R Z7058 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5467,Z1105,Z1105⟩,⟨(R u38 Z2045 38),Z6502,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3355,(R Z7412 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5673 u107 107),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u47 47),Z6771,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3579,Z7668,Z3579,Z3579⟩⟩,⟨⟨Z509,(R Z5092 u84 84),Z509,Z509⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5807 u107 107) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2649 116),Z6909,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,(R Z7834 u47 47),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z749 71),(R Z5214 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),Z6075,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2957 121),Z7113,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4623 u109 109),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u7 Z1145 7),Z5489,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R Z7456 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z335 7),Z4995,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z5694 u117 117),Z1393,Z1393⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6821,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3656,(R Z7727 u47 47),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z586 76),(R Z5125 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1704 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,(R Z6941 u80 80),Z2740,Z2740⟩,Z3866⟩,⟨⟨(R u65 Z851 65),(R Z5254 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,(R Z6174 u80 80),Z1859,Z1859⟩,⟨(R u57 Z3032 57),Z7181,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1193,Z5610,Z1193,Z1193⟩,⟨Z2185,(R Z6690 u47 47),Z2185,Z2185⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5028 u107 107) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5762 u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6853 u47 47),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3719,(R Z7762 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z652,(R Z5155 u84 84),Z652,Z652⟩,⟨(R Z1761 u102 102),(R (R Z5859 u117 117) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2836,(R Z7000 u28 28),Z2836,Z2836⟩,(R Z3903 u84 84)⟩,⟨⟨Z935,(R (R Z5284 u107 107) u127 127),Z935,Z935⟩,⟨(R u38 Z1925 38),Z6258,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7243,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1054 93),(R (R Z5309 u117 117) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),Z6422,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R (R Z7297 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z290,(R (R Z4912 u84 84) u107 107),Z290,Z290⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5643 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2264 u12 12),(R Z6745 u47 47),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3546,Z7612,Z3546,Z3546⟩⟩,⟨⟨(R u26 Z459 26),(R Z5060 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1604 u127 127),(R (R Z5790 u107 107) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2629,Z6888,Z2629,Z2629⟩,⟨Z3783,Z7811,Z3783,Z3783⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5179 u84 84) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1817 u107 107),Z6010,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2943 57),Z7064,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4587 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u82 82),(R Z5472 u127 127),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u120 Z2064 120),(R Z6534 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3373,(R Z7418 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z322 71),(R Z4957 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1376,(R Z5678 u107 107),Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3616,(R Z7693 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z517 u12 12),(R Z5096 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5816 u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),Z6913,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3835⟩,⟨⟨Z778,(R Z5218 u117 117),Z778,Z778⟩,⟨Z1846,Z6102,Z1846,Z1846⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4634 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),Z5494,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,(R Z6618 u47 47),Z2151,Z2151⟩,⟨Z3425,(R Z7464 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z339 7),(R Z5001 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1439 76),(R Z5701 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2481,Z6832,Z2481,Z2481⟩,⟨Z3689,(R Z7742 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5130 u84 84) u109 109),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u38 Z1718 38),Z5841,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2745,Z6966,Z2745,Z2745⟩,Z3875⟩,⟨⟨(R u26 (R u18 Z875 18) 26),(R Z5269 u109 109),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u116 Z1864 116),(R Z6194 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z3048 121),(R Z7195 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4318⟩⟩,⟨⟨⟨Z164,Z4687,Z164,Z164⟩,⟨(R Z1207 u56 56),Z5615,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,Z6714,Z2198,Z2198⟩,⟨Z3472,Z7583,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5032 u109 109) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1541 126),(R (R Z5767 u109 109) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),(R Z6860 u47 47),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩,⟨⟨Z663,(R (R Z5159 u84 84) u107 107),Z663,Z663⟩,⟨Z1765,(R Z5868 u127 127),Z1765,Z1765⟩,⟨(R Z2848 u56 56),Z7011,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3935⟩,⟨⟨Z943,(R (R Z5288 u109 109) u117 117),Z943,Z943⟩,⟨(R u38 Z1931 38),(R Z6302 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z7250 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4555 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1077 18),(R Z5439 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u71 Z2019 71),(R Z6438 u47 47),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,(R Z7303 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z297 u102 102),(R Z4916 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1355,(R Z5652 u127 127),Z1355,Z1355⟩,⟨(R u76 Z2283 76),Z6751,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3564,Z7617,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5065 u84 84) u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5796 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),Z6892,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3803,(R Z7820 u47 47),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z713 7),(R Z5185 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u57 Z2947 57),(R Z7075 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4598 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u82 82),(R (R Z5477 u107 107) u117 117),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R Z2078 u102 102),(R Z6550 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3382,(R Z7436 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),Z4964,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1381,(R (R Z5683 u109 109) u117 117),Z1381,Z1381⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6789 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3627,Z7707,Z3627,Z3627⟩⟩,⟨⟨(R u76 Z522 76),(R Z5115 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1689 65),(R (R Z5822 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6925,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3854⟩,⟨⟨(R Z783 u12 12),(R Z5243 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1850 116),(R Z6130 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3018,(R Z7149 u47 47),Z3018,Z3018⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4646 u109 109) u127 127),Z88,Z88⟩,⟨(R u71 Z1167 71),Z5501,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6642 u47 47),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3441,(R Z7470 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z343 7),(R Z5017 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1481 93),(R (R Z5753 u107 107) u109 109),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2501 u128 128),(R Z6840 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3707,(R Z7749 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5136 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u38 Z1729 38),(R Z5846 u127 127),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u62 Z2781 62),Z6983,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R Z5273 u117 117),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u38 Z1874 38),Z6214,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7216,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5621 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2212 u47 47),Z6724,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3495,(R Z7590 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z404 1),Z5040,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1559,(R Z5773 u127 127),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7779 u47 47),Z3741,Z3741⟩⟩,⟨⟨Z683,(R (R (R Z5164 u84 84) u107 107) u127 127),Z683,Z683⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7022,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3967⟩,⟨⟨(R Z967 u84 84),Z5293,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1943 38),(R Z6318 u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4466 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4483 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,(R Z5299 u117 117),Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R Z6338 u47 47) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3233 u64 64),Z7274,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5630 u109 109),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2247,(R Z6733 u80 80),Z2247,Z2247⟩,⟨Z3506,(R Z7596 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z428 65),(R Z5046 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1572,(R Z5779 u117 117),Z1572,Z1572⟩,⟨(R (R Z2581 u52 52) u58 58),Z6877,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3763,Z7797,Z3763,Z3763⟩⟩,⟨⟨Z695,(R (R (R Z5171 u84 84) u109 109) u127 127),Z695,Z695⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7048,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4567,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,(R Z5453 u127 127),Z1092,Z1092⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨Z3351,Z7378,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z315 7),(R Z4929 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R Z5668 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2289 u107 107),Z6759,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3574,Z7639,Z3574,Z3574⟩⟩,⟨⟨(R Z491 u90 90),(R Z5071 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1643,(R (R Z5803 u107 107) u117 117),Z1643,Z1643⟩,⟨(R u116 Z2646 116),Z6897,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3820,(R Z7827 u47 47),Z3820,Z3820⟩⟩,⟨⟨(R u71 Z745 71),Z5210,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R Z6062 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2953 121),Z7102,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4617 u107 107) u127 127),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u7 Z1139 7),(R Z5486 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),Z6582,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R (R Z7446 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),Z4989,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨Z2454,Z6813,Z2454,Z2454⟩,⟨Z3649,(R Z7715 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z580 76),(R Z5121 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2731,(R (R Z6936 u28 28) u80 80),Z2731,Z2731⟩,Z3862⟩,⟨⟨(R u1 Z823 1),Z5251,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1855,Z6150,Z1855,Z1855⟩,⟨(R u57 Z3029 57),Z7163,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5588,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6674,Z2177,Z2177⟩,⟨Z3452,(R (R Z7483 u47 47) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z366 71),(R Z5023 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5759 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2507,(R Z6847 u28 28),Z2507,Z2507⟩,⟨Z3715,(R Z7758 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z628 93),(R Z5151 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1758,Z5855,Z1758,Z1758⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6995 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3884⟩,⟨⟨Z924,(R Z5279 u107 107),Z924,Z924⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6242,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u116 Z3106 116),(R Z7224 u47 47),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4494,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5305,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6410 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z7283,Z3318,Z3318⟩⟩,⟨⟨(R u38 Z267 38),(R Z4908 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u121 Z1276 121),Z5638,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6740,Z2254,Z2254⟩,⟨Z3524,Z7607,Z3524,Z3524⟩⟩,⟨⟨Z440,(R (R Z5053 u117 117) u127 127),Z440,Z440⟩,⟨(R u93 Z1582 93),(R (R Z5785 u117 117) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,⟨Z3778,Z7802,Z3778,Z3778⟩⟩,⟨⟨(R Z701 u80 80),(R Z5176 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨(R u57 Z2940 57),Z7060,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4583,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5468,Z1116,Z1116⟩,⟨(R Z2055 u56 56),Z6506,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3357,(R (R Z7413 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z319 71),(R Z4936 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5674 u107 107),Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u47 47),Z6774,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3611,(R Z7689 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z512,(R (R Z5093 u84 84) u107 107),Z512,Z512⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5810 u107 107) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2658,Z6910,Z2658,Z2658⟩,⟨Z3825,(R Z7837 u47 47),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z751 71),Z5215,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1842 u52 52),Z6082,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2961 121),Z7121,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4627 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z5490 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6606,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3418,(R (R Z7458 u47 47) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z336 7),Z4997,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),Z5696,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6824,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3658,Z7729,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5126 u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1706,(R (R Z5837 u109 109) u127 127),Z1706,Z1706⟩,⟨Z2741,(R Z6942 u80 80),Z2741,Z2741⟩,Z3868⟩,⟨⟨(R u65 Z853 65),Z5256,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z6182,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3033 57),Z7183,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z141,Z4674,Z141,Z141⟩,⟨Z1203,Z5611,Z1203,Z1203⟩,⟨Z2186,Z6698,Z2186,Z2186⟩,⟨Z3469,Z7580,Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z5029 u109 109),Z387,Z387⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5763 u109 109),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2516 57),Z6856,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3722,(R (R Z7763 u28 28) u47 47),Z3722,Z3722⟩⟩,⟨⟨Z653,(R (R Z5156 u84 84) u127 127),Z653,Z653⟩,⟨Z1762,(R Z5862 u127 127),Z1762,Z1762⟩,⟨Z2840,Z7002,Z2840,Z2840⟩,Z3915⟩,⟨⟨Z938,(R Z5285 u109 109),Z938,Z938⟩,⟨(R u38 Z1927 38),Z6262,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7244,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4510 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1060 93),(R Z5312 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),Z6426,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3324,(R Z7299 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z294,(R (R Z4913 u84 84) u109 109),Z294,Z294⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5645,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2279,Z6747,Z2279,Z2279⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩,⟨⟨(R u26 Z460 26),(R Z5061 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1606,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1606,Z1606⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,⟨Z3787,(R Z7812 u47 47),Z3787,Z3787⟩⟩,⟨⟨Z705,(R Z5181 u84 84),Z705,Z705⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u57 Z2944 57),(R Z7069 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4591 u107 107) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u82 82),(R (R Z5473 u107 107) u109 109),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u120 Z2073 120),(R Z6538 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3375,(R Z7419 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1377,(R (R Z5679 u107 107) u127 127),Z1377,Z1377⟩,⟨(R u126 Z2393 126),(R Z6785 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3618,(R Z7696 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z518 u12 12),(R Z5097 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5817 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2695 116),Z6919,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3837⟩,⟨⟨(R Z779 u12 12),Z5220,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1847 116),(R Z6110 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7145,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4635 u109 109) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R Z5495 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6626,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3427,(R (R Z7465 u47 47) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z340 7),(R Z5012 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5703 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2482,Z6833,Z2482,Z2482⟩,⟨Z3690,(R Z7743 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5131 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u38 Z1723 38),(R Z5842 u127 127),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2772,Z6967,Z2772,Z2772⟩,Z3876⟩,⟨⟨(R u18 Z877 18),Z5270,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1866,Z6198,Z1866,Z1866⟩,⟨(R u121 Z3059 121),(R Z7197 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4689 u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 Z1212 120),(R Z5616 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z6715,Z2204,Z2204⟩,⟨Z3475,Z7584,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z396 1),(R Z5034 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1542 126),Z5768,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2524 57),Z6862,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3737,Z7772,Z3737,Z3737⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5160 u84 84) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1766,(R (R Z5871 u117 117) u127 127),Z1766,Z1766⟩,⟨(R Z2849 u56 56),Z7012,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3939 u107 107)⟩,⟨⟨Z958,(R Z5290 u109 109),Z958,Z958⟩,⟨(R u38 Z1936 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 Z3204 126),(R Z7252 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4558 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,(R Z5445 u107 107),Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6446,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4917 u84 84) u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1358,(R Z5663 u107 107),Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z6753,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3566,Z7623,Z3566,Z3566⟩⟩,⟨⟨Z473,(R Z5066 u84 84),Z473,Z473⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5798 u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2642 116),Z6893,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3805,Z7822,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5186 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z6034,Z1823,Z1823⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7077 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4602 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5479 u107 107),Z1129,Z1129⟩,⟨Z2083,(R Z6551 u28 28),Z2083,Z2083⟩,⟨Z3384,(R Z7437 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),(R Z4965 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,(R Z5685 u109 109),Z1386,Z1386⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6808 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3642,Z7708,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z525 76),(R Z5117 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1692 65),(R Z5823 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6926,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3858⟩,⟨⟨(R Z784 u12 12),Z5245,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1851,Z6134,Z1851,Z1851⟩,⟨(R u57 Z3019 57),Z7153,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4647 u109 109) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5502 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6650,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3443,(R (R Z7471 u47 47) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z344 7),Z5019,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1484 93),(R Z5754 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6841 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3708,(R Z7750 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5137 u84 84) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1732,(R Z5848 u117 117),Z1732,Z1732⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6985,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3880⟩,⟨⟨(R u26 (R u18 Z884 18) 26),Z5275,(R u26 (R u18 Z884 18) 26),(R u26 (R u18 Z884 18) 26)⟩,⟨(R u38 Z1876 38),Z6218,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7217 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5623 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R Z5041 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z5774,Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R Z6866 u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,Z7787,Z3756,Z3756⟩⟩,⟨⟨Z684,(R (R Z5165 u84 84) u109 109),Z684,Z684⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7024 u47 47),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z3971 u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z5294 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6322 u80 80),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u126 Z3208 126),Z7266,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4486,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z982 18),Z5301,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u7 Z1987 7),(R Z6346 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7275 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5631 u109 109) u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2248,Z6735,Z2248,Z2248⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),Z5049,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u29 29),Z5781,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2589 116),(R Z6878 u47 47),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3764,Z7798,Z3764,Z3764⟩⟩,⟨⟨Z696,(R Z5172 u84 84),Z696,Z696⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨(R (R u120 Z2928 120) u128 128),Z7049,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1095 18),(R Z5464 u107 107),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u38 Z2031 38),Z6490,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3352,Z7382,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,Z5670,Z1369,Z1369⟩,⟨Z2313,(R Z6761 u47 47),Z2313,Z2313⟩,⟨Z3575,(R Z7647 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z493,(R (R Z5072 u84 84) u127 127),Z493,Z493⟩,⟨(R Z1654 u128 128),(R Z5805 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2647 116),(R Z6898 u47 47),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3821,Z7829,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z746 71),Z5212,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z6070,Z1833,Z1833⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4141 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4618 u107 107) u127 127),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u7 Z1141 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z6586,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3413,(R (R Z7448 u28 28) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z333 71),Z4992,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1391,(R Z5692 u127 127),Z1391,Z1391⟩,⟨Z2472,Z6814,Z2472,Z2472⟩,⟨Z3651,Z7717,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z581 76),(R Z5122 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1701 65),(R Z5830 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z6938 u80 80),Z2735,Z2735⟩,Z3863⟩,⟨⟨(R u1 Z827 1),Z5252,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1857,Z6154,Z1857,Z1857⟩,⟨(R u57 Z3030 57),(R Z7164 u47 47),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5592,Z1182,Z1182⟩,⟨Z2180,(R Z6678 u47 47),Z2180,Z2180⟩,⟨Z3454,(R Z7485 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5025 u107 107) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5760 u107 107) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2509 57),Z6848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7759 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z631 93),(R Z5152 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1759 u102 102),(R Z5856 u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3885⟩,⟨⟨Z926,(R (R Z5281 u107 107) u117 117),Z926,Z926⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6246,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u116 Z3117 116),Z7240,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4498 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u29 29),(R Z5306 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2007 71),(R Z6411 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7287 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z268,(R Z4909 u84 84),Z268,Z268⟩,⟨(R u121 Z1277 121),(R Z5639 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6741,Z2256,Z2256⟩,⟨Z3525,Z7608,Z3525,Z3525⟩⟩,⟨⟨(R u26 Z446 26),(R Z5056 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u93 Z1590 93),(R Z5788 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2625,Z6885,Z2625,Z2625⟩,⟨Z3780,Z7808,Z3780,Z3780⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5177 u84 84) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1815 u107 107),Z6002,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2941 57),Z7061,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4584,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R Z5469 u117 117),Z1118,Z1118⟩,⟨Z2061,Z6518,Z2061,Z2061⟩,⟨Z3359,(R Z7415 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z320 71),Z4954,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R Z5675 u107 107),Z1374,Z1374⟩,⟨(R Z2320 u46 46),(R Z6780 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5094 u84 84) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5812 u107 107) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩,⟨Z3830,(R Z7843 u47 47),Z3830,Z3830⟩⟩,⟨⟨Z762,Z5216,Z762,Z762⟩,⟨(R Z1844 u52 52),Z6086,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2962 121),Z7123,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4630 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z5492,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,⟨Z3422,(R Z7461 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z337 7),(R Z4998 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z5697 u127 127),Z1427,Z1427⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6829 u28 28),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3675,(R Z7733 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z588 76),(R Z5128 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨Z2743,(R Z6961 u28 28),Z2743,Z2743⟩,Z3873⟩,⟨⟨(R Z859 u82 82),(R Z5257 u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u116 Z1861 116),Z6186,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3034 57),(R Z7185 u47 47),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4679 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1205 u56 56),Z5612,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2187,(R Z6706 u47 47),Z2187,Z2187⟩,⟨Z3470,Z7581,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R Z5030 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5764 u109 109) u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2518 57),Z6858,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,(R (R Z7767 u28 28) u47 47),Z3729,Z3729⟩⟩,⟨⟨Z654,(R (R (R Z5157 u84 84) u107 107) u109 109),Z654,Z654⟩,⟨(R Z1763 u102 102),(R Z5864 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2842,Z7005,Z2842,Z2842⟩,Z3923⟩,⟨⟨Z940,(R Z5286 u109 109),Z940,Z940⟩,⟨(R u38 Z1928 38),Z6278,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7247,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4511 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),Z5436,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z6430,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3325,(R Z7300 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z295 u102 102),(R Z4914 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5648 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,Z6748,Z2280,Z2280⟩,⟨Z3550,Z7614,Z3550,Z3550⟩⟩,⟨⟨(R Z462 u12 12),(R Z5063 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1614,(R (R Z5794 u107 107) u109 109),Z1614,Z1614⟩,⟨(R Z2634 u52 52),Z6890,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,Z7818,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5182 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R Z6018 u47 47),Z1819,Z1819⟩,⟨(R u57 Z2945 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4594 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z5474 u107 107),Z1126,Z1126⟩,⟨Z2074,(R Z6542 u28 28),Z2074,Z2074⟩,⟨Z3376,(R (R Z7420 u47 47) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z325 71),Z4961,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1378,(R Z5680 u109 109),Z1378,Z1378⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6786 u80 80),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3619,Z7698,Z3619,Z3619⟩⟩,⟨⟨Z519,(R (R Z5098 u84 84) u117 117),Z519,Z519⟩,⟨(R u1 Z1672 1),(R (R Z5819 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3839⟩,⟨⟨(R Z780 u12 12),(R Z5239 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7146,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4642 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z5498 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6634,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3428,(R Z7468 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z341 7),(R Z5013 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1475 93),(R (R Z5704 u117 117) u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2485,Z6834,Z2485,Z2485⟩,⟨Z3691,(R Z7744 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5132 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u38 Z1724 38),(R Z5843 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 Z2777 62),Z6975,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z5271,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7198 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4330⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4690 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u120 Z1217 120),(R Z5618 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2209,(R Z6716 u80 80),Z2209,Z2209⟩,⟨Z3488,(R Z7588 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R Z5770 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6863,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,Z7777,Z3738,Z3738⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1767,(R Z5915 u28 28),Z1767,Z1767⟩,⟨(R Z2850 u56 56),Z7017,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3947⟩,⟨⟨(R Z964 u84 84),(R (R Z5291 u109 109) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1937 38),(R (R Z6311 u28 28) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3205 126),(R (R Z7254 u28 28) u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4559 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1082 18),Z5447,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u71 Z2022 71),(R Z6454 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R Z4919 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1361,(R Z5664 u109 109),Z1361,Z1361⟩,⟨(R u76 Z2286 76),(R Z6754 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3569,(R Z7627 u47 47),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z477 76),(R Z5067 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z6894,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3806,Z7823,Z3806,Z3806⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5188 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,Z6038,Z1825,Z1825⟩,⟨(R u121 Z2949 121),(R Z7078 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4606 u107 107) u117 117),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u7 Z1132 7),(R Z5481 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z6554 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R Z7439 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),Z4985,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,Z5687,Z1387,Z1387⟩,⟨(R (R Z2451 u109 109) u127 127),Z6810,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3644,(R Z7709 u47 47),Z3644,Z3644⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5118 u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1694 65),(R (R Z5824 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6927,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3859⟩,⟨⟨Z811,Z5248,Z811,Z811⟩,⟨(R u116 Z1852 116),Z6138,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3020 57),Z7154,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5504 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2167,Z6654,Z2167,Z2167⟩,⟨Z3445,(R Z7473 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z361 71),(R Z5020 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1487 93),(R Z5755 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6843 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3710,(R (R Z7751 u28 28) u47 47),Z3710,Z3710⟩⟩,⟨⟨Z599,(R (R Z5148 u84 84) u107 107),Z599,Z599⟩,⟨Z1746,(R (R Z5849 u117 117) u127 127),Z1746,Z1746⟩,⟨(R u62 Z2790 62),Z6987,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R u18 Z887 18),(R Z5276 u127 127),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u38 Z1879 38),(R Z6222 u47 47),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7220,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5624 u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2243,Z6727,Z2243,Z2243⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),Z5042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1562,(R Z5775 u117 117),Z1562,Z1562⟩,⟨Z2560,Z6868,Z2560,Z2560⟩,⟨Z3759,(R Z7788 u47 47),Z3759,Z3759⟩⟩,⟨⟨Z685,(R (R Z5166 u84 84) u109 109),Z685,Z685⟩,⟨Z1773,Z5966,Z1773,Z1773⟩,⟨(R u120 Z2914 120),Z7027,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4050 u84 84)⟩,⟨⟨Z969,Z5296,Z969,Z969⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6326 u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3209 126),Z7267,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4487,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z5302 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6402,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7277,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1250 57),Z5632,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,(R Z6738 u28 28),Z2250,Z2250⟩,⟨Z3519,(R Z7602 u47 47),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R Z5050 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1580 93),(R Z5782 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2598 116),Z6880,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3775,Z7799,Z3775,Z3775⟩⟩,⟨⟨(R Z699 u80 80),(R Z5173 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1791,(R Z5990 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2938 57),Z7055,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4575 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R Z5465 u109 109),Z1104,Z1104⟩,⟨(R u38 Z2041 38),(R Z6494 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3353,(R Z7392 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R Z5671 u127 127),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6764 u80 80),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3577,Z7660,Z3577,Z3577⟩⟩,⟨⟨Z506,(R Z5090 u84 84),Z506,Z506⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5806 u107 107) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2648 116),Z6900,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,(R Z7831 u47 47),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z748 71),(R Z5213 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,Z6074,Z1836,Z1836⟩,⟨(R u121 Z2956 121),(R Z7104 u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4619 u107 107) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),Z5488,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6598,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7454 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z334,(R Z4993 u107 107),Z334,Z334⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6815 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3653,Z7723,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5123 u84 84) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1703 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2738,(R Z6939 u80 80),Z2738,Z2738⟩,Z3864⟩,⟨⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1858 116),Z6166,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3031 57),(R Z7167 u47 47),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4667,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1187,(R Z5594 u117 117),Z1187,Z1187⟩,⟨Z2183,Z6686,Z2183,Z2183⟩,⟨Z3456,(R Z7568 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z370 71),(R Z5027 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5761 u109 109),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2512 57),Z6851,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R (R Z7760 u28 28) u47 47),Z3718,Z3718⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5153 u84 84) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1760 u102 102),(R Z5858 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2825,(R Z6997 u28 28),Z2825,Z2825⟩,Z3886⟩,⟨⟨Z932,(R Z5283 u107 107),Z932,Z932⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6254 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z3120 u128 128),Z7241,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4500 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1051 93),(R Z5308 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),Z6418,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7294 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z287,(R Z4911 u84 84),Z287,Z287⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5642 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2259,Z6743,Z2259,Z2259⟩,⟨Z3545,(R Z7609 u47 47),Z3545,Z3545⟩⟩,⟨⟨(R u26 Z450 26),(R Z5058 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1591 93),(R (R Z5789 u107 107) u109 109),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,(R Z6886 u80 80),Z2626,Z2626⟩,⟨Z3782,(R Z7809 u47 47),Z3782,Z3782⟩⟩,⟨⟨Z703,(R Z5178 u84 84),Z703,Z703⟩,⟨(R Z1816 u107 107),Z6006,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2942 57),Z7063,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u82 82),Z5471,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u120 Z2062 120),(R Z6522 u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3372,(R Z7416 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z321 71),Z4956,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R (R Z5676 u107 107) u117 117),Z1375,Z1375⟩,⟨(R u126 Z2386 126),(R Z6782 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3615,(R Z7692 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z515 u12 12),(R Z5095 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6912,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3833,Z7845,Z3833,Z3833⟩⟩,⟨⟨Z774,Z5217,Z774,Z774⟩,⟨Z1845,Z6098,Z1845,Z1845⟩,⟨(R u121 Z2963 121),Z7124,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4631 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R Z5493 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2140,Z6614,Z2140,Z2140⟩,⟨Z3424,(R Z7463 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z338 7),Z5000,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1430 76),Z5700,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6831,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3677,(R Z7741 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5129 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u38 Z1713 38),(R Z5839 u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2744,Z6964,Z2744,Z2744⟩,Z3874⟩,⟨⟨(R u26 (R u18 Z866 18) 26),(R Z5268 u107 107),(R u26 (R u18 Z866 18) 26),(R u26 (R u18 Z866 18) 26)⟩,⟨(R u116 Z1863 116),Z6190,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z3046 121),(R Z7189 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4247⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4686,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1206 u56 56),(R Z5613 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,Z6713,Z2188,Z2188⟩,⟨Z3471,Z7582,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R Z5031 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5766 u109 109),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2521 57),Z6859,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩,⟨⟨Z657,(R (R Z5158 u84 84) u107 107),Z657,Z657⟩,⟨(R Z1764 u102 102),(R (R Z5865 u117 117) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2843,Z7009,Z2843,Z2843⟩,Z3927⟩,⟨⟨Z942,(R Z5287 u109 109),Z942,Z942⟩,⟨(R u38 Z1930 38),(R Z6298 u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 Z3181 62),(R Z7249 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4554 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z6434,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R Z7302 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z296 u102 102),(R Z4915 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,(R (R Z5649 u117 117) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2281 76),(R Z6749 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3563,(R Z7615 u47 47),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5064 u84 84) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5795 u107 107) u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6891 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,Z7819,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5183 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z6026,Z1820,Z1820⟩,⟨(R u57 Z2946 57),(R Z7074 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4595 u107 107),Z35,Z35⟩,⟨(R Z1127 u82 82),(R Z5475 u107 107),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u120 Z2076 120),(R Z6546 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3378,(R Z7427 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R Z4962 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1379,(R Z5681 u109 109),Z1379,Z1379⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6788 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5101 u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1680,(R Z5821 u109 109),Z1680,Z1680⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6924,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3840⟩,⟨⟨(R Z781 u12 12),Z5241,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1849,Z6122,Z1849,Z1849⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7147,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4169 u84 84)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4643 u109 109),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u71 Z1165 71),(R Z5499 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),Z6638,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3430,(R Z7469 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z342 7),Z5014,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1476 93),(R Z5707 u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2491,Z6835,Z2491,Z2491⟩,⟨Z3696,(R (R Z7745 u28 28) u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5134 u84 84) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1726,Z5845,Z1726,Z1726⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6982 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3878⟩,⟨⟨(R u26 (R u18 Z881 18) 26),Z5272,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u38 Z1873 38),Z6206,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3071,(R (R Z7199 u47 47) u80 80),Z3071,Z3071⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4691 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,(R Z5619 u107 107),Z1222,Z1222⟩,⟨(R Z2210 u47 47),Z6723,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3489,(R Z7589 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z402 1),(R Z5038 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,Z7778,Z3739,Z3739⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5163 u84 84) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1768,Z5954,Z1768,Z1768⟩,⟨(R (R Z2877 u117 117) u127 127),Z7018,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3955⟩,⟨⟨(R Z966 u84 84),Z5292,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1940 38),(R Z6314 u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u126 Z3206 126),(R Z7262 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4562,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1088 18),Z5448,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u71 Z2023 71),Z6466,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3339,(R Z7329 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4920 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),Z5665,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2287 76),Z6756,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3570,Z7629,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z479 76),(R Z5068 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1633,(R (R Z5801 u107 107) u127 127),Z1633,Z1633⟩,⟨(R u116 Z2644 116),Z6895,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3808,(R Z7824 u47 47),Z3808,Z3808⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R Z6042 u80 80),Z1827,Z1827⟩,⟨(R u121 Z2951 121),(R Z7097 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4607 u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5482 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R (R Z6558 u28 28) u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7440 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),Z4986,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z5688,Z1388,Z1388⟩,⟨(R (R Z2452 u107 107) u127 127),Z6811,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5119 u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1695 65),(R Z5826 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6928,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3860⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5249 u107 107),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1853,Z6142,Z1853,Z1853⟩,⟨(R u57 Z3021 57),(R Z7155 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5505 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2169,(R Z6662 u47 47),Z2169,Z2169⟩,⟨Z3446,(R Z7479 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5021 u107 107) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1490 93),(R Z5756 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6844 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3712,(R Z7754 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5149 u84 84) u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1752,(R Z5852 u127 127),Z1752,Z1752⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6988,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3882⟩,⟨⟨Z919,(R (R Z5277 u107 107) u109 109),Z919,Z919⟩,⟨Z1883,Z6230,Z1883,Z1883⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7222,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4714 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5626 u109 109),Z1235,Z1235⟩,⟨Z2244,Z6731,Z2244,Z2244⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z424 65),(R Z5043 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,Z5777,Z1563,Z1563⟩,⟨(R u18 Z2567 18),Z6874,(R u18 Z2567 18),(R u18 Z2567 18)⟩,⟨Z3760,(R Z7791 u47 47),Z3760,Z3760⟩⟩,⟨⟨Z686,(R (R (R Z5168 u84 84) u109 109) u117 117),Z686,Z686⟩,⟨Z1779,(R Z5970 u80 80),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7028 u47 47),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z4054⟩,⟨⟨(R u18 Z971 18),(R Z5297 u127 127),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1977,(R Z6330 u80 80),Z1977,Z1977⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7268,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4478 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
