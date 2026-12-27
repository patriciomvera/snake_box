import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36654 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035922479140667403) (lf 7305793455477668479024) (lf 155653)) (node (lf 1035927981061849222) (lf 8043699245025388494892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 1008926169741606998) (lf 5167947789) (lf 5167947789)) (node (lf 958565) (lf 104465953177608) (lf 958565) (lf 958565))) (node (node (lf 1400971) (lf 136348770959418) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1117004865827602484) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1130493675819008012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 8191102043237306908684) (lf 3547567) (lf 3547567))) (node (node (lf 3556941829) (lf 1035953265466703883) (lf 3556941829) (lf 3556941829)) (node (lf 136352328261814) (lf 8486511180285328752694) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668568) (lf 1130525563401519142) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506491) (lf 8191327227616722354196) (lf 3506491) (lf 3506491))) (node (node (lf 1302679) (lf 9150503880653881835548) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 981890277923536960) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 747678904554258440) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 7010510435711887654948) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204359) (lf 5771788299) (lf 909834889216999492) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 8412724198492798189612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 1071964470836232200) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980976582794) (lf 9328836680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 125351439925300) (lf 4362477585) (lf 4362477585)) (node (lf 52233044189259) (lf 138001058529300) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 891813890684928012) (lf 3326231) (lf 3326231))) (node (node (lf 5972877321) (lf 9150359765465805717532) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244535) (lf 5771952186) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382426148) (lf 1130525564072607792) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293511) (lf 6494001593950499291158) (lf 3293511) (lf 3293511))) (node (node (lf 105563720745104) (lf 9150611967044938924060) (lf 105563720745104) (lf 105563720745104)) (node (lf 15369543813) (lf 9150620994035402981440) (lf 15369543813) (lf 15369543813)) (node (lf 7315742765) (lf 891795194289242120) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 891813892295540772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 864791188308672519) (lf 130857454469230) (lf 2483134469)) (node (lf 11068532859376786292748) (lf 100062672109620) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 794701) (lf 1117019159479009382) (lf 794701) (lf 794701)) (node (lf 1153058409375531192) (lf 6051198665889813790732) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1695919) (lf 981896878281670732) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 864791189785149494) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 1130534358420930582) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522845) (lf 6272568606372032331796) (lf 3522845) (lf 3522845))) (node (node (lf 120407194837147) (lf 8264961085922410414108) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 126450683002938) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 127555698081814) (lf 3490139) (lf 3490139))) (node (node (lf 12013838499) (lf 819749694074175532) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 1026940568519524424) (lf 4899528773) (lf 4899528773)) (node (lf 7449960551) (lf 855774093314916360) (lf 7449960551) (lf 7449960551)) (node (lf 85765396856843) (lf 855785095410728998) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 581639) (lf 112159514787898) (lf 1071984267951456326) (lf 581639)) (node (lf 8707655931444491223180) (lf 105560230330420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352149) (lf 138000118136840) (lf 14564352149) (lf 14564352149)) (node (lf 210014640652350) (lf 828744804203675660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3422773267) (lf 136348502523990) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 8043699250522946633782) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 1130496975964553252) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))) (node (node (lf 10537361557) (lf 864776897476165660) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 136347495776314) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 138004683096174) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408231) (lf 828752501724708890) (lf 3408231) (lf 3408231))) (node (node (lf 125905692565667) (lf 94565114003500) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 112157300277324) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 127554489204744) (lf 811091) (lf 811091)) (node (lf 1116978478823964700) (lf 828759099868315690) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 8191246178216592326704) (lf 155659)) (node (lf 2617548809) (lf 918828889097732140) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871693) (lf 1117012562409111638) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 118759604551688) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 105558888153099) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 126450683002932) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 1130507969470382092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 138001058709546) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 1071984264596013076) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 1035913683047989276) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 105560230510656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 882786895388639240) (lf 59930564976683) (lf 59930564976683)) (node (lf 3252619) (lf 828755800930730020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 123154631229492) (lf 1071964475802632260) (lf 1335435)) (node (lf 95669055742090) (lf 1026915280154820652) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 127556636950536) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187975) (lf 123154362794056) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 136347495776308) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 1130525562193559572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 1071957875780075532) (lf 3490073) (lf 3490073))) (node (node (lf 1261056275651919880) (lf 85767678754844) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228341807) (lf 126450682888250) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425541) (lf 138001461477438) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244363) (lf 6494019608349008805910) (lf 3244363) (lf 3244363))) (node (node (lf 123158188507280) (lf 819749693805723692) (lf 123158188507280) (lf 123158188507280)) (node (lf 56629748359235) (lf 1008918473160097864) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693645) (lf 738675003700232200) (lf 7315693645) (lf 7315693645)) (node (lf 3539325) (lf 1071957877390688292) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630814725) (lf 100064886964278) (lf 1044943978355015748) (lf 4630814725)) (node (lf 97318390292621) (lf 5771837492) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644405983100600336) (lf 137999850315814) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595))) (node (node (lf 3288473613) (lf 112159515033676) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 8486367065097252634678) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 1130496975293464602) (lf 6510321741) (lf 6510321741)) (node (lf 3375401) (lf 7453160227091591118868) (lf 3375401) (lf 3375401))) (node (node (lf 981871590655615114) (lf 918820090991296540) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028272) (lf 1026940568519524410) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 1130534361507938372) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163))) (node (node (lf 15235080355) (lf 819749695953223724) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 1026943867054456904) (lf 4899528713) (lf 4899528713)) (node (lf 16040706222) (lf 972867685371379720) (lf 16040706222) (lf 16040706222)) (node (lf 85771235573788) (lf 972878685722574886) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 73733) (lf 119855827861562) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 119852807815220) (lf 1433647) (lf 1433647)) (node (lf 14497235092) (lf 138001863180296) (lf 14497235092) (lf 14497235092)) (node (lf 17248821441) (lf 6125012663782550487052) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 981884780365398070) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373598) (lf 1130511269615927332) (lf 123160269373598) (lf 123160269373598)) (node (lf 3424565) (lf 7969786154746709934100) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 981870486714122268) (lf 10537312397) (lf 10537312397)) (node (lf 9445602264933595545776) (lf 1008911876090298432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 747674506507681800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 7453250302382673575962) (lf 3391851) (lf 3391851))) (node (node (lf 1026915284114751620) (lf 8043645201829859950636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 8486484170782192386124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 891806189405683720) (lf 2056439) (lf 2056439)) (node (lf 94561892663307) (lf 909828291207708714) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 548899) (lf 105557411659787) (lf 1071984266475061296) (lf 548899)) (node (lf 162730271342600) (lf 1026915279752052780) (lf 162730271342600) (lf 162730271342600)) (node (lf 129756131049612) (lf 1117015860944044118) (lf 129756131049612) (lf 129756131049612)) (node (lf 974935) (lf 891817184522125320) (lf 974935) (lf 974935))) (node (node (lf 112711552868493) (lf 1035933474257109003) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1026940568519524404) (lf 16040583343) (lf 16040583343)) (node (lf 8120901719) (lf 1130525561656688652) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 774704902646890524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 105558888153146) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 1130525563669954602) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 8191048005539336503318) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 8412697168098940895260) (lf 14966841503) (lf 14966841503)) (node (lf 11953832472922519257092) (lf 8486484164185122619456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355938164705535475786) (lf 127553281097736) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3449251) (lf 1044928583044513828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 7113965575) (lf 127556637884486) (lf 1597603)) (node (lf 26941055131685) (lf 864791188308672564) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185305) (lf 999917870841004040) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302667) (lf 126450682888203) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 100061329965110) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287955624935450) (lf 1130494776001740822) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277083) (lf 7969903243938975268876) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 1035913683047710748) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 1008918473160097850) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307766132901) (lf 138003608961118) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342673) (lf 7305703369191469744150) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1117004865827602504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 891797393312530440) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 1044953871812329508) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 1035927976698888203) (lf 1044957172494745668) (lf 11074183301)) (node (lf 130303739125901) (lf 136347495383092) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 138003608412254) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 7453151215494289850380) (lf 2105533) (lf 2105533))) (node (node (lf 401425) (lf 123154362794070) (lf 401425) (lf 401425)) (node (lf 34638307680279) (lf 100061330079798) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 1130511268944838682) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 6125012668180596998164) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 1035913683047759900) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1026943867054456890) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 1130534361642156102) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 7969885235038023893014) (lf 3490145) (lf 3490145))) (node (node (lf 1351717) (lf 819749697295401004) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 125351439925320) (lf 48933166948361) (lf 48933166948361)) (node (lf 909361) (lf 765703198936973320) (lf 909361) (lf 909361)) (node (lf 85771235688476) (lf 7305793449980110340134) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 598025) (lf 125351036928007) (lf 598025) (lf 598025)) (node (lf 7449485359) (lf 7114129460) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 138003205521416) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 119856096428122) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 100062672371766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 999900282278887444) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 85769021095964) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1116998268757803072) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 882782497342062600) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539307) (lf 891813891624452122) (lf 3539307) (lf 3539307))) (node (node (lf 1368103) (lf 918828887084433452) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 8486511192379956658252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056419) (lf 101166881308680) (lf 2056419) (lf 2056419)) (node (lf 94567060275244) (lf 882806693846089776) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1204357) (lf 9328721972) (lf 999903583229689918) (lf 1204357)) (node (lf 58827831877675) (lf 8265123224305089069100) (lf 58827831877675) (lf 58827831877675)) (node (lf 647243) (lf 126450951569494) (lf 647243) (lf 647243)) (node (lf 7986667575) (lf 909834881834975240) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552966797) (lf 112159514787912) (lf 112711552966797) (lf 112711552966797)) (node (lf 401453) (lf 1026943867054456884) (lf 401453) (lf 401453)) (node (lf 8120901705) (lf 1130493676355878932) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 8191147079233580695564) (lf 3293455) (lf 3293455))) (node (node (lf 100066162565254) (lf 8264916049926136627228) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559213) (lf 1035933474257109050) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 828752501456273430) (lf 3227973) (lf 3227973))) (node (node (lf 12953297041) (lf 8412724189696705167388) (lf 12953297041) (lf 12953297041)) (node (lf 15369543875) (lf 9150593972437638709312) (lf 15369543875) (lf 15369543875)) (node (lf 1941613) (lf 792716001010696200) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 136347495333899) (lf 127557845844056) (lf 1409359877)) (node (lf 59926403964941) (lf 981884780365135924) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 9150621011627589025888) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153058410315186392) (lf 1071978764487606280) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1433735) (lf 9329000520) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 100062672142390) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 1130507970141470742) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 8191327223218675843084) (lf 3391773) (lf 3391773))) (node (node (lf 85232590831888008332066826) (lf 819740898920677404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 1117004865827602490) (lf 105565935550638) (lf 105565935550638)) (node (lf 1062977070778040484) (lf 1130512370872401982) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359067) (lf 891813891356016662) (lf 3359067) (lf 3359067))) (node (node (lf 3422904355) (lf 1026915279751774252) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 126450683002952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960551) (lf 747687700647411720) (lf 7449960551) (lf 7449960551)) (node (lf 94567060045835) (lf 828759099599880230) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1105927) (lf 9060286522) (lf 8191327255104513048646) (lf 1105927)) (node (lf 103915460010125) (lf 981890277923356724) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 137998775795720) (lf 1728659) (lf 1728659)) (node (lf 7986864191) (lf 8781316788803793485836) (lf 7986864191) (lf 7986864191))) (node (node (lf 1204243) (lf 126450683002891) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1035927976699035702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 1130525562596212762) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 828752501322055700) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 864776896133988380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 17248559295) (lf 125351439925306) (lf 17248559295) (lf 17248559295)) (node (lf 135805324288199) (lf 1130525566756962392) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424613) (lf 8781623039076013375510) (lf 3424613) (lf 3424613))) (node (node (lf 6778363941) (lf 981879282807029804) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 981896874993303628) (lf 58829979623499) (lf 58829979623499)) (node (lf 958515) (lf 882796790993436680) (lf 958515) (lf 958515)) (node (lf 1008892087766876188) (lf 1044943976341749798) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 352267) (lf 9060565050) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1008918473160097844) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 666609718516678668) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 828752500785184780) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 1035951066443415563) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8486484158687564480566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345490649) (lf 1130507971215212582) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359035) (lf 8191246162823429537812) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8412634137495366893632) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 999876089398525960) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 8191210137324945391642) (lf 3441009) (lf 3441009))) (node (node (lf 127005875298467) (lf 1026915279751938092) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315497035) (lf 9150611993433217990732) (lf 7315497035) (lf 7315497035)) (node (lf 1859763) (lf 909823886718533640) (lf 1859763) (lf 1859763)) (node (lf 94567328825388) (lf 127555698294832) (lf 94567328825388) (lf 94567328825388)))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 7969876242132420296752) (lf 286725)) (node (lf 1035927981531652230) (lf 8265060173910305767468) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241755149) (lf 1026940568519524438) (lf 6241755149) (lf 6241755149)) (node (lf 958517) (lf 107764488110088) (lf 958517) (lf 958517))) (node (node (lf 1663115) (lf 105562176553024) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 119852807929908) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 1130494775330652172) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 828755799320117260) (lf 3383707) (lf 3383707))) (node (node (lf 10537312403) (lf 125351439925259) (lf 10537312403) (lf 10537312403)) (node (lf 16644513974) (lf 1008906379203444790) (lf 16644513974) (lf 16644513974)) (node (lf 1859683) (lf 138004279902246) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 8781623037976501747732) (lf 3522875) (lf 3522875))) (node (node (lf 1564831) (lf 981870486714236956) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 1008911876090413120) (lf 15235342531) (lf 15235342531)) (node (lf 16644907238) (lf 792714901499052040) (lf 16644907238) (lf 16644907238)) (node (lf 3391859) (lf 7305658340891777351716) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335431) (lf 9328836660) (lf 972885284000301124) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8486511174787770613804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 909835981346619400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980775231620) (lf 119855827861576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1117018059967332404) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189211) (lf 1130507970007253012) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375385) (lf 909828289194442764) (lf 3375385) (lf 3375385))) (node (node (lf 5972860937) (lf 864776894657495068) (lf 5972860937) (lf 5972860937)) (node (lf 4362592315) (lf 119852807815226) (lf 4362592315) (lf 4362592315)) (node (lf 13134604253569890156580) (lf 138004279984176) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663))) (node (node (lf 123155906789520) (lf 1035913683316555804) (lf 123155906789520) (lf 123155906789520)) (node (lf 1026932878448541828) (lf 1116998268758081600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893029) (lf 972859988789870600) (lf 893029) (lf 893029)) (node (lf 3441021) (lf 972878685588357156) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630618117) (lf 864791188308672523) (lf 7969885257028256448574) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1116992771199516724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 794697) (lf 137998105485324) (lf 794697) (lf 794697)) (node (lf 2056411) (lf 6124985642184786214924) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 1008918476045942860) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 8043645207327418089526) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510321755) (lf 1130493676758532122) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 6493929535256949604372) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 819740901202378780) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 7114244154) (lf 1581121) (lf 1581121)) (node (lf 65428391780423) (lf 1130534361105285182) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539291) (lf 1071957876451164182) (lf 3539291) (lf 3539291))) (node (node (lf 15235063971) (lf 7084369473998944649260) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1035947767908483144) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 882795691481792520) (lf 16040902862) (lf 16040902862)) (node (lf 85771235524636) (lf 882806693175001126) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1237127) (lf 9060401210) (lf 8191327257303536304202) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1116998268757737524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14161584277) (lf 138000520839176) (lf 14161584277) (lf 14161584277)) (node (lf 210014640521278) (lf 7231799293808627335180) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5570256915) (lf 136348770959446) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 8265060179407863906358) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 1130500274499485732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522861) (lf 7305658332095684329492) (lf 3522861) (lf 3522861))) (node (node (lf 10537361549) (lf 9150449837458353291292) (lf 10537361549) (lf 10537361549)) (node (lf 141300197695665) (lf 918839882200711232) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 666609712007053320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424615) (lf 7969732114849716273178) (lf 3424615) (lf 3424615))) (node (node (lf 125905692565637) (lf 1116987273641410604) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1117004865827684428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 792726996127137800) (lf 811059) (lf 811059)) (node (lf 94561490010123) (lf 7969786166841337839658) (lf 94561490010123) (lf 94561490010123))))) (node (node (node (node (lf 286731) (lf 100064886702132) (lf 1044943977012838448) (lf 286731)) (node (lf 3288653833) (lf 9150503889449974857772) (lf 3288653833) (lf 3288653833)) (node (lf 130305886822541) (lf 1026943867054456918) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 122058139484168) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 105562445103168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 7114244148) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 1130511268005314572) (lf 6510288983) (lf 6510288983)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685))) (node (node (lf 5838659603) (lf 136347495776267) (lf 5838659603) (lf 5838659603)) (node (lf 34638576115739) (lf 1116992771199942710) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778806307) (lf 1130507971483648042) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 6272586621870053474326) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 85769021210652) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1116998268757917760) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 891794094777597960) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 7010528450110397169700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597579) (lf 125351036878859) (lf 909835988728627270) (lf 1597579)) (node (lf 94569476931722) (lf 9150611975841031946284) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 1035947768177016922) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 1071965570347876360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302673) (lf 125353386082376) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 864791188308705334) (lf 97318457409680) (lf 97318457409680)) (node (lf 50033349713947) (lf 1130534358286712852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7453340366678639755276) (lf 3162395) (lf 3162395))) (node (node (lf 153937533648904) (lf 981870486713958428) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228341791) (lf 7114129466) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 138001998348358) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342667) (lf 828755799991205910) (lf 3342667) (lf 3342667))) (node (node (lf 123158188490896) (lf 94561892728876) (lf 123158188490896) (lf 123158188490896)) (node (lf 56630687899719) (lf 1026932871938015304) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 765696601867108360) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 7969849213937586257956) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 8781541999571487998020) (lf 10000375941)) (node (lf 130304007577771) (lf 119852807700532) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 138000118751274) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 1117004867103031372) (lf 139277) (lf 139277)) (node (lf 11363716796102272647188) (lf 864791191127326774) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321693) (lf 1130500273828397082) (lf 6510321693) (lf 6510321693)) (node (lf 3408169) (lf 7969669061156398088212) (lf 3408169) (lf 3408169))) (node (node (lf 981870491076804746) (lf 981870486714007580) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 21475369008) (lf 1035947767908483130) (lf 21475369008) (lf 21475369008)) (node (lf 13208400242012120989734) (lf 1130514570432561222) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375457) (lf 7453367393773962166294) (lf 3375457) (lf 3375457))) (node (node (lf 12013887651) (lf 8043600165833586163756) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1035951066443415624) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 999889283538255880) (lf 131407076245678) (lf 131407076245678)) (node (lf 864776894657298443) (lf 999900283486847014) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 139273) (lf 119852807700491) (lf 139273) (lf 139273)) (node (lf 3288719403) (lf 123151745351732) (lf 3288719403) (lf 3288719403)) (node (lf 118761350267028) (lf 138001997414408) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303889002688) (lf 6272586616372495335436) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161191059) (lf 1026940571136852058) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1008906378532274230) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 1130512369127571492) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 1044931880505704468) (lf 3473717) (lf 3473717))) (node (node (lf 12684861589) (lf 1008892084880998428) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 1026926274868215872) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 765688905285599240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 7969759136447480545306) (lf 3441003) (lf 3441003))) (node (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 981896876067078220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 909820588183601160) (lf 2023651) (lf 2023651)) (node (lf 94567328596012) (lf 999900283755282474) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4832264199) (lf 891817192172601406) (lf 77978150488493595035746308)) (node (lf 162730942447624) (lf 1035922479141011500) (lf 162730942447624) (lf 162730942447624)) (node (lf 1062962225558880396) (lf 1035953265466703958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974903) (lf 972881979022753800) (lf 974903) (lf 974903))) (node (node (lf 95118293049477) (lf 105560230330379) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1035947767908483124) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1130534357749841932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 828759097855049740) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 7527046286976412385308) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629402) (lf 981890277923356730) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 138004279935018) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 6125057705276382412822) (lf 3473729) (lf 3473729))) (node (node (lf 12953313437) (lf 8486484144393913319452) (lf 12953313437) (lf 12953313437)) (node (lf 97926681079912863791333380) (lf 981890278997311552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164705535475754) (lf 693636807732150280) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473785) (lf 828759099465662500) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7158066364012550996100) (lf 9060565044) (lf 1071965575314260038) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 100060390408244) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1026943867457142880) (lf 14966972615) (lf 14966972615)) (node (lf 141303956185273) (lf 127557845057544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433739) (lf 7114129415) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 981884780365168694) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 1130496975025029142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293467) (lf 8191264172823892541452) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 85769020932124) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 1026932871938015290) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474179749) (lf 130854232694894) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359063) (lf 7969786155846221561878) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 94563771777068) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 119852807929928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 972862187813158920) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 1044957170347261988) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221666949) (lf 100064618692662) (lf 1071984267817238596) (lf 13221666949)) (node (lf 97318390243469) (lf 105557948629044) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 138004682154094) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 7969660049559096819724) (lf 1941693) (lf 1941693))) (node (node (lf 1187981) (lf 123151745466379) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 981884780365283382) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1130512368456482842) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 1044919785877618708) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 85769020981276) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953575609) (lf 1035951066443415610) (lf 12953575609) (lf 12953575609)) (node (lf 135805726957799) (lf 1130525565817438282) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 1044943975268007958) (lf 3514795) (lf 3514795))) (node (node (lf 3557072931) (lf 864785690750566444) (lf 3557072931) (lf 3557072931)) (node (lf 5973286921) (lf 1117018059967332424) (lf 5973286921) (lf 5973286921)) (node (lf 202317522370608) (lf 792724797103849480) (lf 202317522370608) (lf 202317522370608)) (node (lf 85770967367708) (lf 7969876236634862157862) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1138699) (lf 126452897726522) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 136347495497780) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 138003608223752) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 1117012562409111563) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1116992771199778870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338141) (lf 1130496976098770982) (lf 6510338141) (lf 6510338141)) (node (lf 3408183) (lf 127555698065428) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 1116978477548503068) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 918839882871832640) (lf 5570650179) (lf 5570650179)) (node (lf 9076843046387410583718) (lf 891789696731021320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 909828290133966874) (lf 3285391) (lf 3285391))) (node (node (lf 6912532515) (lf 94563771940908) (lf 6912532515) (lf 6912532515)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 855780690384781320) (lf 2056403) (lf 2056403)) (node (lf 94567328710700) (lf 891813893100847152) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 1335429) (lf 112155286732811) (lf 127556101013566) (lf 1335429)) (node (lf 58827831894059) (lf 8412697176895033917484) (lf 58827831894059) (lf 58827831894059)) (node (lf 647239) (lf 1117019159478976598) (lf 647239) (lf 647239)) (node (lf 16712130791) (lf 972885277557686280) (lf 16712130791) (lf 16712130791))) (node (node (lf 6346382602072256233604) (lf 5771952135) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1035951066443415604) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 1130494775867523092) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 1044931879968833548) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 105560230330426) (lf 12953559197) (lf 12953559197)) (node (lf 59930162520133) (lf 1130511270421233712) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342661) (lf 7969732112650693017622) (lf 3342661) (lf 3342661))) (node (node (lf 15100780689) (lf 1008892085552283676) (lf 15100780689) (lf 15100780689)) (node (lf 15369609413) (lf 1026926275271098432) (lf 15369609413) (lf 15369609413)) (node (lf 893035) (lf 101165136265224) (lf 893035) (lf 893035)) (node (lf 3219847) (lf 1044931881579446308) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 136348770959412) (lf 1071975470918910040) (lf 2483101701)) (node (lf 26941055082509) (lf 1008906378532012084) (lf 26941055082509) (lf 26941055082509)) (node (lf 647241) (lf 1117015860944126048) (lf 647241) (lf 647241)) (node (lf 1153058410315186360) (lf 130857453862920) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695879) (lf 136348502523976) (lf 1695879) (lf 1695879)) (node (lf 3557187603) (lf 1116992771199549494) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868874) (lf 1130512368188047382) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440925) (lf 5682272796012252938260) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897477251082) (lf 7527091322972686172188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 119852807929914) (lf 105565935550622) (lf 105565935550622)) (node (lf 1044961022799544484) (lf 1130514569895690302) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391835) (lf 909828289865531414) (lf 3391835) (lf 3391835))) (node (node (lf 6644129827) (lf 1035922479140732972) (lf 6644129827) (lf 6644129827)) (node (lf 126457193447558) (lf 7114244168) (lf 126457193447558) (lf 126457193447558)) (node (lf 909419) (lf 765702099425329160) (lf 909419) (lf 909419)) (node (lf 112159246352395) (lf 7305703377987562766374) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 73735) (lf 4832313355) (lf 1044953874094030918) (lf 73735)) (node (lf 130303739076749) (lf 1008911876090232884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 137999044263944) (lf 14698569923) (lf 14698569923)) (node (lf 7986733119) (lf 6051207673089068548108) (lf 7986733119) (lf 7986733119))) (node (node (lf 1543675923) (lf 126453166162006) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 100062672257078) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 138004279803930) (lf 6376087639) (lf 6376087639)) (node (lf 3375405) (lf 7305649324896429572116) (lf 3375405) (lf 3375405))) (node (node (lf 1279072873654468628) (lf 8043645193033766928412) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115557171377) (lf 1117018059967332410) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 1130534362850115672) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457381) (lf 8781650060673777647638) (lf 3457381) (lf 3457381))) (node (node (lf 6778429477) (lf 1008900880973905964) (lf 6778429477) (lf 6778429477)) (node (lf 58829979607107) (lf 1008918473160179788) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 891803990382395400) (lf 974947) (lf 974947)) (node (lf 1035913683047514123) (lf 8191264187117543702566) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 614411) (lf 7114014731) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1026932871938015284) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1130484879725854732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 29139004465171) (lf 123152416636939) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 981884781439172662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321433) (lf 1130511269750145062) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 1044943975133790228) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8486421113790339317824) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093924) (lf 127552744161288) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457393) (lf 1044942876024799258) (lf 3457393) (lf 3457393))) (node (node (lf 127005875364007) (lf 1035922479140896812) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996941) (lf 1035940071595622476) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 972874282441244680) (lf 1728691) (lf 1728691)) (node (lf 981879282806915083) (lf 1071957878195994672) (lf 981879282806915083) (lf 981879282806915083)))))) (node (node (node (node (node (lf 548869) (lf 94565113888779) (lf 8191237171017337569328) (lf 548869)) (node (lf 8486322024707295297670) (lf 8412634126500250615852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1035947767908483158) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 108863999754248) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 918839882200645643) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 123151745466420) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1130496974353940492) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7010528436916257636364) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 126450951569419) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261814) (lf 9150593966940080570422) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 1044957169273520148) (lf 3244351) (lf 3244351))) (node (node (lf 1826975) (lf 1008892084881113116) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 1026926274868330560) (lf 14161633475) (lf 14161633475)) (node (lf 16644907236) (lf 101165002031112) (lf 16644907236) (lf 16644907236)) (node (lf 3424627) (lf 7969741127546529169444) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597575) (lf 119852807651339) (lf 999906881764573252) (lf 1597575)) (node (lf 96218878664867) (lf 1008900881645305900) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 972886377069330440) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 119852807815179) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 126450951569460) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 1130512368053829652) (lf 51133398212635) (lf 51133398212635)) (node (lf 3408153) (lf 999900281742016524) (lf 3408153) (lf 3408153))) (node (node (lf 1261056275651919880) (lf 85766739230748) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 123151745351738) (lf 4362592311) (lf 4362592311)) (node (lf 107598678076771388835266596) (lf 1071953476190060592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 7969741119849947774998) (lf 3162443) (lf 3162443))) (node (node (lf 123158188507292) (lf 9150620974244193681436) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630279) (lf 112155958018120) (lf 1630279) (lf 1630279)) (node (lf 893005) (lf 999881586956746760) (lf 893005) (lf 893005)) (node (lf 3473789) (lf 999900283352629284) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483200005) (lf 100064618414134) (lf 7969885260326791331908) (lf 2483200005)) (node (lf 11068532859376786243596) (lf 105557411708980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510157841) (lf 137999045009434) (lf 6510157841) (lf 6510157841)) (node (lf 893021) (lf 6272559594774731063308) (lf 893021) (lf 893021))) (node (node (lf 1187857) (lf 1035940071326973963) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 8265006136212335362102) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 1130494776270176282) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 828744804740546580) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 864776894657544220) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 136347495612474) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 1130512371275055172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178845) (lf 7969849206241004863510) (lf 3178845) (lf 3178845))) (node (node (lf 11476983971) (lf 819749695013699628) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 119853881704520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040902830) (lf 891802890870751240) (lf 16040902830) (lf 16040902830)) (node (lf 819740903416971292) (lf 891813892429758502) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 5771837451) (lf 1071984269159415896) (lf 1368199)) (node (lf 8707709974640019669132) (lf 112155286896692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564237461) (lf 16845832200) (lf 14564237461) (lf 14564237461)) (node (lf 17249018081) (lf 7453160222693544607756) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 918834386655871030) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 138001058660388) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375413) (lf 7969759133148945661972) (lf 3375413) (lf 3375413))) (node (node (lf 12684861595) (lf 918820090991411228) (lf 12684861595) (lf 12684861595)) (node (lf 17248559289) (lf 105558888218688) (lf 17248559289) (lf 17248559289)) (node (lf 135805726941383) (lf 693631310173929480) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 828753601236353050) (lf 3457383) (lf 3457383))) (node (node (lf 94569074278532) (lf 864785691287486508) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 101166478606344) (lf 679987) (lf 679987)) (node (lf 94567328546860) (lf 1044931881982099498) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 286739) (lf 3892740107) (lf 8191264192615101841456) (lf 286739)) (node (lf 3288637449) (lf 981879282807259180) (lf 3288637449) (lf 3288637449)) (node (lf 129756131049668) (lf 1035951066443415638) (lf 129756131049668) (lf 129756131049668)) (node (lf 8121147447) (lf 15570763784) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 981890277923356679) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 136347495612468) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 1130512367516958732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 8191120057635816423436) (lf 3293453) (lf 3293453))) (node (node (lf 5838725143) (lf 136348770959466) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 105557948629050) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 1130512369530224682) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 828747003898052630) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 1116978477548617756) (lf 12819095703) (lf 12819095703)) (node (lf 55530236715075) (lf 8265123235300205346880) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 972858889278226440) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 7453250307880231714852) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335443) (lf 125353654517812) (lf 972886383511928902) (lf 1335443)) (node (lf 95668988559498) (lf 9150620983040286703660) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 9150621008329054142554) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456441) (lf 972888576092618760) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433745) (lf 126450682888199) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 100060390441014) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 1130488178931875862) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195163) (lf 7453376395475658784780) (lf 3195163) (lf 3195163))) (node (node (lf 153937533632520) (lf 1008892084880834588) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228309039) (lf 136347495497786) (lf 4228309039) (lf 4228309039)) (node (lf 130307497681093) (lf 138002266783818) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178833) (lf 7969759134248457289750) (lf 3178833) (lf 3178833))) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1035940071326974024) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315497005) (lf 101165404733448) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 7969885242734605287460) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 1008906381149601846) (lf 1044946177378304068) (lf 11074117765)) (node (lf 95119232770189) (lf 123151745237044) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 138001460928574) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 7231790286609372577804) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 119855827861590) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461588500) (lf 9150449851752004452406) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241755165) (lf 138001058578458) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 8191029990041315360788) (lf 3424553) (lf 3424553))) (node (node (lf 981871590588432522) (lf 1008892084880883740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 119853881704506) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 1130525565549002822) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408225) (lf 7969876227838769135638) (lf 3408225) (lf 3408225))) (node (node (lf 15235113123) (lf 8264961094718503436332) (lf 15235113123) (lf 15235113123)) (node (lf 5973286981) (lf 123152416637000) (lf 5973286981) (lf 5973286981)) (node (lf 131407076245678) (lf 127554354970632) (lf 131407076245678) (lf 131407076245678)) (node (lf 85766739034119) (lf 127555698212902) (lf 85766739034119) (lf 85766739034119)))) (node (node (node (lf 4899086345) (lf 119856096297018) (lf 4899086345) (lf 4899086345)) (node (lf 3288719399) (lf 125351037042740) (lf 3288719399) (lf 3288719399)) (node (lf 14094467220) (lf 138002265882632) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 1026920777310191670) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269275294) (lf 1130514568150859812) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 891813891221798932) (lf 3506485) (lf 3506485))) (node (node (lf 12684861581) (lf 1026906483658915868) (lf 12684861581) (lf 12684861581)) (node (lf 4765294659) (lf 1035933474257174592) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 792710503452475400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457387) (lf 855785094605422618) (lf 3457387) (lf 3457387))) (node (node (lf 1026915284114751620) (lf 864785693569187884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 9150566957436944203852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 972870983906312200) (lf 2023635) (lf 2023635)) (node (lf 864785690750451723) (lf 1071957877793341482) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1106053) (lf 9060286516) (lf 909831590682116158) (lf 1106053)) (node (lf 162730942431240) (lf 94565114232876) (lf 162730942431240) (lf 162730942431240)) (node (lf 129756131000460) (lf 125351439925334) (lf 129756131000460) (lf 129756131000460)) (node (lf 7986798679) (lf 127556100014088) (lf 7986798679) (lf 7986798679))) (node (node (lf 112710479093893) (lf 1116998270033264704) (lf 112710479093893) (lf 112710479093893)) (node (lf 401455) (lf 119853881704500) (lf 401455) (lf 401455)) (node (lf 6510288969) (lf 1130485979774369812) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 7453277316283856453644) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 774704903586414620) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814563866) (lf 1008911876090232890) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 6272631657866327261206) (lf 3522881) (lf 3522881))) (node (node (lf 15100797085) (lf 981870487788011548) (lf 15100797085) (lf 15100797085)) (node (lf 13758931139) (lf 9150566950839874437184) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535279146) (lf 738672804676943880) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506553) (lf 7010555471708161441828) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1089541) (lf 7113965579) (lf 127556906319946) (lf 1089541)) (node (lf 59926672416811) (lf 918834384642424884) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 141303956054201) (lf 1071975465952673800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695883) (lf 9060565064) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 1008906378532044854) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066907) (lf 1130500273559961622) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 1044946173620207628) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 1116978477548339228) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 1035940071326974010) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497435301) (lf 138004682702958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 8191147084731138834454) (lf 3424599) (lf 3424599))) (node (node (lf 3422871587) (lf 981879282806980652) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 123151745466440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307430383788) (lf 999883785980035080) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506559) (lf 1071984265669754916) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 100064887128118) (lf 7969903275824812474438) (lf 13221798021)) (node (lf 130304007577765) (lf 918839882200645684) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794259) (lf 137998104625160) (lf 1794259) (lf 1794259)) (node (lf 140754267504828) (lf 8191020978444014092300) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 11879456909) (lf 123154631229526) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 1008906378532159542) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338139) (lf 1130514567479771162) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 6125057704176870785044) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 1116978477548388380) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575601) (lf 123152416636986) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777095) (lf 138004280197194) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461))) (node (node (lf 55528357404707) (lf 94562832302124) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 126450951569480) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 101166210138120) (lf 974965) (lf 974965)) (node (lf 85771235803164) (lf 8191237165519779430438) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 106507) (lf 126450682773515) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 112155958018100) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 16846225416) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 8191048000041778364428) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 8265123229802647207990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338137) (lf 1130500274633703462) (lf 6510338137) (lf 6510338137)) (node (lf 3424567) (lf 7969849205141493235732) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 918820091662532636) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 8043699256020504772672) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266164902) (lf 909804095508938760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 999900282681540634) (lf 3375473) (lf 3375473))) (node (node (lf 6912663591) (lf 981879282807144492) (lf 6912663591) (lf 6912663591)) (node (lf 5167996997) (lf 9150593979034708475980) (lf 5167996997) (lf 5167996997)) (node (lf 2056371) (lf 882802288551657480) (lf 2056371) (lf 2056371)) (node (lf 94567060389932) (lf 972878686393663536) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 1597573) (lf 112159514787892) (lf 1071961177267748926) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 981879283881033772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 778319) (lf 136347495776342) (lf 778319) (lf 778319)) (node (lf 16712130743) (lf 999906875724562440) (lf 16712130743) (lf 16712130743))) (node (node (lf 7526974222789667537028) (lf 9060401224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532529) (lf 123152416636980) (lf 532529) (lf 532529)) (node (lf 16644833497) (lf 1130496974890811412) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 855785093665898508) (lf 3227927) (lf 3227927))) (node (node (lf 1543675913) (lf 8486276978811053899804) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 1116998268757737530) (lf 12684992669) (lf 12684992669)) (node (lf 59930162520101) (lf 1130512369932877872) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211591) (lf 8191093041535610290198) (lf 3211591) (lf 3211591))) (node (node (lf 15101075613) (lf 9150593952646429409308) (lf 15101075613) (lf 15101075613)) (node (lf 13758931077) (lf 9150611986836148224064) (lf 13758931077) (lf 13758931077)) (node (lf 7315742821) (lf 855766396733407240) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 8781442902787499622436) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630585349) (lf 100059450884107) (lf 127558248497246) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1026920777309929524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510190665) (lf 9150621013826612281444) (lf 6510190665) (lf 6510190665)) (node (lf 1153058410315055288) (lf 5534689831825006821388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1433759) (lf 112159246434380) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 864791188845625398) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868826) (lf 1130514567211335702) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473693) (lf 6051207677487115059220) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 819740899860201500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 123151745466426) (lf 105565935485086) (lf 105565935485086)) (node (lf 1062975421309026468) (lf 1130522266477199422) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440987) (lf 972878684648833046) (lf 3440987) (lf 3440987))) (node (node (lf 11208532131) (lf 94565113954348) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250566) (lf 136347495612488) (lf 126457663250566) (lf 126457663250566)) (node (lf 909415) (lf 792723697592205320) (lf 909415) (lf 909415)) (node (lf 9060401163) (lf 7969786164642314584102) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 188423) (lf 9328721978) (lf 8781623065464292442182) (lf 188423)) (node (lf 6936768500368374268044) (lf 1026926274868150324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 137999715434504) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 6272568601973985820684) (lf 7449862207) (lf 7449862207))) (node (node (lf 1812111379) (lf 7114244107) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1116992771199664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 1130534358689366042) (lf 6376087631) (lf 6376087631)) (node (lf 3391789) (lf 7969732111551181389844) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873654468620) (lf 8412580074508629049372) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953559225) (lf 126450951569466) (lf 12953559225) (lf 12953559225)) (node (lf 128108608413863) (lf 1071978764957499486) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539301) (lf 6272631660065350516762) (lf 3539301) (lf 3539301))) (node (node (lf 55528894341157) (lf 1026915279751823404) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1026932871938097228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 972868784883023880) (lf 974931) (lf 974931)) (node (lf 85769020735499) (lf 8191327237512327004198) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1155211) (lf 9329000506) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1035940071326974004) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1130485979237498892) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 1044925282898968588) (lf 3482023) (lf 3482023))) (node (node (lf 1946329093) (lf 123154631311456) (lf 1946329093) (lf 1946329093)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821471) (lf 1130512369261789222) (lf 17248821471) (lf 17248821471)) (node (lf 3440955) (lf 7969903248337021779988) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 918839884214009920) (lf 15235326147) (lf 15235326147)) (node (lf 136355080093924) (lf 675621309442588680) (lf 136355080093924) (lf 136355080093924)) (node (lf 3482023) (lf 6272640672762163413028) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 94565114118188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241755205) (lf 9150621000632472748108) (lf 6241755205) (lf 6241755205)) (node (lf 1126035161941164210) (lf 999895880608120840) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 981879286095626284) (lf 7305766433879904206896) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 548871) (lf 94567328989228) (lf 7969885249331675054128) (lf 548871)) (node (lf 3288653861) (lf 8486421102795223040044) (lf 3288653861) (lf 3288653861)) (node (lf 112713566560397) (lf 119853881704534) (lf 112713566560397) (lf 112713566560397)) (node (lf 991351) (lf 111063023042568) (lf 991351) (lf 991351))) (node (node (lf 42334217805837) (lf 105562176667712) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 125351037157428) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 1130500272888872972) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7305676342096147333132) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1117019159478976523) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1026920777712959542) (lf 16644571321) (lf 16644571321)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 8781650059574266019860) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1026906483659030556) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 1035933474257289280) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 855765297221763080) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473779) (lf 1044926384021225508) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1204363) (lf 119856096297012) (lf 127556503666756) (lf 1204363)) (node (lf 783720904639398026) (lf 9150593961442522431532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 1026940568922259546) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 999907975236206600) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 119856096297032) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 1117019159478976564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 1130514567077117972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3424537) (lf 127555697999884) (lf 3424537) (lf 3424537))) (node (node (lf 153937533648916) (lf 918820090991247388) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228341815) (lf 125351037042746) (lf 4228341815) (lf 4228341815)) (node (lf 13134604257418382180388) (lf 1130534360165761072) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3195211) (lf 1044926383081701398) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880251736208) (lf 1116978477548781596) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 47833655337027) (lf 981896874993221704) (lf 47833655337027) (lf 47833655337027)) (node (lf 892973) (lf 127553415331848) (lf 892973) (lf 892973)) (node (lf 3506557) (lf 127555698196516) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630683653) (lf 100064886849590) (lf 8191246189211708604484) (lf 4630683653)) (node (lf 97318390292645) (lf 4832313396) (lf 97318390292645) (lf 97318390292645)) (node (lf 598033) (lf 137999716098084) (lf 598033) (lf 598033)) (node (lf 208914994790492) (lf 6493920523659648335884) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1140957193) (lf 112157300195339) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 8412580088802280210486) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869853) (lf 765696606900404250) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 7010438369321756573716) (lf 3309863) (lf 3309863))) (node (node (lf 8043492070650799079562) (lf 85766739279900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369022) (lf 1008926169741606970) (lf 21475369022) (lf 21475369022)) (node (lf 13208400242012121219142) (lf 1130525565414785092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342685) (lf 8191210135125922136086) (lf 3342685) (lf 3342685))) (node (node (lf 12013854883) (lf 7527091331768779194412) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1117012562409111624) (lf 5973286983) (lf 5973286983)) (node (lf 131407076245678) (lf 909817289648668680) (lf 131407076245678) (lf 131407076245678)) (node (lf 85765799510027) (lf 909828290939273254) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1630343) (lf 9328836666) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 5771952180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14497235140) (lf 138001460477960) (lf 14497235140) (lf 14497235140)) (node (lf 17249018049) (lf 6051225687487578062860) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9150503894947532996662) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 1130507971080994852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 828759098391920660) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 85767678918684) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559281) (lf 981890277923422272) (lf 17248559281) (lf 17248559281)) (node (lf 135805726941351) (lf 738667307118723080) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 828755800259641370) (lf 3359083) (lf 3359083))) (node (node (lf 125355869642914) (lf 7527136367765052981292) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 8412697194487219961932) (lf 120410282221763) (lf 120410282221763)) (node (lf 13651122103079349665842) (lf 882798990016725000) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 819749699509993516) (lf 855785095679164458) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 548883) (lf 9328607284) (lf 8191327243009885143088) (lf 548883)) (node (lf 162730942447652) (lf 1008900880974135340) (lf 162730942447652) (lf 162730942447652)) (node (lf 112713499443340) (lf 123152416637014) (lf 112713499443340) (lf 112713499443340)) (node (lf 974951) (lf 130854232637448) (lf 974951) (lf 974951))) (node (node (lf 81000834017453136398098442) (lf 1008911876090232843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1008926169741606964) (lf 16040452263) (lf 16040452263)) (node (lf 5973401673) (lf 1130514566540247052) (lf 5973401673) (lf 5973401673)) (node (lf 3326221) (lf 1044928581433901068) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 774704901304713244) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 918839882200645690) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7010456384819777716246) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 8265123215508996046876) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8412697187890150195264) (lf 55530505183301) (lf 55530505183301)) (node (lf 58830516477995) (lf 999880487445102600) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 7969759141945038684196) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597587) (lf 126450682724363) (lf 999907981276201030) (lf 1597587)) (node (lf 1417261) (lf 1116987273641803820) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1117012562409242714) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 127556905418760) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 126452897726536) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 918834384642457654) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765570287955625000986) (lf 1130493676490096662) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244315) (lf 7969885229540465754124) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 981896874993221690) (lf 4228309023) (lf 4228309023)) (node (lf 130307766132933) (lf 138003206307928) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211601) (lf 828759098526138390) (lf 3211601) (lf 3211601))) (node (node (lf 2617548835) (lf 94562832252972) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 112157300195400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 882790193923571720) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 8191327236412815376420) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 1008906381418037302) (lf 1044953873959813188) (lf 13221601413)) (node (lf 130303739125925) (lf 7114014772) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151171) (lf 138001997799494) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 7305577262904345001996) (lf 2105581) (lf 2105581))) (node (node (lf 139273) (lf 119856096297046) (lf 139273) (lf 139273)) (node (lf 1499191) (lf 918834384642572342) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406604316) (lf 1130507970409906202) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3457321) (lf 8781325800401094754324) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 1026906483658801180) (lf 1286173) (lf 1286173)) (node (lf 12953575613) (lf 1117012562409111610) (lf 12953575613) (lf 12953575613)) (node (lf 128108608643271) (lf 138004280164422) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440993) (lf 1044942875756363798) (lf 3440993) (lf 3440993))) (node (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899512329) (lf 1117015860944044104) (lf 4899512329) (lf 4899512329)) (node (lf 909421) (lf 1071946878649925640) (lf 909421) (lf 909421)) (node (lf 85770967253020) (lf 1071957877524906022) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 4899086345) (lf 123154631229498) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 126450682888244) (lf 4228259887) (lf 4228259887)) (node (lf 14497120404) (lf 118755108257800) (lf 14497120404) (lf 14497120404)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 119853881704459) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1035927976699150390) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 1130525563267301412) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522869) (lf 972878684514615316) (lf 3522869) (lf 3522869))) (node (node (lf 846763051944411276) (lf 1035913683047874588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 105560230395968) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 101164465094664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506539) (lf 882806692369694746) (lf 3506539) (lf 3506539))) (node (node (lf 125355869642884) (lf 9150449846254446313516) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 8412724216084984234060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 127554757672968) (lf 2023603) (lf 2023603)) (node (lf 864785695783780396) (lf 855785096081817648) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 1138821) (lf 4832264203) (lf 972881985465417790) (lf 1138821)) (node (lf 1400875) (lf 1116987273641639980) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1117018059967332438) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 891820483057057800) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 112159246352456) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1117012562409111604) (lf 4362477613) (lf 4362477613)) (node (lf 8120967257) (lf 1130488178797658132) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 7969786150348663422988) (lf 3260687) (lf 3260687))) (node (node (lf 100065692762246) (lf 8043555121041219354652) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414162721943142426) (lf 1026926274868150330) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 9150566931048665137180) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355929156955920744490) (lf 747680004065902600) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539321) (lf 7305703376888051138596) (lf 3539321) (lf 3539321)))) (node (node (node (lf 872488965) (lf 9329000500) (lf 999917876880851032) (lf 872488965)) (node (lf 24741897609229) (lf 100061329932340) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1035951066711900256) (lf 16040845519) (lf 16040845519)) (node (lf 136904835801273) (lf 127558247759880) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 7114129419) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1035927976698921014) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 138001058545686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 8781559983183671934988) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 7084369465202851627036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 112157300195386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040516) (lf 1130511271360757822) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490135) (lf 855785094336987158) (lf 3490135) (lf 3490135))) (node (node (lf 6644097059) (lf 1008900880973856812) (lf 6644097059) (lf 6644097059)) (node (lf 113263053914246) (lf 125351037157448) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 127553683800072) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 828755801064947750) (lf 3539327) (lf 3539327)))) (node (node (node (lf 882795696851353733) (lf 105557411708939) (lf 8191264204709729747014) (lf 882795696851353733)) (node (lf 130304007577741) (lf 105558888153140) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 137998641561608) (lf 1728707) (lf 1728707)) (node (lf 7986864223) (lf 1044916486805815308) (lf 7986864223) (lf 7986864223))) (node (node (lf 1450129) (lf 125351037157387) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 1026920777310076982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338135) (lf 1130522264061280282) (lf 6510338135) (lf 6510338135)) (node (lf 3260715) (lf 6493992585651732906004) (lf 3260715) (lf 3260715))) (node (node (lf 51129237020685) (lf 864776895194464284) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197744817) (lf 1117015860944044090) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 1130534361910591562) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391845) (lf 8191327228716233981974) (lf 3391845) (lf 3391845))) (node (node (lf 3557138469) (lf 918828887084318764) (lf 3557138469) (lf 3557138469)) (node (lf 50032947060803) (lf 136347495776328) (lf 50032947060803) (lf 50032947060803)) (node (lf 958563) (lf 855775192826560520) (lf 958563) (lf 958563)) (node (lf 981870490002604060) (lf 7969885243834116915238) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 221195) (lf 126453166161978) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 981896874993221684) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 138004682096648) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 8781343810401557757964) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 1035951068658057312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348696) (lf 138001058676774) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522871) (lf 7969885233938512265236) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 8043699236229295472668) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 972854491231649800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 127555698114586) (lf 3408241) (lf 3408241))) (node (node (lf 88859811120685952352403462) (lf 1008900880974020652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6241755211) (lf 1026932872340865100) (lf 6241755211) (lf 6241755211)) (node (lf 1859795) (lf 891809487940616200) (lf 1859795) (lf 1859795)) (node (lf 94563771711499) (lf 999900284157935664) (lf 94563771711499) (lf 94563771711499))))) (node (node (node (node (lf 1138823) (lf 9060401204) (lf 891820490707484740) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 909391) (lf 8412724223781565628506) (lf 909391) (lf 909391)) (node (lf 16577781943) (lf 127556502716424) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046280383705464964) (lf 5771952139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401425) (lf 1117015860944044084) (lf 401425) (lf 401425)) (node (lf 1794139) (lf 1130500273425743892) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 882806691430170636) (lf 3277079) (lf 3277079))) (node (node (lf 5972877333) (lf 774704904928591900) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 112155286896698) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 1130514568956166192) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227975) (lf 1044925283570057238) (lf 3227975) (lf 3227975))) (node (node (lf 15101075601) (lf 1026906484061798428) (lf 15101075601) (lf 15101075601)) (node (lf 125907840311429) (lf 1035933474525855808) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742797) (lf 882787994900283400) (lf 7315742797) (lf 7315742797)) (node (lf 3391869) (lf 855785095276511268) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 100064886734902) (lf 1071978769453793374) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1035927976698888244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 630857) (lf 1117018059967381604) (lf 630857) (lf 630857)) (node (lf 1121531562716496056) (lf 5682263784414951669772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 7527136373262611120182) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331803290) (lf 1130525562327777302) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490077) (lf 6124994653782087483412) (lf 3490077) (lf 3490077))) (node (node (lf 87421711769747) (lf 8043600157037493141532) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 125351037157434) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070777794724) (lf 999903578733396030) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473755) (lf 999900282413105174) (lf 3473755) (lf 3473755))) (node (node (lf 11476967587) (lf 1116987273641361452) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1008926169741606984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909359) (lf 101166075904008) (lf 909359) (lf 909359)) (node (lf 774704907143184412) (lf 1044931881713664038) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 112155286781963) (lf 1044957172628963398) (lf 319495)) (node (lf 8707709976289488486564) (lf 1035933474257109044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564352197) (lf 137999849668616) (lf 14564352197) (lf 14564352197)) (node (lf 210014640652382) (lf 6493929530858903093260) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812127763) (lf 9329000534) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 918834385313693750) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054863) (lf 1130494776941264932) (lf 6376054863) (lf 6376054863)) (node (lf 3440941) (lf 6494001592850987663380) (lf 3440941) (lf 3440941))) (node (node (lf 1279072873654419468) (lf 8486367050803601473564) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953559217) (lf 1117019159478976570) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526599) (lf 1130534363252768862) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 6493992588950267789338) (lf 3359079) (lf 3359079))) (node (node (lf 55528894275589) (lf 1035922479140782124) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1035940071327055948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 999890383049900040) (lf 974899) (lf 974899)) (node (lf 85771235967004) (lf 1071984265803972646) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1269899) (lf 136347495383051) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 112157300195380) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 1130488178260787212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 828753600296828940) (lf 3514795) (lf 3514795))) (node (node (lf 3557007381) (lf 1117015861950873696) (lf 3557007381) (lf 3557007381)) (node (lf 12886417590) (lf 8412724203990356328502) (lf 12886417590) (lf 12886417590)) (node (lf 17248821465) (lf 1130514568285077542) (lf 17248821465) (lf 17248821465)) (node (lf 3473723) (lf 1044946174157078548) (lf 3473723) (lf 3473723))) (node (node (lf 1302683) (lf 918820093004709916) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 15638249700) (lf 738671705165299720) (lf 15638249700) (lf 15638249700)) (node (lf 3539313) (lf 828753601907441700) (lf 3539313) (lf 3539313))) (node (node (lf 1035923583015338118) (lf 1116987273641525292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 1117004865827848268) (lf 7315497029) (lf 7315497029)) (node (lf 991349) (lf 127555160375304) (lf 991349) (lf 991349)) (node (lf 1008900883859898412) (lf 1044939578966261808) (lf 1008900883859898412) (lf 1008900883859898412)))))))
set_option maxRecDepth 524288 in
private def p36654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b41a051b789b632fa8dac18d05c20d028d9c2910b9146c607386c4a35f06f40f25123815602c489151a98c0646a28d6c0bf0b9146ae8a88291226146a615b9192a317087c05291390da53386670918b1909469e3218d0f219234328d2c1b30a8a07da8d1c7890d8546866598c9d023a31828cfc0cd019231528cec20704163172670c23b046633828cdc063023146663218c6d219231aa8cbc58d19fd457602e80a522ba04428cac0d10149464e16381c9062546463d686f8a31f02fc1a0518d8c060b1c8788624a2cb190c66691651a61462e1188c80a2cb459489a51898bea17a40c1913105ee0d028c3ccff0a8a352a8c2c79b0d0d422e2f3864721161e028c1c6830cc5460683b8754a157179c8558754a2ff013404d517d8f361b4a8bdc43322d145e6052808b22ef1a443cc8684a2eb16ec5ae5173884a10a46a546798e46029433c869a8ce719cc8b8c695014945be3c4871ea2db017c0308cfca2d705a40d051698c8613ba8b3c02d045945960ce84eaa2c716341b884a907c5449603f9124a2c343246a6515b81b2037c3628cc8a2a3174419d514d851a01948a681bd22a2456a8afc7890d39457634e87890d29456e19d85d11a2d45660b98177197d455e03b8079199145360c1914ca2ab01f40b49122a2a711ec088515185be07f28a7c7730d614536146834105be33948a1cd17041a3192674cce918ba0f1467543b58a820ed2889c1db1815443e1a882df06710cee0c19113067631dc8a1910f034205a46558d35023a0b84660514b82c644d219dc33b229344dc8a251478f361ab28a2c64d0c96098c1338081051245028a1c33b0c9a192c05380ab015a0cf415280d304c6099c8a0c1bf045944fe1f986432192101c6a88d4906da0f043368d5f227b10bc277466d883601840bb80a50d221a5433686730e5a1c7c22484d3075d44ee35691398f361a4a89bc18305060d5419e433b867634d289ac643226701fc0a4511d8bea17a4031806505ee447219dc33b2263060c1a9833c8d8b062487f433ba25202b405981ef1a2a0cec1418d27046233c41198c93009a026c1708cc102d244c234fc69f0ee61b12898ccab023a31da19dd1331a6a0d4469381830676079c67882071a0a44c416f8340a267060c19e913186760a341418d051a4e081c0f38cf0a1571eb43c041ef810207ba363c083215519de33b86c6a25f1ebc896c7a10ed144ae36380a50cee1a62892c643224907be144822883cf079c00d81eea2530d4c19c512780fe4496076814ca247012c04d51218c86109c211911f9aa243246ab511d816e02e41a0511ba22a33c288cc0ab015a0d0288bc065051a44560de81fc86770cec889c339221f0d4c69a433b9ac2443c19d86371a694446032828d037a07fa3bdc5d30cfb19f43bd510fa21e27fc0388c76a21f0cec242831f221544362a4820b0ba5442e30386611ab741e4311433b9ac20cec32485e921d218f42bc8d5b13ca0a746939109850642a26adcd5b078e0f346a88d49220f019c1bb83baa207007401881e486770cec881510589b6285a881c9ff1ab60f4c63b51018cc21a0e3d586830f3b1e7432350ff8c8643f603f814c86770c7c19d50fb886613ba83dc13319b9314e303907a87730ddc32483b90866140219dc60718a50ce619d80bd0671314e33087ab0d061e2c62986248def02fc19e46818d021bda86fc3130df21a0c3c586248393437c37c41c7838e07242fe50f9899613da87bc6090c4543d6099815aa1e7181c33150f18f1a1b9e3d086e6a1df0a4c1a250ed8c2a0eac23f50eb88aa11a2874c61d0cce0bf431e50e7838600ca872c6830e19438e0df804d03d1438630986628de31eb437846e9818213b233dc6e9068e19ec38850df8f5a1b9286ec2c92163191c85886e88f0b043c16c46a98f0a179a33fc67f0d51436e038848f1b4543661d580711c091ce63d68738a1af19ec37a82d88e671eb439946bb8d7643563c886e8a1a71864245810f09010a86150834aa1a30a1c11350cf8b5e0e6c20650cd8936199431c50cb81d2041a850c37f21414326041842d06fe0fc2863c6650c814316083802d03d5430e18c8654a18302bc05f81a2a17f0f1c71450bd80ce0eda85dc7730d3d42e6033842d0772153e2a785590bf942de05a80bb006542d630085272167191c3ac90b18f221e8a0e1c1c1038617f2857c067085a0eda856c08318e642ae21783f09df310dc0614ecd9e023b3423a8ef88c7f061427341ab8c3618fa0d2c1ab01560692854c0d7214f0d8415750a58f321cb2851c2850b954286041842d07d1427e63684a918e542760c281a10346426e334865489d3019c1bb83b889cb13a405f84e4a133191c1a2879f0f421c3a313c60d092e189a84bc5b30be6425618e8654a12717cc848c31b0ca9423e26283d90b3e423625686470e72422e3d6879ca1130a2c11450878bfe189429090858f1a1d5e3d08756a107191c370877d0f4942062d9865489bb137425984250cbd41fe26184aea0fb17fc30385770b6e41ee312866120f31e2c83bc7ad0f5541d62ff860b0922189a839c5ff0c1a189a838c45708b200ca837c1c5050e0812836c4c309a611342564b83970612242468b6897072d942498b82a0d741ac568849315d541ae244848d15a941a65c58b99090e2dc2311c5ff0c45419e21f844317e9) (ReplayFast.packedGroup 6 0x1b1239dc1890df70a0c19e46c5a24a17d42f4913723c60bea229c0bd192d114603c821c82931be46228149224a01fc32685f50bd2192c0bf914b2292114417a41d38bfe47ca0a4cc45224a074c2298caf00fe190c0bf814902c2047464c4453988a1be422981e5224a17d42f4802d037a1b1417d44dd852e0d2a229c07f0c8600640bf814c88a30bec8ec826301ae0cae1b091e286530c8c1a241d388a617fc8f9878f0f221c4410681d1188a449403f86f902fe137487f914b005a47b48df81d303ae0d2c5308ce106c2341a0e9cc4500fe07440bf914b21fe00b48f6864308a617fc8f9878b0f5a1eac3c687a10e761bec303803b00b626f450e880513c2074c15b8313062e0cac194821f00d61142229c20d03a23114892807f0df205fc87f914b005a13748a181d723da2784517845305fa27b28f6c64d0c96099c13291c784fe08b28a1c6f91552293c8f682fd14c20d2c191870f0e2a1e8438b86fb0f6e0c4c36ac5df0cc513762fa85e905ea44dc8a144538646471a228c6d50da61e243cd86710d26029426e845108a6004a8e3c2b723520c4c10691c6a39b1ebc8e5c7a10df532b63b986d6992f02ac1574c4598b633346568cdb188a325c31b91cb168630748fe8a8aa397336c6668c970c6e1274038864309f6336426d8bc4992f472c665820d1986336c6568c9700a2082c66281bd03d614cc2f98466a397316c8e691cb239a1be42fa85e923f20d8417a51fd856e0b2437787170f2e47ca8fcd1cd0df217d42f491f923cb0d8417951cd8df2479489b91cd23f217d42f482f319b647ee31b8306a3f31be41718ccca39b44dc8e6828123eb035c15751f18e62479e385868ea3cb44dc66d8cad192e17cc66780d723c633148e6820904f203946618051020e119c0a7853303ce07ac1178253048e06b463f8cc922ae031c01b821f01121a3636c87490d19478e14082aea2ff01f406a825322fd335e8eb8710995b333462d8cad060e048c66b863719b5477e19191a8995b32b462d51d9838a0a1c1164cad8df2333408e8cad05c60d848e7ccc50416332a8e2c4f109c919d636c80130e9219d28dbccbf0cba33028c9c28103f934f63128ce78c8e1e343d0879e90f30e6c29e48538dd61b3e3be86ce8df31be443c83271a7a21543218afb19ce1be443c8853238a473c8c98c9702fe43fc0a4802d033a3284581836109aa327c654820b09d6326c06081fca3271be443c8d3d10a647148e7811d196e0d848c98cad030204628c9c8550c862bec892817f21fe32d40a4802d041606746588b0303fa135406084eb197d34f637c88550c862bec8e291cf18b605fc0a4819d160613542728c7299cf190c673807f01ce05840a54853864e214a673cb0b195a316c0908ccd19ae336c31b83029617018c072811690f3339c69e8cad161633640c7887902312c2e3218b0b169934f68928ce70df234f407390ff017a02fc0c58cbf0cba45962e48cc09a7b339c89285f308d234f41818cb69a7b190c5a6849b168613948db4d1785024452673cab9021e2d0a37cc6f91a2e333c69482ff06c2293c326864b1a3247c40bf914b19ce099c0eb89e09a2f0ce48ec818906820a34141912923f233dc68b820719c92c2e26d8b428df3478c37c81d12352290237cc6f923be478c5858d3d03120d041448acb06a21934325825f1482274430182b703ae464a69ecacb06a234f4146829123ea454269ec64315f60d040c891e519b12c2e37c91df23c62b2c666818923ce0d0406091648df334a48f18a41189a474c8f185f10c960adc18986f90f5a1b943c582c7059207440ed8b070a7247cc5858637023e34f28f9c6070c49478e8ef82bd23c607448f98339189a464c53051f3a3c647cc69491f9999a060c89b86c5229600b400c914503c947de2bc856ea3eb332c1058c5aa3e70d4c8f18ccf23e20d8468c51f180fe1934321864b052605fc0a6914b005a00640f2826318ce08b4105828719f145468a88cf4a3d71ebc8f4c7a10e75478e30982bd23d6478c30183130df21bf438187ad0f221c5c37286f50f6e0b1c16b81db03ea47c48f48662a3e343842f8864b23e247bc3218c2b09b630628f8c643184e136c60a51ef8af214e28f1d1ed21c2478c3d751ed8c862a5426d8a8aa3d7184c2ff86250f1a478e3d086fb2375477e8f182bd23bd47a63218c2f09b630728f3c64315f6479626d8af0a3c729048f0c2b723bf0c4c8eec6f90f5a1c348edc29d068947661a98ccca3af1e443c751d58d3202928e9cccf224a32e265bccb723a3449466647378e6e1d4c3da51c98c060adc16451c5868647248e251cfa3922c6a8e6ccc5199e17d42f48cad05f60b4c8e48ab8a3970d4466651c9864e0c8c56551c7868a439687286f8a38b0c9455c51c38c22135c33151c1856e0b1a8dfc07f045608a401680bd21fd338610b836122963384643823719c546f60bf914aa24b061c89251bb857a0c9c189515581a645528d5c7ad0f5643ca86fc5ff056e437a882ccc90b1a33526a7c2931a9e45348d591049a9f46ac6a7910599ee082c632509fa13e316a6a7c29103060d048d5831f05d617142b48557196e46e469885e90c9218ec2db86431a9e441450f4d4f9a6219246a7910b08f6121427a8501141d46e621b85c8a2b709ac1368cf2a2a701746888d0d22b605ec8a951ad8522)) (q (ReplayFast.packedGroup 6 0x6c46575235817e02ac05886430c96026c050801d009e0fc42065209a2fe448e924865d192533960428151249219746554c8b816e02f4055817104a605fc6709157046a4594914921900b602946688181030a497490486950f121c7c349879b0da60c7c05f80b10c86192c68b8ce524aa48d492b8ce9045e448c6459253082133a60bf825319c2455c10e8221036233c4677858d19d1339605b80bd04a608d418f8ce10302345c055864d0c9602141328ce5032e0a9a672c64d016e02f41298235063e33840c08d170c96021413283c902fe094c670915722ca05c402d92292432029434b87730e0e1a543c4871f046a02ac05e80b7249a15041d984db19c9497691d8d149a2f17d42f48d1724b742a417a4cd1a2ca48a4129817f017e02f405b80b10c8649141f8923306f2334292cc3f3089148d66598c7d195e448c0d89234a4af02fc05580b10c860fb404e8c8f0952324292ac25319c248a490c9165046a05fc8ab8171015602f405b8053009632149048c8aa4a70de41f852518156493e05e82aaa49b080c15382cf06860cc2904c05b014a1a5c3b987070d2a1e2438f86930f361b4c1e2836d076215040ff8203035a0b3c10e92090661492e00d81fea49332fc6548c9101be054409b524788f632f2922c25319c205fc921c149247f441466e43e38b1a0f8a90cc275243148ce34a87890e3e0dac018805b078a48541d85165a45210a421381851abd339602d864307620dc42728ce4a2430fc46874d23830a060c6a0442ba21e34c211ac253046a10ac68c914d2426348a88dc1bb037244562d6908a87b709d4186800f002204f41ed8222885708d4691823504a6484c6938185076b19746904235817e02f42e4817f04a633848ab817100b6453490b83b5046a094c670914d242e446c88a8425085544560c28253229a338490b8235223605fc8ab817100b6029434b87730e0e19749198d11061a0cc41679115041a33ba88dc17f04a633848ab817100b648140c28d5f2242029434b87730e0e0cc4106911a846b094c670914d242e05fc8ab8171017e02c402d864322ca08d466e9205030206146608d5f01be448405286930d2a1e6c3c486ad0e3e04f42548d5721920fc46a8836b06f211ec1d783c51a9108d602d817f04a64534670921722ca455c0b882352482163421580a50d2a1e2438f842b0cba17040c28ce5817e02c402d86431aa643241f88d4d06d60de4672442b8c8610ac91f4235a2ae311411a9241830a48ee32e8d10846b05c405580b10c860c3432c865d046a48ec369879b0d26029491fc429030a351a91ed0c91aa548ee14b8220846b190c5a68425094a12ac05286930f361ab4369872704460884008800d037606e41178233046a0f7c09b908b07e6053c0508c42a2cb33848ab8171076b06146678c4d1a86342c6a0818122ca32e405280df0d261e6c35686d30e4e0ed42c684a907c60dcc09c83e1002204f41ba84cd0cae087c187823521150ed60b89165014a1a543c4871f0c8634ec1da90c9059e34e423d915ca2e745cc6a884211aad48e66a0818f1971486e34880a4a42f488c1378d0aa41f348c2aa8d1ca2cb190c21184271a76432469c5161a2c209ec13e8cf8a2c3341413c8d429a8f45846a94ce5a42e351a558c545242d1a662c68b4c84a7060412980bf017a45941298185197e02f432e91891971094e2fa85e90212486c907923b063e0bec169827902fe05c405f805b041608245589233199a332c66183611932094c421869919912ac6104820b05a6061455892391a620d846904ab1817a2ac4186870519ca0d84917813309aa24dc0ca8ac499cb342464c8ce49563190c5588ab2a477486c91d820b1a5234641b0923ca41f483c1a1921b021202f41059189247b02ac05e82af1a311e0e3d087830bcd48ee08480bd2311483e1a1921b021217d42f4831f05f6483c0c29239815602f410582af1a4148de0d9830d246b08bc10e5233830a3362907c2d3241e0c8c558c4db156148c61928ab0a45b0c94907521b817a02fc916921aa45f190c5618327162548b60c28d01017a04248c4865d19f148ae0288106a45302fc05e85c8a44f15042e652259a2a3264678522384ea09ac68c5221817e02f421084251a9a357c90fc5690b9948762c68d52a4371724682521984fa3452674c0bf0162016c3218ced21920fc4675836b06f211ec67483ae876b02fc05e80b70162190c69d90c907e234e4018836b08f60ed41025115817a02dc88a511b859e02f405b911aa42f0f141d852158a8207fa909c0bf017a155c2e6521188564482907c64306462aca906c65d1a29482e3b98706a4130d0c8a0c22f054d44e668c82d31969094e06280c718fe0d8412982b099c7004c05291390cdd1b663a486d88e0b338c683808122811a660d9869906620c3432e91f319b91a6638287090f121d24361869903ee02942a0842b21464482902d20519b932660df8c98a40f09fc2e4411780c6045a902c30d1a2947fe03180e523fd1c663c48718a40706fc131520180c647fe0c08114a3fb1c2c39151f980fa092411451f3850a17228f6d1770149452634980a4a2770c34052913b026d42960528449214a1a428a1cd07061a3462670c08123b1328666b834a99330204123822a93db047465047ab861a08723c7c4c3089a134c25746c581ae) (q (ReplayFast.packedGroup 6 0x33da6a1c643010608b401883ef07e606fc114822f0bd243242f88577242205dc03b805b014a1a443cc868524ca44fc04c85bb0b7a45d409989a299e30cec6a14673992a190c92990c9003e48440bb807700b634546798d0b04f646d4067867319e146d664a8d0b05064902678c69d046a0d041679153196646d46844c95a4a6020c3218cf1018209a41f683f107e60dac9378ce124663252937ccf124de09fc00f865d24e73414938c20b1a4d49be00f920c99e3007c0678cf119c24832936c5d11a0d33c600f831f22c2494c908817700ee016c05286910f321a1432e8cf0a4cb00dc046513f990608246404cf1810601dc11a86431a2a08a4116822f006206fc1f78cf107e644fc01d808d1925494e254926524a634ec146828322ad494e254801f24a5499600f84a91aae197469d926524d744dc8a65269815e0aba933c5d11a3d499611a8cff0cba34ec19e9255841634b41a88d1ea4a719746ab401f803e49549329252a4ab007c92a9265850a0a3c930cd210416340292ad2550b91495e20c805b06e2495a92fc05b24af0f241d85255803e354c05a84351a9a49846a08cef1a22495492f9158a4ab0f2400f8d5306e2106402d925724a9498e1a88d30a4af354c20c80cf00ee016c38f87890d2a02941359256a4c3007c21a8d4d07920dc405a8419019e01dc02d817519de344413a80a50d2a1e2438f92558762346e2a085c499df47646774cfb80b6109c3398cfa990f03340638c8699f7016c38f83b1078a33ec1058d1aa483341c90ac20b19e5007e00f828f050a09a406080b30952190c8ab90c907da0fc41f9836b246646de67e9165841634728abcd1f2243082c67f401f8b92007c8ab84a902ee01dc11a8417086a10c46a58d3b24820d048db80cf059e037c23d915d04d644828abc4a90b9202d4218866d8cda343a890d1371a3d007e929912104ea48542548177003e01dc02d91b701be033c20e80a50d221a4c34a87990f361e2439686ad0da61c7c09b85c9083a033c05a80bb015e10d46a583c9234e459410e51218952190c8909157010610c401283f0a42b018c00f915704ea494c2e480770952033c0bb805b083a029434a87890e3e1a4c3cd86d30d5a1a443cc872d00c608d405a80af086a352c1e491a7043a459409b80d90229469e02d81ad002206cc1d8921519fd45960a7864b045e459404d80a1009e10328b2c41d191e021c26a8448a2af12a4890924522ca469a890cd0f010219b68ec9156803f007c336829124aa3502336d2551a8244c4698401f803e01dc3219121010610c41f683f107e60dac9308269052219b46685261a4a6448291ec2311a9d448600f84a91a760a448988d2c803f12a4321830d247a008c00f8025017202ec1169120a4bf46d46985257a26e348292ac30d1a2202048ec828b19df08b468081bf041233ba929c4310b91490669d82912481492606980c2a48346d4696523d89520c3491e8c9501024764145822d037e4904922c081051608b4018864308620fc2920d11519fd48f61869165895208d4321864b246a020c21883ed07e20fcc018836b06f210548b29232a46b343c04091d90516455a919c0770cdb033c1e4866ca2cb09a413780c3045a03546835157845a33fc0df9115841233b211ac0cf0469348e6af847b1981322e88d8d5684a711ec59d423584a605fc05f80bd0c8608d46458cd32192487c9224c8b846a05fc1298ce122ae05c405f80bd00b645940c08183030a448c69180a50d261e6c35686d30e4e48f490f9115027248d464551158c8648f48649209247248cc06f813d061a0c3c6268d411a7616341f183e100220dcc1ba84cd0cae445410f5239998248e46a1523d9976343469c923981be0c3409e5235827204ec06f830d197148ce65c8cbd07b60f8a910d10f1a11487632e921ca4134974685469b8d3602928b2c23502fe094c670915702e202fc05e805b0c8606040c1818519a2448c64a8d23061a0294349879b0d5a1b4c393922922c643248b291b72412037c09b520998a2446e32e8d5298a3131c186858d095212ac1ed822104460f7c6288659223546de65f84a9197945966af84a91a2d458e6a8865d1a99448e891827504ee34e490f8d42a24733846858d0d243e48621dbc36b076d447e3c4867099d348646744d23817e02f432185c924223534910923c9a2f190c88f4cd18c8634e46a090c9095234ea64ad1a70952344211ac17f04a633848ab817100b648a48b2823519ba332466882770149322e06f8cb2846b325411a922904a6338432181831a46342c6a18c8b197211ec69d858d0952301a674cd0b04ee350a64ac23522ca48a40bf825319c2455c0b8805b0212063491c8d0b1a8609dc05286930f361c9c64591631a75322e0bf825319c2455c8b2817100b608d49148d431a1609dc05280bf017a02dc058864318fb0fc491983791a6d08d68b29229046a05fc1298ce122ae05c405e80b700b60c7c90c80a50d261e6c35686d319a206040c28ce5191633a409b925d001a037406f821d192a08bc68b9155195e08dc63e4ce984a633840bf9205061a4902672d15719ca04f406f91b699cb4814186923a9917053c0bf825319c2455c8b2817100b648a490c80a519a206140c086950f121c7c349879b0da61ab411a813324ba322c6729209224648d4117821d19d2) (ReplayFast.packedGroup 6 0x44dc6855263837644dc64452338c9602141fd8411243f2cdc2e08b34826306ec00f8417018201dc11a8135026648cc90f813123f2342c19e83511a1104c60dd801f086e33c42178417190a04c464152338376007c21b8cf1085e105c6878cff026309ec098521f806e0fec04586870f361cbc8e241bb819e06ea907c2d30b1a2ae289ec0650502030a0ddc643003e08d489e81baa3b30f3c2244cdf8106190c1f88379004a0fb432582812466030a0ddc01f046a190c0dd841709dd150e147921e8377337c13a8175003e01dc11a805b0c860294349879b0d5a1b4c393854323b206ec93151d98a86007c11a8643188e13ba8d3c2810b9133b6105920e885705d403b842a988f10cc21b8d508a87007c11a864309de337c13a807702ea016c05286930f361ab4369872719da06ec2a180650d2a1e2438f830d01820f248d3821d045e499c621c0af01820aaa0ddc30d04ea05d403b84ab094a0f6c2c683df044621f411083f30b5a00340d881bb037208bc32c8137029e021c8458c43188e0134051454399da16dc1d28cdf04ea01dc0ba805b014a1a4c3cd87270da61ab418685f10bd215dc2a18c49a30e45d22a1c5b70bd20e942f88577061a09d40ba8077095612941ed858d07be088c5ae82210b5a06cc0dd81b90a8631248454ced803e47646768d5724df10dc925c28f0b9133b600f82350c8633b492551d9a4de47648ab47698ed21e8493ec7af0cbd49be00f926f0502492c8dc8d56a497019466f827500ee05d402d80a50d2a1e2438f86930f361b4c34887990e5a0c3400f82350c86495c8e2854107e60f641fd924b10fa0884277822f015e10dc04f8c92a4df007c8ec8d5724b310dc8f951d999be09d403b817500b60294349879b0da61a443cc872d061a007c11a8643238a0f6411184ef036610dc68251c58c860f248e2844899bf007c66f8643046a44f266fc01f046a2ac492c91d904fa05d400f8077046a016c32180a50d2a1e2438f8cdf19c2343c8b2926ea4f708d48b451658b7a495a66fd1d904fa05d400f92710262337c8b25263a1f6352a8b2c01f22ca08d432190fb19f9459611a864321f6459266fc27d02ea0f5e8ab8077046a190c1eb8cf519be33b606084ee99bf020411681bf1903083466f43d780b6029434a87890e3e498a098c08100ee016c052801f046a09fc64c91f9045208b411781ad026245ec6a586930f3619bc34887990d0a01dc02d8ceb191a00ec1eb413180ee016c05286930f3619bc34887990d0a320401d820919fe320c1b8813099031a4c3cd866f0d221e64342807700b633b46408371006e04c60988088a4e309f403b817500b6029434a87890e3e08d43218d0f19e6498c937d0fb1a19498e2a29256a3b3007c55891d8a4b345ec8b951d99a2a02048ec8d0524e2489668a808123b2341410492249a87106c20c8d4a98a309bc13c8cf49563190c11a8673886e13ba215c0df00df0b4c8ae401f803e19cc0378ab110e63504628842a90e7033c03b8175061a357c43985d11a4121ce32190c91abe3534214827700b6029434a87890e3e1b0c43980650d261e6c36982811a86497c2a081ff035a17041114d4384ee00442dd822290e7357c13b8d4d046a016c2f885e91a0215dc0d9854503ee21cc16782d3023232fa558c67300de344404191d91a02350c041827f19dd01be00f86731abe354c55880cd018e348464891371a8247e4688858d061a01bc59552538a8a2d728fcc27f23f12ac600f86731aa62ac46a0925308573404215914ca4a719cc628cd43046a0a0c931833c9563007c3398d5f084a01dc02d817504fa0294349879b0d5a1b4c3938ab119c234442c6830d18a2088c00681369563007c3398d5f084a01dc0ba805b04fa0294349879b0da634045588d110b1a0c340d98222956319cc680801f1abe109403b817500b609f40528ab11a87082c6904d378b16422a558c0810d261e6c33786910f321a14339807700b609fc8fc8229045a324411781ad006e0f5e932808907ae04c609880128ce7033c339801f24a62ac46a18cf11a6e48468a685d11a3134de00f921100ee05dc33992531562350c678827700b6029434a87890e3e1a443cc872d050249ea67dc5b919a30f24041805b0c86497c1d9836b09a6325692c83ee9563033c00f9253192a49bc67880830c8603041f8837906d609a4864921102ee01dc02d80a50d2a1e2438f8ab1050646dc67d854522a12ac600f8cf100b6334467c8ab11a6d49be041864301820fc41bc836b04d24324908817700ee016c93780cf014949be32e86950f121c7c908805b1aa235241e284db075d32560678673003e49bc67882770c86494c864921102ee01dc02d80a50d221a543cc87890e5a49f48db871f192949f600f921100ee05dc339926f19e209dc02d80a50d2a1e2438f86910f321cb4929927b8c86432411a8c9524f334e419e83511a5549de11a913f99f244fc19e5275859e0d02937c01f24a619cc6a1c17700ee19746a1526b86f248ce06a84149a87033c13a921100b6029434886950f321e24396871f0c8643246a89211192b016c1e480830c86136c26a83af08920dac1f983ee8ce7007c64a867319c249ac6854673992a19cc6a1828904fe46d667c820b1a31350e339801f192a33c49298235019e350c8b0827104f60cf467a913f86a2)))) (q (q (ReplayFast.packedGroup 6 0xf2400f8643192a197491243db80ca0b8c8c9802d02350cae0718ce1003e01dc02d8643086e10c421a8c91065634e46278d0d1a9a352c1868275169a02942c4858f0cb61a4c3cd80e18d5a1b4c393813b027a0f6c07083dc992305d40bb8d40865701dc02d8c91014a0cac67282751a5133960718ce106563422648c43119210cae057832b01c5324607182810e47346c098c6950f121c7c349879b0d5a495c92f81311a750ede61185c11841038e89b83b681c3133407180e121150ede1db8723082e49ea391c72319f20edc11a864309de007c03b8433086e10bc69c8cf11a7615141b892571a921c74645c79b0e4d1c8e39184170836107c20c91f31a2d1c8e1db82350c861c8c2774c89810209fc0614c8381060fb2391c175076e007c03b805b086610dc2179161014a1a4434987990f361cb4393872319fa33fc682837119064712391c07702ea016c05286930f361c9c36986ad0bd210dc2f884330aee10bc05d801f0e46352c6728c8b07b91c8e03b817500b60294349879b0d5a007c11a86430e460c3409e8b4b01b2037c2a2811519811c8e03b817500b6029434a87890e3e489493885451932495c88a43b7803e01dc02d86430e4632246a38c911a8234e40bb8067219234ec8f9916119e20294349879b0e4e0edc6a44d478c86107420c8d469923322439191f322c2458c32190c900ee05d402d80a50d261e6c393801f227e324488d817500ee007c349879b0d5a0c3409e80d900ce08d408a9238a27f019c1db4c918d261e6c393801f00ee32449124c8d81ae068a644c723003e01dc02d8643016a030420b8c8d1a82313469c8177219210d469d916119e2029434886930f321e6c34286ad0da61c9c6a48005001e00441b98375027a3224685830f0b1a087c1f086570b5a0fdc8454c89a3f208a4644822f07f602326a4c3e307ba342c1fd91f91911323620b8723003e01dc02d864302ea32348b080a50d261e6c3939163219233ac6a48c9122370f8c88d4c918cba354c68883dd23f20fec6484d498e46016c00f8c8d082e01dc0ba9161014a458c349879b0d5a352434a87890d8602ec1b5800f002204f41dd8541064e07da675c6930f361b4c356817500ee345c91283db19d535266808d458cba3412675c6930f361c9c3568175082e02bc05a801f00ee345c91283dd061a0fcc1fa83fb02763524649814f009e0272646c175082e030405a8077086210d46a58cfd04f2029434886930f321e6c34286ad0da61c9c67283dd000a0f6c68691f904523234117808c99cb09e405780b500ee0fcc1fa83fb1a8a32348fc804f1a1a48dc04f4c8b82ea01dc1ed8d0d041232646754723803e190c2f885e9074a1c8c8f98577191633e46778cf099171c8c8f991610836007c03b812f046a016c3218175014a1a4c3cd86ad01ae322c04183f1004a00bc061827f022a3392645c6950f121c7c349879b0e4e0e9420d801f00ee322c92f913f230e15141ee8c8387c60fec67991f9190544fe00f83c90c86489464ac30d1645322e1b88c8a8e470e9400f86430be217a43918d4119f205dc64a8cf10aee33be2a285bb18553256060841b003e01dc02d84311a760dc464a8caf9a36495a64ac71d0e3e1e6c3c487270d2a0f7405283fb04e632248fc8d0a8e470f2420d83a500ee08d402d81750e46458421c80a50d221e64396913f195e02ec05a8643022a45d401784f1192932be03b817500b60294349879b0d5a030405a801f025e33946778c9908f632bc1048cb0a27f1a543c4871f0d261e6c35686910f321cb40ba80af016a0f2420d801f00ee08d402d8643075e0dac00783ef02720fcc0a7844909e2068a391c175018202ec05a841b00ee08d402d8723227e029413a82791a0233cc23d822d196200b408a5175815e02ec2fa85e9023247940d44723886205d406080b50792106c03b805b22ea029413a8279246a33cc1b891f904520ebc641822f0e460fec8f39264a2eb016c34986950f361e24356871f02620eba89fc4310182106c34986950f361e24356871f0262346c92f413182ea007c03b800f06e204f41869234803f033c00f8643046a04c4277510f85d60d02110c6430377020c1f841318376007c219843719e204c41108d2d8ba23472110c235018206ec00f843324f204c60dd801f086e33c41109211003e10dc11081bb19e204c413b842f0866105c03b805b0be217a42bb915707ae029409a85bd22e90f5e34a87890e3e48cc92b42218376007c21783d7044234ec8878d2c844344fc0dd801f086e33c40988277015e030403b858d044216f45ae42218a82495c38e82ab0f3608bc3698220a27f007c21781bb227e44dc69d513f882e01dc0dd801f086e33c4098827700b604d405286950f121c7c8b243d78376007c098842f018208d41eb913f1a760cf41a88d2ca27f007c21b85e9086617c42bb81bb19e2030411a858d16ba151489f43d78376007c21b8cf1026209dc2178417018201dc11a805b026a029434a87890e3e1b0c93b81b30a8a495c0fb92751a7504c600f8437037604c41eb8ce1229a342a1ebc01f086e04c40dd8cf1085e10cc20b85f10bd215dc93683d7026a45d4919c5450ba233d21ebc3d7244309c413d8cf4826306ec0988ce12442342a098c1bb003e10dc678842f086617c42f4857702623124919926323f2) (ReplayFast.packedGroup 6 0x39c2c4c11d19390fe68f980cf050a007c05a8431086e10d41fc83e10cda0f6c13c8417050a0ed21f0c01f046a190c66983e11a190fe600f82350c86331467983e1a2ce05321edc17902fa32fc8928cd8876b346c035c05b00f619e492b401f80d6007a187d22d245d04c6864857681c7465c682401f803e106c20f84191a8e2ac468b40e1861a0b4c559401f81c20c3c19d85d10262038c070830f229a0cec6968c7d00ee08d402d8cf5003e02940bb917b1a41007e349879b0e4e007c68382890e09007e32190c91a3e007c03b858d07c210fc5e2430f861e174407083db19c233a403b805b061e1a740ba80a50d261e6c36986ad025e0ed21edc30f01c21b0a1dacd15240a1a62187c0e301c204c468c8d1d1a4e0c3c93d83b4861f038c21983b481c304c411a80e105220d04187924b05be0fe2187c0e3061e0f6c8d9430f9a3a10d48d940e18262038c00f807700b6190c187865719c2492c90b8437086210d46488c4f1a96353469c8d0d014a0c343498b4d0f3616242c7865b01c1195e098830f046a190c1ed865702620c3c1ed80e30e0e086c67c470780ee016c098830f04de0294349879b0da61ab4383830d0d311c1e098830f07b6170c2e4828b01c646dc2aa8d1287b710d41058cfc861f038c68e84350a8633d410dcced0b8504c6071801f0c8617c42f483a50262086c8a6833b0aee17446778cf48437086c11a86430cae04c41ed8ce1003e038c18743db81c604c410d82350c8613bc1ed86c38ba232ba1edcd1907af0ed46934131843646cc10d924b046a190c32b80e300ee016c0989223014a1a4c3cd86ad0da60f5c34c830d041633e21ebc07700b6038c91180a50d261e6c3568217003e08d4321914310d204f406c80df192904c607183d7026231441368cf882630f5c10d807700b6029490a92450516489c09843d781c63464683924505161c1a10dc0e3003e0f5c670821b229a0f6c36181750d391b0e00f80e307ae338410d914d061f0f6c674807700b60294349879b0d5a1b4c1878699061a1a762e88cf08d33007c03b813d001a0a6410e43db8c86450c3b98d26861f341c2e88d1484370f5c0608235086e086c648910f22b1086e218843707ae338406083c901c6007c11a805b0c860c3c1a082cf05be0bac34c83db04d61a84603821b16750f6e1e4807700b6029434a87890e3e1a741ed8d311902491a350cd2108f632d234cc3a51a22343c659837122a611ec35091fd075d0c3e21880c101c601dc02d869908620f5c67080c101c601dc02d8d0b1a0e09bc18743d7874a038c00f86430be217a4391857707ae05d40bb8cf10ba233d46908c4d0a8a10bc615858d22ad0f5e071872318fa030403b823500b6029443986950f121b0c1eb834106760b3c8d2915087af038c3918c7d10e6085c03b805b014a0e942f485f10aee007c65c8b4b0416340467c8d05085e0c341eb8c4896970e942f485f10aee190c67a91431a4e15145a54cb981c632e41058d4519f132e668c865d1a4d31f68b09221067521ce07180c10e4631f44394caf8416341263ec5d124e51c8e07184370e4605dc930472381c631f410b872322b609cc67a4723846a0304391833d0862320492a8cfe990301dc02d80a50d2a1e2438f8cae98fb030405a80e300ee490411681bf18fa32e41368c80997303040718872992b045465a4c7d818210c402d80a50d2a1e2438f8c4d0b8a1504105925719fd3136060887399ea1c1610487048e4710c406080e3236a1c1e071807700b631441874699a4460c3e39180a481c708d4071830f082e106c20f84191a2e150c66f8d4a865702946458692861f08d4321832b061e44dc32bc4ef19210c3e89b832b01c608d432b830f24961a646a0917b1a711a66670801f046a190c27786431a9a34446af90c9061a1a646a9430f80ee016c19580e30502195c89180a50d261e6c3938ce1003e190c3838c95189a342c6788d3921920c3c69d46578656038c670801f00ee08d402d8c7d0cae33a405286930f361c9c4398d0b19e20f8c66f8d3a90e71a4c3cd872701c6338411a864309de007c03b8d5f1a2221cc1f18d5298fb0cac071828119c2019400f807700b6190c3838ce9014a1a4c3cd8727192a342c67883e31a76020c63e4c958656038c1408ce100ca007c09782350c86035c061886d0cba4812383c32b0caf469c071432ba26e0caa1fcc4351a550f8e1b883e287b70ebc0078371022232f21bacc2309ae301a1b9c643168e135c59d432b87b60cac0ba8c91086634e2195c3db01c633841958ce9003e01dc02d8643014a1a4c3cd87270e0e31346858d3919e243242198d3b1a820c3e2c68d49169a0f841b98375061e195c1fb83f921151c1e0718ce1065633a403b805b014a0f6c00f864319d61974383830d0ee716ec5a647079a2210cc68643db81c608d4383817502e60f6c65c470781c633841958ce9003e01dc02d80a5192a1a4c3cd87270e0e3504678842f1a760dc46a4470781c633841958ce900ee016c05286970ee61c1c34a87890e3e1a4c3cd86d30d5a3254057828100ca007c672830d027a003c006925f043a1504117924c99cb3384688842f0d2a1e2438f8ce1244a45946874c9587920cac071801f00ee08d402d80a50d2a1e2438f8c9519e233941edc3db1a5133963218cb908f6301c2e083b2992b)) (q (ReplayFast.packedGroup 6 0x31649078c768293038410d85f50bd2046417d86431a16343c6798cb31a2a0b4c0a490fb2475052668a8c4b0c8617c42f48d0d0aee21cc55b8af916120c2c25584a50cb2162c2c3908a81c3007c62d811901c649642fa85e905f6007c3218c5f18b2319c84f80e08233038c08c8149043748fc6224149803e190c2f885e918be319c6368c77061a16345a6909f22f615dc9298c6a8233035c14280630bea17a408c90a705e5038e00f8c6080df030c013811480730a14157401f8072007c0378373011e4532037c01f010608d432180e3029a00bc1f880c10435007e01c806f029246c401c8235051a0d0416f89ed007208d4146834105be007c65b4373a26e00e20a4c03900de08d4146834105be007c666406f803e0524037803901c6086c1448291074a0cec32b858d2241086e89291890071038e1da806f8072007c11a85f50bd20a0c19e834106a2474417b4039803e1c14071803900de023c3218083046a0dcc10d814d005e039c1f8842f07ae174432d4373a24a086a047c431249501be32180392192020c00f82350d32038c01c808f0c86020c11a83b5029a00bc03783f0811f007c11a8431044200bc87f91ce807300e41f08ce10d2a190c03f8235029a039c892808f00720f8467086950c8601fc11a814d01ce00bc8928373003e052467083ed0b1a46821f6c0651aa235842ae83ba87c3038c1da864300fe08d40a680e7224a0f8410583ec87c332d408e8c9e86e700e41b98ce10b121a521d2cd1f1a0e163469343738072038c10d837300de1a721b9c0e30072086c321807f046a0534073802d224a0dcc277803901c6086c03f91250c8608d40a680e707da00e4071916104364494321807f046a053406c83f9074a45cc1058d1f227232d4350807b22b90dce06084388437007c66e85d1199500e61b9924b01c60dcc01c821b00fe08d4321814d004200bc1f08cfd077e155468143e181c60dcc01c821b00fe449411a8643029a0084073802f0cf233b41df421b803e086c662403986e6492c1b983e1224a1a7407183f90c8601fc11a814d01ce17241458039011d1a7600f82350c8613bc1ed43f9846a452c643403986e2108403d8c510c8601fc11a814d01ce449402d80a50d261e6c337865700720fb6658811d193500e6321807f046a053407380d900b606cc00980390416327a1f0c3732496038c1dac01f239d0dce07182350c8602d421a83e1224a0534073867901c6030405a8643046a0f840a6802d045a0fb40739125003e10dc1ed80bb076a07fc2a0837287db488c90b8d06876b02d4321823501c60f840a680e7224a023c20b80e318a2007c21b83db019e03041da43e1803e10dc1ed80cf086a105c0608ccb19aa334c13783b481c7007c11a864301c6333c8e9807f0d85038e1fc82350c86192c07183e119c20a0434e869501060fb41f8926b22790f86071801f046a190c38383e1010643241f88cd3005e05321f0c3f901c608d41f0869d04fe1626321807f046a053407391250e3e023c321807f046a05340739125003e05242c685888e3f190c03f8235029a039c892865a8e0f038c11a864309de0fe4071801f046a190c383808307e200bc87f87268e0f0fe41d2916101c6007c0a4823522e61dcc34e827f24ba01e490e864300fe08d40a680d9224a007c1ed8cc11a463414169915d018e1c7a34ec6430d391a5600f92428d2301e48ae4439845a1a521f0c01f0292337466288692209038e06080bb016a0fe400f82350c86038c1f083db0e46338490c8691224a053401680e703fe1c1c670801f029210e42ae8d131ac216346aa4723803e038c1f083db07f2458439143e1818202d400f8149046a311c8bd842f07c216346a54723818202d411a86430d2244940a6802d01ce08b434a8707a19219e633c8cba8d2b007c0a491a10cb616340474691819e105c06080b5003e052402d864319a63374864910519aa32648fc822900f6330c63f822f014a00ec1fd91770119038e2fa85e907f21c8c892806f0176190c05a8235029a00b4060925b232501be06080b50c8608d40a6802d045a039c892801f029201bc21780e302f2330465e858d1965038e90c801f02920dcc43980e30a8a196e660811d19550dce067841700d6023e32d8cbc80df44942f483a50be215dc06080b50c8608d40a6802d045a486407380d9005e44d40a783c9019e105c00f814900b60f6c21c83ef07e61a54037920900f2029434887990d0a1cb422484f106e6086404787070b721c7e8a58c928e0f190c26b8c048d2b32fc08e8ca880df48641e480cf003e052402d870710e601e405286910d2a1e643c4872d0e3e112467d84d3198201bc68248739a2a15146794707a432033c02d920d00f21c1a391c01f029233744398ce10e4521ce00f8cdd029233144398723a20a10bc3914873803e21a664c820919851dce00f872799ba1c8e32e8cd88e0f029434886950f321e24396871f19a116262c48cb287f30fe400f8705a3a6333c321807f046a1b0e0a680e7023a328a34ec07f029a0084336c0d701850fe614280cf0b92007c21b83db086a10c420b80b507f209d4142866d003e08d4321869999a644940a68cbb01ce19e608e8ca48cdb007c11a8643076a3354892814d197a039c32dc11d194d0fe61fc8ce1003e332432bd1251966190c03f8235029a) (q (ReplayFast.packedGroup 6 0x1612631c0ad01560cf212cc25b04b21952630d1910f39317e1bb90bc98bb00c41d14c5b88f6044262cc02303c9315e0e181ec98ab0db41d842618e2a191a12ec2610ca60972628c5a30ea5313e148833c989b1cb42244c4b809a034c12c8c4982da026a623c18d23350df63238715068d0dee1be837b0bf92e0e026825b0816027a3d6c0e502291aae31b858285f3012c0b486aa85e30bc42f782f88f571b5c9058330829301d40a447a98c1a437a035c42100d51e9e1bf90b88f4b01e43d547a3819e47621f1c07b07c510ae13c842a8f4301848d243b980ce0ee23cdc05121891e665c190688f2301d49324789803e427a3c3c05103c91df61e990be8edb190c85645238c02148a292c6010a4904de03b8136811b01d4046421f80f2087a09cc077027104f603b813c876301841d8408980ea02221efc07b07bd0ebe03083ae876701841d9413b80ee04ea0fbc05f03ed044602e811087bb01ec1ee408b80ea022a165c60305950b2630182c8859b180c16642c78c060b1a111c079044518962ff86248c5317fc31445278c02149a28fc6010a3d148630085208d531e4435447638f221d8a39ac7910e691bd63c886f48d9b1e4436646a78f221a9a3acc7910eb11d4e3d087868dbb1e8436e46b98f421ae2009c78900251c963cc921a8e2f1e6439247158e2e1c52381c7170e051bbe38b86ee8dc71c5c37146d18e2e1b42360c7170d811d463a987508e831d4c3a046bf8ea61afa3b3c77d0ed91d963be87648eb71df43ad47458f5a1d123afc7ad0ecd1c2e3d6875e8ce31c2c33847318e161cc238dc70b0e3519be3cd866e8c8f1ea4323479f8f4e191a3c3c79f0c8d1e063d286468e8f1e8c32345e78f0e179a3a2c7810bcd133e3a284ce8ce31d1c26740138ce2004a337c66f00252d2e186817504ea0cc259dc06523252c2630191c095f302048684abf80a2432a1f4c08307d1028e03e80a2813f01f404f41fd80ca07f21f5c08307d50fbe04183ee840b0194102420180ca08020ffc06503fd080e0328202845b020411642278102089a114c081045108ae040822a897b190c25e44bf8c8612fa260c643098112ee32184ba8237018c08d409d80fa027204dc07d0135028603e80a0822b018c08a414780fe051a0a2c07f0289052e03f814a8777019c1dd43bd80ce0ef2558c3d504a527b604091c690e7007c8cc486986fe42ba3b9c06520dd1d2600f8c728e57007c6384727803e31aa391c01f18d11c7e00f8c5e8e13007c62e4707803e3162382c01f18ad1b8600f8c548da716bc32a46c58dd61b0e3be86e08d630d9432a85af03d11aae069807d013a026c0d086ab0b660c6412f46ad8302466a355c0d300fa027404d81a3034216cc12c909a8d4316cc12f469d8cd21a6618c90808d2f16cc2064695830a13ec0d1469389f606921dfc067077d1a1e0c284ee8cf318dc24e465b89f619660c284ec8957430427643db995a1ac2187c7490e110c2e385872a84a7087488480e084370d4464b833c829b1e6435540e1829a038400f8c6d18ce01ec0bf913502c2053c8a59125003e318c62c919f18aa315c137805d02f200fc10d80890d0e1e6c34983da8437007c1178233237e31820a6c21b00ca0384892807f0c8617d42f4817f029a00b48c982f506c21b1210dc0e1224a17d42f482fb003e319c0bf914b025e1be4892821b043b007c632421b86c20c3c00f864b18be31b462c82d307b2104410e8abe81c30384670825304360a3c2e2855719b5094e08c865b061a19640708ce1003e1934321864b18c60fe418584ab16260a5c4ec8c6504be06f412944ab803e49bc84f430b81c21934324836904a6006c670830b01a601f400f8c6300ca1934321864b051e094c0de8c5d04be08c404d89d903263be484f4253803e12ac635828f00ca190c0fe82e32372316484f825318e50c2e00f8c6318da1934321864b04c6315411989e113b21044185465b81c23384071465981c2035c140858b055d195e0c080c28b17007c1b08c648b1302ac05784ee8b0f007c6364543803e31d2255c4350a8510e6040908881c308d4070811887af0a2c2e6421d86460f5a070c0e1043a0fe61d283f18ba20f8210ec0e1043a0f841458081045a06fc1f6c01f233a317a10ec01f043a31b21f0c01f18c5029634b80a4843b038410e43db88324652185c3d913ad0876628817500ee007c62f8c6118c6017c0688419061a06cc05286930f361ab4369821d045e08cc1188c5518ba01f4026915501a6315c04d80dd029e04da070c01f18ce03840c2830a87af190c55c8ab307b22aba1dac01f05a631621d2c01f18ed0c2e07080bf23e60c2a070c0e1046b007c62d40e181c2046600f8c6681c301dc08c80e1010209fc114822f23f232640ba801f18da007c63b842518be017c11a430b803e31dc32e8c728233007c62d80e1240e10d400f8c6700ee0464070808104fe08a411791f9193245b46a1830a86e7004c88f86888617007c6368235803e317c62e8c5504f201041fd80cb029347b404641198232333c92c83da8233496464840e1803e0464070821b02920c2c6338643046a355c32e90fb1aa508d62fa85e904690c2e00f8c670bd203842f885770292086c2fa811905f60c341858cff197a355c8c382d3156d0c2e0a480e1043617d42f48119046b0bec186801f18be) (ReplayFast.packedGroup 6 0x3b440138017020e354c7604ed1804e005c083883f10160adc16486ed0cfe1afc76884c70996212c6a9884e9da33b440968071108d3b4624290eb02b604cc4254ebb8c32043c75d82d89d83331c059802903fa0af4040807f22720b2437291351d76043c16988cf02663b4275dcec1061a3aea89cc07f104e208c099810f1d7544d615e86f123220c4c09988cf0f0b18643c248f591ea32be041807f195d3d7e26186469ebb01f4040807f1cce3d741198f5ea24b01f4040836104b9331e0588027023515362a685fc98c3020403f8317198e3182891c5a104320c5c2c991218ece1bfa3bdc77b0f01447e3c0875b0a3d446e193884aa22b098c05980a7055d443e00b802903d51a063068680a1af435c3d850cb8dde432a340c2d90c461a043cb51098b422152882c2b721b91aa635487b0a1f702cc05382aaa1bf19f43c050d18bfe33b2865c7970c49431614381c503fd42fe140909ea173013c04f50af8b4208643ce9191062142b632481cb839607342fe50a780f209ac8ea509f837a07fa84dc0d721170d8415350898c1e1982837c0d720d3060c0615063880a195282bc0d71ffb06140614f79879e408a7acc43507793d561b083531ff93d3606f817300ba45248b8915d0cde468c1d681f69e8f168c4484f11a3561e2a787c5271e07421431245258a0e149277ec5d31d9f19f43c94cab99563b3c08e81231eb216347964ecf9dfa0484760858d1d9d3bf6772858d1e053be672981211c793b268f584ae9d730bfc31e4d55806e0fec0454d1f89520f72346c2330d19343e1e983cf1e991a36044868d08a11e7e3a8879e8513020414480c29a0f0a340fe4cfd81e643f267dc055006533ce30f85fc99e314f42d785b1014506c613581b10462087a483c18701da046a482c42d19f524063a087b50e7e1d9c2dd859111f3176c32f42b184ae035404f42a9856202b415448eda1aa1c4246cc25f04c6058c12c823501c60c3408c48c585060d02458d0770cbd2246282852090eb1c2c3aa47db89ee1d443da476f8cce195218ac0e7028905762dd866082130c543b788750d7e01d408487db00ee057243ac1090fb633f448384cb19e10c5603d80791209042618a81088dbf17dc29b4315862a23b467e89070dbe126c47c46df890a01dc03d84c309aa346c8f4874d09ed0c5667e89071a0e190c36f86550cca23e4333889110ea01dc03c8323062a1c0c3db91c311b120063b38d1c8dbf01d403c85990dbe24042d88d1f10021dc43718d0e8dbf1b7c2d988b1118933c647c849b021122c621f88b0905f115423346df900218042cc8d5501f233f44838cf10dc6191c67988f909361154233882f07161b7a678c8010b3233c2683c07700f20c74400882f10ea0adc18b86ff0d86169c6834d559aaa23e422188b09aaf0c8c8ee83149aab33f44838d53893643aa6a6c4370b9533ee1bf83be821333ec0844d4b8a3e348e3ac876a920b347448246df8b5601d403c81dd04861b7c86a87590596178c2924cf180ea01e467848518c061e02084c8b121d623b403d807508de11a42258d2311b21cf43a0861109b61b3439a87b5091e1204331810911f213948318eb9087a101c46241098bda33f448386650c7a04242fd85ed19fa241c18f810f10a20bf417d889103e201c414e82129a93135426184f69a8f1e340e94d458b3a33a2691c07700f6112c22a8d2311d912ce26d84b29a3b166c68e4d4388aa11b26a0c3230629347e03d80790b32347a69dc1d323ae17fc69cc5a50e8d34b622a8d2b873611b2694c6690a01349e268865e99fb181c312878d239633f267dc0f9105e33ec43a4d238966136c46c4cfb99f6348637e90d52391347e4828d1d8b76165267dc07700f233ea68dc4d509613466144833c9a2f04142364d158a2614440194ceb899633aa689c4550975344622a84bc99fb01dc03c8cfc9a1f0a641204d0d80f601e42cd85949a17335c1a34d09833606540614d0780ea01e418d831d11222004682c29b0481340e3b387809a031e7415b8cffa3220c5a67ec87519f720bc67cc2b7062d33d60df822699d301ec03c8ce899e7166403d807500f2132446285b30b5e200448289010a0e165c3b886e319e307641214cefa3ae1daa676cce70c4533ae03b807502b933a6283859699cb01f49244cdf8032079266dc6530819179e2a487650bcd3366027809c99a3320c0dd83790829333e02881ea999b333c0b98ccc999f333c787817b1ef1333e0bc817502fa3c42666c17702ea3d1a665c18701da0512661c5b30825330605780ad0b9132fe073817f02c2051265ec0cb008610040464cbb81ae32b48b54cb983020d540d44cb789fe195265ac18d022932ce24f84e68acb107420d90568abf157c2b285fc9963127c2774caf88aa1302656d15504ae329a655ccab023a048c7aa4cab9d92048477e438387060e042fe4ca980f209d489d4ca786ce0d7c32a4ca586c61952651c28301ae0d541534c9f8f0e3276016810699370d6c32a4337831a0a0c1a882e1066d32662618746992f0a14155465780c6195a64ac0bd0341324e14191f499230c340ba8136990f0d4414182ae98ef064463b4c8186da0eba63fc11518fb00bc85e4c7785223be263ac433077931ce1bb8c71886642f2636c2b7062131ae200808a98d30b3c19b4c67874600c40f54c658c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x44ee05b80a903520c6c0d148b19c163cfc08e8ef08e9722c43a5511b8b9215d2884c067205d3fde2de865e9fd70c948708fe9868a3e5638a87b69eeb005401185af1ecf16cc0f64f61a1aa1d3a786c10f11393aee05c80a9055d3a9610582091f253a0e42281f5115d39be03380651cc7143c2b94d93802a008c0f54d4b830e0452663c01d004a00ac018907108d5318620c83f507ba0e44394c7190e5123f621a83be8d67157484f44b5817e02bc0d4413786f20fa2044c4b521f9000e0e381fc80030c341198003026e0004006868c80071acc8a786d90d161e94001808891e312a409e468d84d61a32475c17301be044246fc3870bf9236613981f6897f04bc1ea84be91ab1e043b385908e7f1d9c39f48cf9db63b7423a8ebc80df018c037402980ca07fc01480c290ef19a4861486d8c3a15fc31c48678bc60b2a42ac5070a3d212e425875b0a42176c2f1862521e20b2a425c6eb0f260b2c2ef86248ed3166c26a884b0bc217743b48590909713542cd89011095213e2d185bb0a0e352c2c8484b8986135425648498b76149428387550ebe164241fc5b90a1a1642416c31d0b6602641314827864a0d1a405c04f014520261b482930ba5201e8148e0f078a40ca401c60311b11ffe3ac87788ff3186c3f3c6670c751efe07c82ca894b1d1c86a82c6847308e42528881107e183431287bf0bfe1fac75d8ce68f7f1f9c437819d0f92131c3df47e789861efe657886c894b08e4252886f08862172252c49b0f86199c433883f198e02d4059863d0c3621dc2e6887d0b82043c7a142398f8612943df866904721f9c24d863d100e02d405980b10c36200c2e683410b820c9c80e47e78f86067405980b101021f9c3ef821906820c9c7f347e78f8602d4058807f0fce127c09984ef1eea1fe410c84db11bd1fe6040807f1ecd1f9e3e187f90fce086465788f08ff332bc88d47e7816602c404083411fcd1f8624d863c84731efc252823911ea20242d3819d0fc20af409984c7105a24323f2c23b1d051f160ec85268f7f1f0c3df87c5016a02c403e808100fe32bc3fc84e71d4a3dd47f5830d046640641aa8ff68f8b32bc3df88cf09aa23523dfc7c509a21efc041807f097d1f661fd83f51cc51f5613987248f8b12943e180b5016602c41a084ed064e40623dfc4db09ae239a252c4a51f2a213c3f3910909862124269880b0916180c3cfc79f09ed12963e18f95033a1f1409984a50fcd08e63e187bf0faa1f6411c87c5195e212c09984a5810201fc7b3821910a908e666387c30f7e1f543ec860d094a1f9411c85a7195e209c041807d11fa3e34209838b07361ffc47548fd8bfe191c3778d93239108e62ff80b300fa0204014807f098e04cc15e8f671cde3c3411c86470e060c4c16981fd1ec91f963df87d5198e1f0c3ec84a5057a17fc03e801700fe16643f284c70266191c6308e6f1e1a1c0c11b83131ec20b4c8d78f648fcb331c3e18caf016a00ac46788a7217a043c79c87d78792366a252ccaf0fae18343e187e50bfe020c040807f0fbe08643128f671fd21e3425287528fff077478747fd8f1a18923ecc19d109e0af40ce831b00fa01fc0b780f910524724372919111fa086419383108fab1efc3fe87d5195e17fc3ec87d70986189c3c687530fcb16843ef47d9995e17fc03e807f063605bc07c87ff09861f94041807d0b3216b420887d88fff17fc41391390c4d1f5627887c506361f523fec7bf0bfe132c3fe91090f3a32bc39c884b02661e3c42447fd8f7e132c2ff85a70fcb1d4c3c686268f7f1f9c3e18cc7195e1ff403f87e50f7e04cc786810f0ff11f962ff807d00fe0c6c0ce816f0ffe03e431387e522731e3437391c8a26b0b24892c6ef0f2e188a858c5990ca93e56657884a9f1b133426388c09f1716c432a4f8180fa0204131825d0b62443a7bec5211ebf1d6c3754f5d856a03fc1644ed1856a0b22760c07d00fe05ba75dc5a110f91f562ff91091016213c3ea91c90dde191c65784c31095364e65780ff104d34f62ff832718a523668588b0891931e343738b088f871f0c181482d8432318240ec60d101f17fc69e47d98b4223223e1ccc70166020c00b80290cce07f43e1831b06c20d4c0ce80e10fb2364c40788d903ca1f9475d81d9105a195441485af0882207275dc0811d8123661a983610636020475d88d89b27020c18d835301c206741b0866700fa01fc3018caf0caa05bc2cc80f91b263aec3f587fd0ffe472426190b09d77005c01491250b6207aa6c9c599056a180c00b8029045e079416486eb0dde43543ad8d931d76191a760cf5d1d820c347c08dc104163e52760cf8b1e2a0b4c7be4ebb81060204261886f03ae3d7447e84a504323e326c9c5990c06239c0eb8747099223042d788eb11e2208e283852090330f6425647d9907e202c4278603056e1f5416486ef010603846578655109616647af47d580fa01fc07c816e8f87331c3e187d50fb203fc40547d9995e03fc407882702661f6408788228fb301fc6c9807110311f563e287d90faa043c86d87d08f87009c00b8107198e020403f8ec10f8a1f243e182bd05921b9437887d5057a3aea3ecccaf0fae02d4058849b0fa21f5427387d900e2043c2698da49d833b440138017020e02cc01481fd198e3b04433810f1d7e35f410583611d853b0605380b10346) (ReplayFast.packedGroup 6 0x16401191b7241232ec3938e171b42362c65b817b05f210746b98043019610048548df704da052411782331b13089c6f44cbb816e018c3c483c11b12367c0bd8cb705f2126c70f8d710196379c0208dc30a62161217cccbb22aa094417c520980e2388c903c067240b38148fcc3c11c0547b613691eca3e7018c1e08d9e8f13134405d80b700c6009401086430e0e088487f847b0f1223328f6c2731bc5476643b8306a36f01c4711806700ca376c1e08dd8996f476465b516b847602328b3c50f0a6d3b6e3c986289c473b6c1e484f51c46119476d803b00c635f423d843f1179388e27a84651c453bee8d08ee39d76326e1b18c9a9c470e6c76d83c91c46364463284f49db7388c27a916700ce362c77d863700ca3b8c2c2853304123b6a8b4c35d02ca06828b3c46509e9401e2de85469c4713d4033846511a336141e48eec89eb00ec03280231c46459c8b4900709ea416c4688dfb1bba0f0470d9199040e3722468c4f520b61344238916b22a513d603384d100c638946d08e2909ea11cc468916b8a0218cc24c88e0a00f0f241e98067236a45ac0119007079e41148cc8207236d47ae31290f10591479e7e4820b1fe9474e05d80b9004a08848d8d13101c13b3e76781d2a2d3019c8b483c907a63bda8b4c0672362362a711ce2322cf019c8e983c907a640b282dc3c9078e38ca711c03b1c460d8c75d5055a0920f4482d4eaf878a0f2c8274e2389a202dc05483610a0206a201dce23079200ea47fc5ab03ba0b340dbcf5f0a4d00ee0db88ff22ce388c8b483d322d6019c8da801f0172018c02c8025002a008c8168f51079e033c82291991f5a476401d86550a5e42a41d1900707e6418c2d9840b04da4154757841923d546fe149820b1f7545a61e491bf00ce04848b451bf80ce018c1e98f50a2d313f482c4e23a2ce23fc0db8067237e45a48e991e71c4a45ac71483cd1c2e13f40338023233237140318da101720164012801523b2195429790a9074637dc1f99063081616cc068826d1c4635cc20c804123d708ec8f2d1e50291479e8e980b900ca008c1e38ddd1c660f0470d91991b9242a41038dfaa3cb04343fa51dd9e22074a8ecc021002a05ac08351d380ce38141e38e08a3a338a41e18e1ea2d302ec05b91689ba30194136826b1ba1473e05c8023045e089c8e38d67046235aa8e3c233047636ea8e2c88705361fd28dfc0671c620f1c7135167a2ce06dc8df91c50782119470e51c589f623fa8e0d23d01c5379e20d80592382379c03c82730e4a1a142c280bb0152009400a85af0b6214c404f83eb1b8635c470c823707f602328e0c0b90046089c2d88584a37f459c03388ff09f6389a8b3c3cf036e459c47f51b9a24a47228cfc5af0b09459e2328067079213ec82348ffa33e459c1e480bb016e23fc2768e30a2cf467c8dc80bb016e019c47f905922ce119a8dcc1b700ce008c232916b237223fe221910911fe123446851b99c4a46d48cc8209236d45ae033806522d63f5a8dbc3d31f5946d61e9905a836f06dc03380711b1506de1e481b69b1f43ac27741b79b1e46d48849153093a36320dac1b7036a1d128dac4fb23630f1c6c651af8dd61b3c10851ab8a0e167429051a78a1e14e28d2c5850b06143c29e51a1817202a42c285b10555467e884849ca33b141428f51998a66333a2bac6e7059915c62ba85eb0ae1465e2998d92a32b14bc32a51938c0e197a8c4c5b301321052879c32321e545ee3c691758dce0b1a8b2c1db161144e689c8628a29b07742d585268f7701d403d87bb1ade101c703511d91ee3812426c4431099442605b88af2299407e0318da69e4f019c1d58e28894b075c2d084a48f8b16ac3e24e6f879e3d22457c06322ea22bc31b862b00ca39bc17b82b30bf60bc488e831f0cce121405d80b709da3c9c454889d102a2164301861123861ebc3da91cb0ea20c4c87c812f0f9e0c6c32a84bd0b32228c7bac4c323053c9e88483c91c1539be8ba88af0c6e39bc79383c9079e019c0318f39203e04742328eec9e4f39bc00f9175115e18dc33388a9108a22740878f2722ca22ac8bd831b0caa3dd48c3c441112d3dd640a80631eea16cc78c81dd0fe145ee05b80a903453c9e03280631e4539be4578e6f108a3c9c44e4e6fa2ea22bc31b84431cdd3c9e08791750c6e018c6cd4e6f909a2344031810f1b3523de1e483cf203d22be45787e78c3a0bf43f348afa2ea22bc7939143079201946f0862f002a008c47b8e6f03d6373410383611bfd23de8a18065079223dc6f0514380ce01c47144f27a2864424786c3c91c6d22be42280631e1a01944578f269e3f3e2c0f548af902a018c00a802303ea22bc30d8e6f115607ac0ed8f1ea2eb018c8a9917522a243a44229143113a043c7ab5175a2a6450c8ba5177853a37ea8bac0671c620f2482c5173853a0d2a8b2c57922ca23de22188f69e2711d47894fbb80ce01946ed8f839f0608347dd516b80ce01941e383d31bb5459e22a84e6a2cb15e47415163840e08246fd51619ebe0b1a1b6c36d0721456e10581231dad45666cc811f1b05455e032806322ae365c0918ebea2af0194090811f1b01454e8a988d1092a22728a9c48b091e22a247bc84d03ea23da6d2c06700c638c46d284751c4d454605b914d815206a28a5c4751139450e05d80b709d944fe0fb869f0221)) (q (ReplayFast.packedGroup 6 0x9400a88bd07d238641fd84a9196e36bc0b1809c8f7332ec8cf84ff0caa10541ae8f548d63127427ac63709e90c0625e81ba8223356c32f4059855a0f240238059022202a4012801523a6454489d87f506020e8c32a852f0b62027c6bd430186c2474c03280150046195420585b31ad235b435882071acd044602c82ad07920d24023803b23a613fc08883011af646fc205819d1ea90c0631b9197060214bc2c243018c6e474c20d80b70152019432a87d506ba06847aa831d02ca35a46b38d6d0602473c6b28045035e034413682cf0f723d32088c34909fe011c15683c9004a00541d1849b0f7a04446bd47bda3a602a400a91bf013e06742d88f5482230d2401280150746011c8e982ad079201948cb852f0caa1f541ae8f551ad2359c1038d6c80b30ab41a4803b01b6011c01f8111109a126c012801523a613fc27d805907461ef429791b68f7b0f247178f0d07f611ec45e405989f6032c042807508360f2405c806500b2008c1f984110b66089c3de8de11c5e37bc786837104e636c40bd91488f7b01d405c806500b2465c85488871ba637f46fc8de323da05ec1b887bc910f01646e891c723c9213601280150046474c8a8913b0fea0d8432a884d074616cc3588c65079201943eb484d8792019429785350faf37846ff82071b99044602380bb004a088408887d7227619543fac36522a11f5e05d8025080a0faa088c03b055a011c1a480cb007e0f2406d80bb004a126c3eb84fb1e1a11ec08883ea8faf0d2401d82ad008e126c01280bb0442117c065803f0792036c032919709fe13ec3eb840502221f5423d8dfd1bbe081c6e547d7804a02ec11080b7015200541d183e90a5e12f48b486548fab326c1834111804a02ec11083f3016e02a427f84fb20c60d740d0814f02ca022c1808689059e457c475811102f636d23e9c4b7028d1ef66d891488f77114436c90a6869300ec08e803b023e00ec1a480f908dd0d2601d80651bba011c07c80b701520d240d483531c260b4c032806308d221341b9c5ed0bf60bea1a4c03b01f2011c05d80b706920d946c7850086930ab401d80f9008e106c82d80651bba02e405b80a900b2009400a81a1029e0d241b9864f215214bc6fd8469074609b4068909707e6102c8e28d77021a01d401f917886e70ab420d905b18de01946ee872b0076036c02386551dc618cc27e8dfb1c6209b4068817b08f61ef447085d122ba0b4c6294349829e106c0328ddd01b602e405b8059004605b40b2831d1aee36cc1138075007e032c0b98ded04e606cc6548f4d18d2384a023c03b008e0d2408e811f1c110d2602382ad00c6366c1e58f3c808f0ab403187d700760ab405b80a9023a481c023847b1c1613ec0d488af0939011e023803b023a087415680b70152106c70683491b7e0dcc8a881a109fe13ec705817b0fa60fcc3dd87d50caa14bc24d85848fab053c0328dd501720164011816d063a35bc11380cb01161f546f247d389f613fc10e80bb0172009400a80230746117c29788bd0caa05b40b2831d1ade12f43fa822707f60fa411b8dea86e7019401d811d1baa0d246df81af1c1a011c01280150fa60dcc1d1852f1bcd1f4e01d819d0fa603fc40f4373807604741f987bb01b60ab405b80a900b2068c0a78de7081610146b78e070196022c1b88372869300ec08e8fbb1ade01d402380651baa121415680b701520164012801508363834065853307460fcc7b39151034213ec24d814f1c16221c470808b02f618a434287970e4a1c54136827906913d9e00a80250076047470685330746008c7b3821d1bce0054011887703d9379e032803b023a375410e80632276379c32a4fbb80ca00ec08e8dd5043a02dc05480631f75011e032803b023a375410e80b70152018c01f8047008a35bc7018dbf1f77312c5c1865509fe06a46f3c35905e23804169884c855b0ab401d806300ce379c737c11d1e71379e737803b055a3eec8a991971bcd46fe05b80a9002a06840d1809b013a102c43b5153823a019c0318f529cdf0ab401d811d00ce018c737508b879e41227ddc3611d753d5605b80a922a2068427f8f2782da19526f3d1bf00ce3eec6b9c2091f2d316600a8c58855b019c01d8e05055a35ca6d8c079036619ba6b9c0671bce38940318da101b63d548a8806700c636841a98e1102f201946ed83611bee09b41698f2701a210ec8ae842b00ea36c40b18d729eab019c6f38e2500c6368424d80db1e4e06741834f2780ca019c6ed80631b4202dc05486950342389c1b0835302f637dc708826d01a20b4c20e87bd22b9379e03380631b13047c6d042ad8076019c0318da1055a38942398e2701f202ec05b8d8e855b019c6f380631b4238143938025002a043c08684ff09f6389c24d91530caa0ab42d985b10746161465d42ad883a01940338ddb017202a48458d8904da09e46fb8f5505593626902806500ce376c05c8059004645c48d18f271b11481605c8067004601e46c4508b817202a403380d1211637da793c1b304e607dc2a085831e4d1f563ea8684a36f19548a9c35d060d450e2f684689c4714dc6f4c5f708d9379e0338e0500ce454c712849d0c6e450a01dc0711c46019c9028e2300e200ec65dc0670cf338a427ac3c11c3d00ee27a803b0cf132de1e08d70807701c471184f5007602e405b806700c6) (q (ReplayFast.packedGroup 6 0x130c5f552918912124c5dd521189aa4842947c4c909862f9a33dc0ff0cf54a3630f85170bf94a2e26d84d518214a269448c25098e2672944c4c30996265a943ca79098a2a3a942c07102594a0e941892d098e2a3a941c4c3099624aa940cbef098a307a93fd0850c4549ee1c78f02a4f3115423390eb06f249de02983a2a4eb03e47685273a4a61492938ca9f099624d2937d26f130213244ce526f899a132c5fa526d9da203e4875526ba4d629e4266892ca4d713242658926a4cf1154897c05500a211b2844c5c1107e44bc8444f038b3a3c0c42a5223a446188a859d0b310a949863779260a4cb1704307865ea4c7136c60552618bbe0b1a92fc0d30135497630e82fd05e549661d5848d24b2188a92dc70b0f1549663c987650a8d422e28685c1211549560ed80711afd494e7af82cca49b3fa48e65249810a09128bdd17b20e5491e0ee88df856a0b1a1c2c38511bd48f62ce923ca48716842cf89b0a48310c4061523fa47e16ac2d48a08a47f28a42d68bf6a47b16842cf8a04a47710c42bb52398076211291bc04d013948d67af82ca8cf70c9433d4ced8c0633b2919c4d70f3d48be1bf842d07d548b6283859d244b42cc290517b856a45ea46ac5070b3a2352911c78d23d241b2910c61b0aed4876099896ca437442c3115219a1e218a290bc61109b6460a6bdc0830066041c6bd5215805e06ea908c4d71805345e1ce8d16a41f0c643b7520d8bfe1804551520b8926123460748bb807622ea904c03b11053d9e1928f66916b00ec45a5207a34a14fa6bbc60b1aed4816016802f045a03040dd519f817a02fc8cf51f383120cf267cc12f19f147b607c82c8a3cb199432a51d39942188a8e7c75f0ee9473630983250cc1471e07c812f02dd47161c381ba8ffb143430487830ff944163019104a37f47248dbd0f103a546d6218828b233d07360e681bf0a71467e1168031037531a63048c690f21465e7fb8f0d9e1a1ec28bcd17b0c5119ee33d8ed0a2d715e42879150a2cf15e48b34ff78c1e3fda8b4c5071035454e7a385d3040e15228a8c61b0ad944ee86a82cca267043c86d510b8aea1e3287ac4db18193de67bc8e08a14f00740f5484b83b6212a84bc0bd0351072667c81c916113c467888622a1170eac2a3506f8b76044282dc32316b5415639a847ea03f42f42bb50078b76442a7ddc05508293e0e3b387b30cc13d9e68590729eab0e7c7a6c1e30a793c368eb81d29df716f48444ee382fe030a757c5e3062d37f60e882cc9a8f1d4c6a34df98b46191a40ac03b102937ae303880e9bcf09fc15747cf80761f3a6efccef1a39374e05680ab045a00b40a24dd1837e07aa6e5c327237636d68e686609b63168c61f4daf99ce18a26bbc48919d9352e2d1859b154100061378000995305d46544d1b8c1e401a17cc64b05f121262ce884898c30dbc630468d81921a32425c5a3109501ae067806a9037168c40d41a781ae069a65cc0d719713376020916a99ab3abc82a47698b761da2478c17711e124062cd890098d7032c6354cd3850641ba259c44d09651e962618d1a884309d43d243e388420f8a3d0c2770f41314e2ff8c52915f015445747b988321ee2275c18b09d51f4e0c587d299930a1485445258b3a1492662c0ed1a951e462cd883e8edb0c9487040c7818e1e4200fc01f0ed9042603b864300f633548648cd300f233246708cc5248a33742f885e90211052e321814b005e44cc05f81bb031203823c4c0b700ce1c9c32180bb0f1213bc3a446278bfe189a044c18b011122de2048251116e35dc04f4d8f99060fac22a8d7b86f211b26bbc01b003a089c06083ea9ad301dc03c8cf8916f02b4057822700620faa402c4370516030a084c5450aee0422121c241100a090c21f88b69a0703e4166480580f601e44028d1c99d306f40fe48058b32180c68142438c06166403d8079048616bc4638d031a39090e12186030b32240c681807b00f23472121c599048620142d98ce9118d090e2cc807900ea077412186e30c06191a402c599100a33a667485070ed61d6440dc1db0a41090640b8241087e206a120cd69048135ce23385ed0c7935a62d982990fc520ae23385ed0c71090641a85bb10561f8c2cc807b00ea01e412086db0ebe3472415c5990b6220ac41a8ce9225a1ddc2e94d6583b216ac4484d5b8502080a65dc02d003207aa624c0d31891069e1b081a6996f06f41004c6f8b46147a634ccef0c4531962fc857291b306cc46c4af98b3616942d18bf6921f187c1dd48fd8792422a475c5bd0b762f5245ec61f0a1e15b23bec8bd0efa38ca45ec3c923691ffe3ff85d2811303d404448af848e14cc0df81e8910f062c18a484d8196107c0a447f5898e43d23eac5fd06f61ef628b80328223181c08847b986de0fd41ee46b18aaa23f22e2c1c515f1170e7c1820b1ae513ae21784b709d513d627a890f03b6246a27ac1d703b224ba1f4c5c3018217121a4c5bd0cc21ec437a876305ae178c2a442ad850207fa023c1a310ee068201dc04700760ab41e48063078e368a02cc2071b29011e01d834900c6407c1568059008e465c6ca404780c600ec1a480470e0e407c31b8efb1b3201941038d9686930f241564059879247ca01dc03b023a01641a4803b008e0ab407c86b109ea474c236845509f60f0470e847b0f7223341e080bb0152) (ReplayFast.packedGroup 6 0x4b129f6c07d0106104a9f5ccd51c654b7e482840ca50f4b7c94345118a220e6429b4001819200029f4c323148d4f9e2fc85eb05e94f96248849911414dae303936a8acf159c2fe53e38c3e15ca9f0c4c91aed4f7e22a845921f94f761f780e0a7b7144c0f08538839b07341165097815a425a9ecc17f21f94f5e10c823ea5bb4b7451341ef87c207bc37053d5856e4f2a9e9c39b08294f461839030a077075c81d53cf8732115c23653cda79a2d1c2628b30a79b130c2648b2ea78f08c46364fe38cba3e7a7f0c21718d93e260c18c6303511f967f087e51f113a5e04193c69d173a2c7f18e97046e3e62745d3cd046208ec74553cd9cf608cc7c749c1864a0c8c4e053cb86460c4a9e4c3e101c24704384537f82864dfa6a7c27f045107be0f78d4f0466038a635c04318d5337e0168cdea78f0de401953c587de14441bc853ca75b4eb44df51c183de47029e1c58d043d4f0611080e0996b0bdc65a82f2a77f115497251e7a3ce38229b5c61126d54ef614681fe827f04fc0c080f6a7770c8c1a3503ba5fa23b45845017a02e40dc32e903a9e8b11740a18f4527734c242604f45897612f41f58143216d05060a084bc9deb3d1477a53ab8c3e4e9c2fe5395a72a4eaa9dbc32315594e665ab84d716893a969cc8dbf1d4a3dfa96cc49725b14ed60eb820ea767075c58453b185ee4ebe07885fca75b294410c8aa8a74f0afc9d6538180ca02e49c05399a74e4e629d6c2c100654eae58e832715994ea626884baa74f08341038dd4a74b38347fc93a384163f329d0c44d09b643b29cfd0710066040c234539d813210429cdc5fb05e534063018d00a4630c8c9184f459e8a047470953999f723a946f8539785860dea9cac32506462aea9c9c6f50f614e4630e938aa71f03a407585fca6b7181c9ad538d8af2186c2b9538b85820bca9c4c18306794e1e15b82b515694e1646481d29fd70a747f5538386463bea9c0c063016e0cf4178488380760a74441537f88ba12f29bad37514b14df618392f6a327110c2208ba68ef70a743bd4f0d9e1a464a506ca0d091e27d297fc32525fd4dee248849913e53d260db82c69b3f367c1e48f48978b2ebc2628bc4a6f3161481c537789b64b329bac4db14ad4dce01d87f0954b3fdc55253718b7641022cbc2170b2d4dbe7fa85d120754db622b839508cd4dae3078c1a8b2f0f542cb53698a0e16429b3c3d9071e38629b2c61f0add4d8e2dd8efd0c514d860388dc8a6bf1344280535d83b24d1a39cc7390f394d6e308861315e54d667ca8660a6af322c3974ec98c22136c2268ec90cbd35de2ff8d76a46b12644fb452583ba48d42925341898a2fca3dec5150f794b062ce93408edb0e2c9604737872a11b2240c611021e1db439b8480a6ab3c349664f118c0e3c4276dcedb0a414d4e36e870ea6a30a6410a50858b7642129a7c5ab0b3a28ba916c7170d093b6e3ad8edaa10b16ac30087530f3a48b43bb875f0ba608c499f4823904618a23ddc26b0f75208e8428822a69b0664061524d864a16ec926534b85324d260388214a68f167414e87ff10454d16308844d09b63b2433147db8fb6198a9a1c5bb0cbe4d068c0882291f323e42c9474b853a174a27bc6110b761d2c27b52c989aa4b227c1cf83267f141c2c9533d8b76164a7afc1db1ebd4a662cd92989ebf237c7af8822a67707748b0d16110454cb69968344a67323b416453378dce1a9299ac50d0c2e16e4999c1f50a9148fe218838503751cfe39f8590a47b48f491f53318c0248b2346c1b30d194cbe1478002a4b3182c92c532d8cfa1c4a995c0f1022d4ca614e89e4a64f1cf4836532587aa1032991c42f19054c8614c85d2a63f16ec95d531d87aa0e2c20647398e7212ba98dc4d71fed4c669829317809e05ba98ac44d09a6434a989c5bb23994bb697684c0a623183c5dc530f8536174a986c5bb0c26197a985c5bb24fb1d4c93e5309885e0faa983c28f03f94b86287853aa487490c97089bca60b05bc069809e99e7143c6795303a606167c2d08a02a6072fcc2d68a24a603184c330439f8b5e02541cf84148693184c1a452ff8b76314a97ec29706894bee03e80830821496628685b924b14be685e8570a5ef045417852f588824bce2218a64a5e3040c23652ef8a1a16e42c95249a4921052976c42f09d9415682a874ea5d7135c26a8a82a5d3125c2488a84a5cf17fc6d752e5893a119a971c49d08dd4b862d68a7ea5bf13242618a76a5bb122c50b52db814e02c40d452d9892212645da50dd8c06437296bc16f01a606a296ac4c909862b82969c39b25a30de41f5476987b21da2967c4d70c2216ec32f52cd8b76464a94dc59b25354b2e2d389d0a3db112c2f291eca593135c5c0518d856a18348c652c78bda117c31c52c59fd21982961c1d7058d4b062258466a57f16ec3c6878b225a41dc68e84a123254af626d9192a5773bf40e952b98ae615bc95bc43521794ad626b848902214ace26d865ea563183431251eda3da11b2957caf5098a2b8a8c6c1d123194ab60e181e4a55716ec2c885db0cc14aa60eb88de99db183467652a78ea61c3c1a552a581fe0b32951c4d721f14a860ee92978c0e4a5a94fc4cb099225fa94ec37907dd4a6e2d285a714111cf639a873ca533169c2d18a28a52f074c843878d0bc645d294ac0f9090a442c31452938992)))) (q (q (ReplayFast.packedGroup 6 0x527e1048e4905c6390a67dc37b19f552766628e3e9cbf05ec0bb8e5f1c79526e2e88e46a93308346b1549786a2392208dc11b1c7952562e88e58a9270f246b1549185c6392216fc2df1c91523e1058d62a0b7155472b4e5f920e38fa2a9c171233515362a9854c9c3716c48d24ac987820f2470d4ab7a0b62e724e9cac9064a0c8c55b49c19382270c19389d2958b2b141938b149cb7396c11b82311cbd396e72d82331e2d523600d809d04b9522e20083f51ca1522616787a0a90f431485f8264801f003c1d754859f4e3f341048e0ca76f0c8c1928ab4a62303cc0a24e6b864a4eda473c6112621230e191909891830864041807d010201fc0438e891cd60f64099887c8e7f1cfc46184c311811cfe26284c911cd12b61ec859f0e7e12b2a41c23704663b5a47ac4c511e9235630088d4a90316cc84a4f7382663dcaa3fc5ef0bf215b2486c59b12194ce615b933889cf02d40588caf0936139aa3ec5b110ed51ee2d792fa9adb01f40408d6b9ad651ec6b382311ad951ee11982371b7951e62e4857098cb17bc6324de3816a02c42764d6b9ad636ec11d8de2a8ef0abc12e51afa35e0b2a885d10b03a551d62dd93daa8e724142085471806200bc1614de9873637a443c546f8b3e13343a94f5f8b3a3d7a22dc02f08b651b6260941b097549fe93f8854a8d71914a295469a8d22d1c265894aa8d3131c261894ca6831054208838b07aa213a661c39507ce330a1f2c3e509c212ea949c4c9099a2532611d2932682308a7a6c5b107423d32a33c26501aa0272a32c51303c221e2a31c59b21a14d6619182bba6b24eea07dc2bb01f60b22a30c4cb0ea545d619191e08a471d5c8ba85e30a45432e30690cb11bd517e54c81d9136d28860ed81d714413c3e2d18f0ea8bb178c163545b8b464a5a855d0ab0a3d42ce2ce90b29a1718346855459856e086418b52c1a5820572999c1db2709185e30b9332a8af214c9da53b18e161b927abc2931ead486607c9218831b0bcc17b818d2762045290cd1c9090a4862a2ac4c1110e12ea173c5fd0aee071c1734c5d80363172173c28d05ce07f2051c04b0145514e0ed9296a8a3143ca27c5af073614daa26c5b10a714fde1e790029f7f0e6c2334f87886e4fda3ebc7d71f0e082c1048f9a9f0f3e1c1068fbea897016ca2542b985720b22a25c05d00c23682a24c1bd199d511e32186548e530dbc1ef8729072551169e0837901c1510e0298466a8830c9c15e83109033113440c543f8b5e14faa1ec0e701d612f21c4c3e707114e6e2f6939a95932c641938ac8a5570a2c11646838b3650f43b385912556175c341543d8f661e042ea8660a8773e9c7fc82071f9950e67ca8826947b075c0ec8aa2939f50e451e81d7139d50e60ed81d913513c961058f24a86f080c0ff82e5038d50d601583a2a86708b412e5431a71e041aa17c589018543c6246860b0c4643c49614137885e04da0a3c49f028d50b6029810683db14cc0f6542b85ba0b94a14c5510bf9509e1d1802f020d50960a58234a847169c2d189f8a8430f5425d541f828a504e00c9412a83b0af4189541b83160512a0cc18f2335505e02a8033073207b2a0ac07900ee39aaa09c02f07454e5e018802f272d1c6e38d868ea3df143c8f75411838a0a1c0fe52d783024b5aa07c40304893fa677d829d1fd10e1e1c384c1097a14eca06c37926115026147820283db01540f654058c12170432f43878bee12f4260838726111aa63548662a543169c9504809863e1ddc40453fd82ba0c7c9fe5401a0e2119a26fc4df014944263b287b2a1af168c2dd8f569a1b1bbc58447fd898e1d4a3d5c5ff099a351a228c5bb0c0e17fc28681d318a63c3495d93db0f1a1e4c0be829d052a0a7c89687651a1a1e442c985470a92108c030837103ea1a6c0dc830b0ffa351c25383f707b906e618481b90f5611427abc5070eb61d9ca0085209b5f17fc2668dae9e03015474b4ecd8c26435c8704da582fe051262dc16302fe05140108ce48fa7071c100435981da1f4a1a7c359069e1952470c17b18b52336310849c903f207c24e88a9280a4422431c61121ae470a40fc8cd103e02ec05b84ed10c6018c7ab8e31023a3c02466d40911522384245881f1199238640f80bb016e13b46d288cd919a23826d2c8a900ce018c26b8da51eae047476648cda212218e87588cc903f22a4a0688cd2212503c40f88e10c0e03e443184972371503ea0688cd017602dc2768da5115202a4032940f09163f740d483610416403aa07c06700c63cfc81b8475205d503605d80b709da115425e8021002a0584083540b9f2a4eeaa04c49711511e3e099878ea80f0adc18948cd9152135c26a88cca80b00eca01c4d7113947b637382b723da1d12a00cf5503a2085c12f53ff8c3e4f8c2fc82faa71b143c033806527194ff61498368a2a714142d187af0f621ecc3ab87630cfa454a9fdc5b11bd214f29edc2990b4e4aea454c03b11514da604c8cc2a67f16749b44f558b3a4cfa66ec5b31ea921562ce885490f316bc43c40c981923372906c5b127b53546301920c8677190c6a8833b219203828adc20922b51fd626287468d771fd435d91c89a17342c31253f9856e44d607f9134a7ef0a1482b5339a6724eea9fac59b0b4a2ffa777ceef1c12047479e53f384ce0994151822ca7e3135487053ef8646) (ReplayFast.packedGroup 6 0x396403c827d0502391c06680a51c7a01741468e4b02f21a6c18582df018210ac27742df836a38fc36b8e4f093e12dc1f18e5081eb06d471f80f5005e00640108027005a31ec0fe81ff2756154472b4009805a002472182df051a52b40048e43014a38f40bd86d71c9e11ec13e80d92426457403c88f085bf484c72586d71c9e03640528e3d05be23848af80091c8605ec23d805d04fa4574a508e45050e0ab216fc0091c860b3c016913f03f900260528e3d00120b4c2138e4a80131b5c72782df1cb215140528e3d02f611ec13e80d9242600248ae4427a91e391c36b8e4f05be39642a2842908560b3c21344298dae393c0528e3d01b209fc1418e451c960b4c34f88e08437002c725821b1c910b7ea478e47014a38f40bd86d71c9e11ec13e80d908560a1490982ad22ba0b3c21442ad805a01e4a4841b5855a390ca5181b51cb20084013842b050a484c33681b51cb2029471e817300ee1b5c727805d04fa105c21884370d36394472a91fd06e211eca4983ae836b0ab472180a51c7a06d422e8e47019a0b7c6b182d319a6392a22ec1b5055a390c0528e3d0506392c169921305bd06d690981b488530b4c7258427a85239220dac2ad1c86528c0528e3d055a390c16f8e4905a6392c0da842b28510b7e36b8e4f0852029471e817304fa01dc02e869b23fa475433b82ad1c861514008c1f700220ec40388d62836b1b5c7278429055a390c2a280a5025e38f40b9807700ba09f406c8c79059e0b0407b844b2426475434d915d0cee47f423e948f03ee00440d781b507621b249a442ad805a0b7c21380cd055a391a213c12f05be109c016845d050e0a347228e4b0a9a1a4a22ec2df2939109e36b8e4f014a0084013802d0856105c21484271cb23954147820501860b0407b845d0b110b7e01686c7051a0b7c0fe46c7a426392c72b85571cb21b1c36b8e4f08521a4c478cce11c891a4e36b8e4f014a38f403b817301b209f48ae84751ca611ec72a805d23aa0c3c8a4914719222d2c0a783430d251b1e36b8e4f1cb210a40528e3d02e601dc02e827d01b200bc016842b059e1b1c72380cd03fa50448a480c11c8a451c186813d093e06ec72888f1291122be07980f50ad51b5e0528e3d0dae22bc7218e4905a6392c6b182cf0856334c95b94879c8e50a61a8833ea56f00bc95b949499a70a0c63ec20b1c8d22be457855d1cad22be01783ba8daf00bc1dd8c7d086639540528e3d082e05ec909827d085a394403d805d23aa19dc2a08d631cae157472188d904121164722820b1c8211b44578e468d3f1a7c46c46c7850200b4a56454d859e0802052c0a50a9a39641478e43050a528a2a6c54d014a03b471f807701e203bc13e8c7b0d8e391c1408cd30dae395ca14854f1c9d50a6721805f085250a236bccd3014a1b1c72382811c86017c0768e3f0a9a01dc13e86d72853484c8a44cd381da38fc05286c71c8e0a0c725827f1c8a0c341408e4303661534060827d01b200bc8be9147044604f42c694a88d8f523c7218e4905c6527a2afc55b2851153605280c101da38fc010802702ea392c669828d1ac6391c1058e42866f127c0dd40a5814a392ca438e43291e391c19b8e48814b03b471f80d9005a1b1c052914f0a9a10dc2188e551ca223c418694908a9b1b1c07880ef18f6157c2a68e56a953127c0dd8e508abf172c36340a58d8e484c0768e3f02ea521c721805f00ee03c4077827d18f6029420d84191c9e39442af8904a947523c72346c7a4261b1aa48c22d1c891b5e214842529511b1e72c80ed1c7e05d4a438e4300be01dc13e80d9005e00b41168e4503660c3436b82230b1a394420f80a5229e04f424f86c7296d1b5e03b827d01b21b5c8be914f229204f42148425093e393c8648e50a90f5244a43456b8ac615ac2fe549f8856466aa4ec02d03fd521e01681fc84fb521c134802d03fa521ca4e8e5904fa52eaa4ed48704d200b4a5145678ac2159aa44c4ef1ca9521e72182731c8a09a4016822c85c305f42a982e11c9542fe01883baa177392c0bc8e3d02ea5272649c42b0229003e007817d1c96525c649400f8792484c214806104ee01e4052869b217647f4a4394890a8a390c6ad82cf217e38f423d800f11c1522603c82770852521c030921323aa19dc34d91fd079210aca588e3d217e390ca44919aa90f0184909869b23fa0f242158c7b0a8252c471e811523360b04078949f19e632ec72053c384ee4f0a77cc5411df2390c1408d5b055e0aac18c94870b6215f417e8e489df315042a28e59086e428a215cd631cae10ac72794af1cb2155472486ab1df1484e0678d62885710aca5f4c8187823202215c41b2426390c0bf81850306358c71f8e551c96033c23d842aa97f060471e54bd839608b2066c0cd1ac552ee16f8e4aa97315740ff5213a42652bc72c54a3a94607fa909d2131cad3be60c08ef8a96f197472a54b598be42f4a59c38108d952bea578e48a96311ec1d954af817a42a4a4d4247848e0aaaa56c2cf03f942fe14090bf0406527c72043df88320dbc1ef513f8502391c006c28f2929002e0bc805d05a600248b8915d234600340fb40098012002c89f54ab9c7a0bae1758e4aa75f03bc9d754a99ca2241472754a788f6046aa52c2df0ee6528e2ab8e56a94301e413a9170a0b7106c20c841f1c9e394472c905b1209)) (q (ReplayFast.packedGroup 6 0x191a1d6c4cd1a710c2e0388e0c86134cb42e942eb882a10441bc81ba85c300bc00e810685bf020c032828f24810ab6041842f1ff9002e0058e9b1cfa08c474742918c9e194c1b442878b4a168c5f34283980a135c610427d9dde09f476281231b3509f6090811f1b0909de2f685fb05e909c67ad8e39023a3c1a135cac9079e3892123c3d9120212c201cc0650071088e22a860721d611b4242838b24fd087e15a91348437166c97741c58b6214f20dac39925c9046e30d86050bda046c59e8a85093a11a496c80f92371046e30d85ed02364b945aa811b0c0a0e2c0da8f0316a106d61cd81b1966210fc592411b82f6046a09cd4412376087c1ed813882f70c9c15e810f09221a0209ac2192881046e30f811b15fe04d44e692a1147504d6302861f02362bfc56a81350b662c0c93d8ae2826b187c835831d02362bfc0e987931606168c9b1829321ad046e30f861b0bda2b5407a843f15c503d624e8fbe819b064427640a5806641c439b403d8b664e72015c5f90bd60bca014c41d02fa1c92008c29120d10036203929c800b107406583fb095204e435a914f06161a2c1ee80050115002e0058fe5046e3e6a005c23b04663e42004c009001a035c723826f1c9609ac72282711cb209b4a528e428013416c0048e4906a60034056842b06790026006800b0012358c106820b002239040de8e42802300340568d63041607f472140099c960044721800d0012002e06b8e468013002403c8e451cae00a48624009801638f40bc800d018a02b46b1805b22e245bc01580091c8e39341068e571c821acc84f8e4f0a8206c2004c00d0152029c0048c7b0056391c72482dd05ca00e4a4c8e40807306f467d402b81ae0032008c00d1ac6035c63e400f8a820eca006c00f050e003c0068e57001e0044014c557292900460158e4f001e0a4c215949b03fe03d4014400f9c8e395c008800f1c860a04015c55d0199003e723801100ce10ac052800f083e106472c8e51050a020c061400f826a02940158e4504e601e46b18e492426391c0088067001e016c215917123462364167803d1cb20a1401c87c3018500f6723800f0056391413992131ac6016c09a807922e2468c46c82cf014a00440338009085600f4728808301860a0c08d8e4a807b391c007802b1c8a09cc9098d6300b604d403c9171234623648ea86d9036600f42c6828304460c9c72541359c92391c64390ba814b00ac72281b304e6358c72492131c8e004402d80c1082e10cc21684351caa394472c803d05c205ec71e403d80f2475436c81b48057358c10481c4802300ac727800f085600f472880a51c8a0204644913d1c86091c0318e3d1ac604d40358279002104d60bc8010814b393c0078d63007a394492b87210cee09f40528e4304e6236410d806b059e154c71e40a59c9e003c6b1803d1ca2495c38e8c8b0056395c21580a5227a396403f82770b1a0f8c71f806b026a21f213ec03d1ca2393c13e91e31c8509f60078d6324ae1c748be81b304e601ac01c8e5921764f0c1419140807b393c20d8d63242600ac02d80090856020c89e8e43007a091c72282af00720a0c72c8e4b217652848d187a1059e046e169811a848f10ac75d8c888437106c6b1921300b639241a88e4b21760b4ca5091a311b100f61b08e48805703048548e4880230d54725400f8022379c72b8011007239640078e430a8a393c2a089051ca2358c722802b220e3932015c58d084a00f41e7948b0e5214642bf4011801e390c2a08011192e0aac72c80c10a8a393c2748e4d1ac60f3c4754011801e390c15185410022393c2a283e91cb100462a0842b005610cc00884351cb1004672a9497002100ae03380c300560efa007c5411cae431472283e91cb2086c7278d63001e3be472a421b850203320f9c1c703fd07167238e4104fe091a0dac2ab045e4f0a0d8c41b0782315207ace590862394421b8e5529260dc403d81ad00c2484c20b8009085631e40f881bd038a3904722826b046203d48ea91710f761b648b781b1075e0ec42c794a708f211dc23d85e71c7a0c2417540f59cbe05ec0be94aa819b395c85f94b8814b0a3c2ab802880d30ddc35840118cba392a005cc9300131b5c727841b001639640668e430012395401080271f0e528a005c00b05be391c00880a51c7a0334721921304fa1b5c72785450435002e00880cd1c861b5c72780a51c7a09f490980691cb2151400580f51c9501a600880cd1c86029471e827d01b20a441458e4b1c8a05e416986908023484c36b8e4f014a38f423a8e53019a390c0048e550042009c00881791c9613ec6b180690416391c82b8355096901a6060865a8023033472180691c96004407ac283294500460668e430022392416780691c9610aca4794868023002472a80f5036a39641568437244e0042034c6d71c9e029471e80cd1c86017413e82d301ea0ab48a48011075a033472180a51c7a017406c81f30cde01a46b14011814a38f413e805d22e2468c8b780cd1c861b5c0088e4e836b03d40668e430dae393c0528e3d00ba09f42a281b522e245bc8d18010836b002472a81b51c7e0084013842b00f6394421784b7285d03d607a8e4705bf0334143d48f1c8503d60668e430dae393c0528e3d00ba09f4142827f1cb239142a2807922562362066c0091caa03d41438e45051e) (q (ReplayFast.packedGroup 6 0x183c2a443e787ce116a70bc59b2679367e2d093d69033131440c4a8b805a2a2a000c17500010f7e1fa83de9903106c6404d65849a438a6b1c4330cb507be8a281ee8a9b05a42a64d3980ea505268fc187224d2b262f485f107d215cc21a8643219246cc0704aa986324fca552c59d1f052a862ce9160953b16749a14a958c36407a545c0191e8929fe2d0933a94e30afc9464a6186ee52ca527cbb309ae2efa208c869082129062ff8603152d24ce02890e6906b041c029882e86af013c1bc840707450a260c48288869b0d341ab865485170a2c67a426b84d60f1c564426b84d60f341e98e1684d709ac82248318936199428044798bd617e42f884788e6b041408187bc8a170a341014035806a2a742218a7089570a74953444787aa11549d44281a83a04bc68841f7821e042a092c0ab09d904360c284aa82170c9c15e886281fb07e40e7403594e20494554803509a2142c5208071149e298414e834b0e221c343669077042a074407e85991a9647bc55240fd8a1629045278a6105020a74499807106961c443668215042606bc389867d0e6a1a9c01a84d1106220d42e9843b088e09ec545848f025604b4086810b01fa45c400991a3089e43b40fb4a4f824a2aa43ffc49b21d1142e545850b024a2aa4087849b21b50a060ce8a61006a13ec418829d1516142c5388071091e436c6fd810d055247d413f82810876111c11782691bda1ffc6ee49bd8b7a454c7fb47ff83661ffa41bc2bd0f0920ce308832306523e543314739893611a2285c125155200d40c780f18936045407280f108d1120e26381330e71075677e8624824b00d426881d323ba1e340928a4f064629840ce85ff1a72358c3a94125806a13448ee81250c42075218bc50f10f1075601a84fb033a24cc26684c714fe2a5422a882f09c23efc1ca8a71217a16143be412594c20c8c5274035806a199455486070cd2298431287970e2a4eec52740358a02121424d8a7115162aa421f862914fe1e5c38a8035033a359453084dd137900d6280849b15522a2c01a8a611a3e293a01ac50114e210fc53f8d391266121424d8aa90c521e348e5875715161844223843b106220d44198837033e065c6b190d1098e2a5468884551a2604bc66283e5018609a401a80f901fa11b41c5839b20c6101c550831906be149c28f89bd149e07440ea85e30a120c5c71c8e5a806b1404538843f14fe067c0cb8833106e24cc24d8aa91a72358c2428a8b0c2243442638a9508aa0f9406182691a2621a46888cc5025e18a43ca867f0f161ccc3c691cb0d721d5c223843b106220d40ac8e19010a11b420a943d0b6616bc08389bd154200d4241851f0a420f3c1c681d51c720492241c5e10a12142c71c84830782367a71cc10d0216338a70ccd391ac60e2c1cd906315420c64293851f137a293c11b8eae9bcf169c3a34d658b664254321874909b62a526b1c5990b4e21dc4de4d399266190c0a58c45149e04cc54a4d1fa0ea33ee66b93ba99a7490c8684c958af21f9a648c59b26c5321e7f68ea904663fea63ec5bb0b7a3102209c5af07ce0e5c20945498a1a17042a44c79810e1334841824488570a64215482782d60d740d247ff80f2462a349c6931cb63972123c4c5048d1e8606b81a8871307d408782da866b043c23e4333866a1b9c3878333138a0e2441389e487130e2419a86eb0eca1d6c19989c5135e27f48b489f90f424cd44fd47a18cce186c31c846525c10e2619a86eb0eb626bc1c487a103b646ac4fe4427893620ba1c4c3350dd61d9419989c513f64cd44fe4335935e0ccc93a89c4866731e463e842713ca321c874848505fa199c30e89af0ffe126c232846113e627dc26b89d5056e0ccc48884cb0f3d0cce4f984d70c221ffc3f987f1063604141c4831f06660cd48e191830f5e130c8e589f5062604bc0cc8d11098210bc06143898ffe1fcc3f8836923fe1e7c17a82f10992130c15f93a7050227c44fa94b90711321e63c8c86884f26bc63e8c7901f2321c2134891a4a62242213cc9113f2076c2138c938e1e45ca648c57913f632267f4832313a9321e2d289f110f2508a63ec7e713ca31e430e89af05520a7463e89f90a7214ec32784650c7131f60ed8f9a98f7494c7a34c79935e31e44fc80f90a062d2a63cc0f918f217e42f885030bee26bc67989fb13fa16e42cd89d5056e0b2437583e90eca19f4307910d1c1d31e62fc85f10a0617dc4d782fd13ca0a745a589f919e627ec4fe85b90b36174c3bf8c558e2a45ca5a5c1db24a6206a560c4cb122107ce17a82f7051a07ca478c52f0afd23862688d1090cf126c86347ff8c0626ba3d0c57913f11ca60ed871c8723010c1c8871b01151c7630187810c8e1d6c377871c8e4316ac0ee87570dce1c76a2e852080bb017402d812a8db31c549dd46d7919218a2363c32323851ad615b8f488d67155ca04469f87f6386234dc7d91e951a4e0428e5b1e2a08ec7944691810a08cc3f2468b870642f2340c0ad192919be06980a08cdb16ec7aa44238846347a2f3c051009a05ba2c7c2190435154e2c991210621153606984b18096027223ec0ff024e4cdc768447987060eea23bd2311581117627181408857169c2de87ff1ac910a668a853a884f1d5c37388670a4110962d287aa87c7180c84c43db9fbe3ed41048e3a87630e7423643af899a) (ReplayFast.packedGroup 6 0x1ef600a87bc98b300547804011802a0042052c0150149312600a934c917700549d548ab802a3452454c015282d228e00a9400913b00547c34897802a3a5a443c015273d220e00a93a690b30054684484b802a35ea3eac0150fa9211600a9056903f00546724815802a31da061c015018500ce00a80328fe3005483847cfa0da27d23c4c8690aed1b8e2d693e08d3f07448d546278de220da2f0c015017e34221a2c345042e0a4c41643218642342a0f4c5b3241d019e03391aa817316cc04c8264816f19f42d18f570ba5019e371875c80cb414482684a91ef5018e3bb854880773e0c443402583f24d92011d3af0229008634f8d70802b009440f8021002a02e401d889d0c4e07a401d802500ca0bf401185e1016e2112011c1e922ae008c01d802500ca0bf47414023a2ae00ec012806505fa008c031938d102a21144558067021e076c6ca41e98c4e07a440f4627903e126c0324023804a019433380228bc30094031836104f90d6e15a82a781f247aa032c8bb00760a9c422835b1152189c3c686e700ca4dcc954881480cb00ec153884506b622a424b860d00ca110444b839b23121f3c10f881480cb00ec455835b0fe2009418c82a7108a22a4313878b0e6618342c285a300ca074484385e1113a500c8694065804a1e240329485194a1f5a3f8c8a9007616cc8c3435b804a19a4153878900ca0c0c01190e3290a468465342a7903e00ec44e90750f1a472c3738491004a1e2403280630cd2228c1788815054e0c6c42c93b32666220c3f842a78046205401d80250f12008400a87cf020e03fc166884b054e075c455835b1f161fc2451c03b063e3c4442c84d109b6228c688812f280e205245ac59b25cd220e7c588aa84133ebc71882091fb90d260fa8348816f043c05b4023802a008c44181e4854f019415388b51b02081c6c148b58412083476f4883804a0c643c4801500463c7a19fcf0300690a9e0328ed51afe082c76b42279dbe360c1048ed6816f018c05b8da283d3009400a806304fa008405cc19d020d009619f8d9323f60092054c4d121f1016602c8d9680cf048c09082091d79009640f8ebb007648240338063004a02a414e8d99229637da054c02522ee4822012c025067e1e240108023015202dc08e8883116a3ba49158ccf21b60c1a05bc06500c63c9479940a9804a482414e812102460cfc0318023116a3b0c8938cce804b07a49049373052e02a405c82a7016e008c0d080250f0e05a445a82271ad522d603288b502423e641048fbc916b01940318f170b8f082479041e9a4124dcc14b80a901720a9c01d8063002a008c0f488ab03b236f478b81211f310096054937301720a9c0318015004631640128c49044e02ee6b58e8b02421a4a012cc59067e4dcc05480b9054e1e2405d8063004a00540118307271a47942d7809f07d6089c2e388b5195635aa6c9c023002a364c03280a901720a9c0f287d6a257433424d91429b270cfc6c99127860e1e2405b80a90352436c0d04d9380ca02e405482af1b261f5a890c5b1212943de30490f6a21b1d5c373945d103543de2cd85b903a93abe15a8eaea1db0c7404c85b304cd436e18e85b123c90cfe9c09239017202dc19f920901520abc19290daa1cf186c31e48758a0a0eac63788751a35438e0328ea4a1b70a747f750d9841638c286bc20d1bb9431e029931691fb17e42f785f50bf615cc997947e8cf323f433c50bf8886110458f50bb857a0adc51d50b39f2618dc7cc50a983e20b6a711c5af0736388a84fc513037a14e2691cd23267d2886510945e930b263c26d89849dc701fc7714f95a5d63e5454746e38dc6367a73cc2311cf1426625b90fc9ce701d403d8e728fbf16ec3ef5083932e136c4c6507f82664d12341c5bb0d050f7e2c683dea0f310641fd844923e20232839c07900ea01ec7445069a0e211b2804c47508e64022727c5f71c9d1f663258ce104c51a6e3ec869b0802399282dcff90ba24102822c1850a01164e312878d225a075411885929ffb01340f54fed892244e2092c0af02493f962e88dfe900b02044024fdf95aa2c041d58aea9f2b136c54243ff87fe0fd42c848c99192188a7c8d07320f24732677d0f719de086a004d48300113e0e96c848b179d3a1e03c80751d0d214e4298214910f4b645de849518210226044888708d13d6e2f785f90add3d2e9a78a2b0b4230fa7a4c2e11b1d3d160e88b089e2b0c7478a8981087e25ca78ac31d1e2a3d144d04f478d1615da7a2c31d126a255418c89631e534594373870f27753c5618e89550632258c49a8f1503a22c2437589730d9e0a749a44f15863a0e6c4c683190ca60c5c4d292df060e43644b94f079f7e17dc43c4efd825e4782628c60118a13be630090b285d7194c1754313a39647a418985e520fd3bbe99b8ec7892a4a12757c60d23d53aa64b584c7177d3a6e00b94349d1f0c8c66b4e7d81fe251a72fc6510a0213447f54e5b9b0e04847634cd7868e335c0e94e598b3600d272bc027020d39562cd90dc8e53168c3944e5383b61ad2728c0ff2671393e07b87bc8dab0c8c36a93ca9c9b2cc426589489c973fbc2e8901c9c930adc723c1db1541391667d86289c870c641834e4184f209d47db4dd39ba6097271fc31d0c9a3d34a184e3d864e470a71cc32721c13866221843f17c915262d3930e88b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b6a522c1d101f237a24a2cf91148a183431187950cfe1e2c378878d0dce188418289451eba294c0389291021e04aa4a2c92312ae0ad40388959021e1e146cd8907256e36b46f2830d128929167c891e1267a401c1938a44a67b1834311878d0dce4aa476888df01f207446f4933b13ca10fc4f3533b8c420c1418e85b119220a4c752941104bd4ce61cd9188a66f12748754c5598aa1e5a997c11d1e814786310830523c21614185532d820a040c455531784163fba978d189112e00f2975c1db03b226b23c8c3f70f214b5e1e28e0ca56f045c8cd802d017a08b294fc681103d14260e8838b0a114a4652b8f5d12b104fe08b919b01de04fa908c59f122525de9088976a51f0e0423351ed8c0651ba4dec60f137911462cd8450804b145c012519d8b4646723ecc64d0fb12a2e0178a8a9ce701dc739473788ae1cda583c26713da0992348c60323d9087e306821e895b0a4c348400582ee001213ac4c5095906e613a81b88c2b185484545978b46166c58345098172165c9b4438d871a142428f528d898e29da942c5ed1a294a06434840ca0a7414c83083c51c7548de9479280a28f48dc4bf4315a24e0fac05f8315228d15c69558570a4ff074c8348792a27f02fc89f527b88c617f293cc73f25cd49d604a8056a4c70c8c8035253864e20da920c5bb0eee1ebc9fe85d2a47348dc4ca84c512fd48de26384cd17d5266e94f899b099a2fca913c327149148769c9815ca42f0c9c0ae4f918b763e42909c64f0ca2097a8d1c117161611642344483889a136c24151a1a34613348d045eb8b5e17aa908c4c312f145260738834a03348448a44e9da02a40647b680051d3943d62fb92f111550a0e14184d521e9482623790b91dad47c68f884cb099a2b8a8fec491167947ee00e809aa3e324ec264894093374a7c4cd5153a2a6097a8f5c3030439478e0698262a3c3188409c51dd838e4ae28e7d2cd088e34728e6d12721d527d64f884c513e946ee53284c514d146ce26684c715c1468e4c884c512f546862638be6a317166c2d389fca30f0e6444351658a1e398c1bb92b88853040c08284288b2b0e648b244bf8432516425f8594a30719a4848517d89a250828bbc0ad19b1459628783a121c145860fd85c8a2bf131c2668be8a1f343e40705157949a0c8c52d4c4f8312313a8a9d23704c50bde2fc82f68dbf0e8445545eb87361b7c7df42f78bd60bdc17a909f27791b5e31487970e2a1e348e583230dae4f1c194514b8646485a8a4d263183d451e688842f224d45069488bcca27f350ca0f8d10a24f1154a2a511f8c8611542fe50f984a607ba871d0c7006543863f888baa1a717dc39a8468a18f510c23450b387aa344a83fc4db21e531e62d68c78a0db131c83f48ed961223b419450578b4a1fd27c1c1f927c53dd668b810300653d5e4ab84cd16c53b362658a6a974f2e9c7ab89689cfb2ebc26689709a932f342648bae9a1711045d64cd79eba25b2527c32727e2135409983130f5d16fe52784d509b62ed2139c10f057a0c9c2df8784827304e45e98add14e62cb41398bc705021b948b24281864e41dc8c8828121c1218e08788628b7f1bcc76691cb050313441404273965a0af4193827317790b6626a8f7484e7043c26d8ecc827309cc16c85bf19ae0c9c8ee84d103a61e348e5941d025e344437382bd0bfe168c09c8deb0ffa054c1648a6899af0b6451989390f5303fc8df45bf95ae29b419387a923ba04bc470905685b32ab4523860d056a39f48f54273829e09cc66b8d0b20da04e619382bd0c1a074c69e91dd0f1a1e2c2df84d1239641dc378944123760b6416b812f02ee037c0d981389a172b5c536832703a61ea48ee8795025e13443a88d11033a2f047c18d491791335e5938a470947168ca294321964a132458f4273829e414419081d30f1a1e2c8e590770de2342c66b860d057a507418882d905ae04bc139817301be06cc8ee84d1027334448ee941d0c1a168c0ae8deb094629a495081389a1741445568d0b1619393e72780991dad41d60a991bea0e3168c6f5506da66628ca834c5bb016d415e90e8bc099af2b7466b8abca0a339ac55e8e6b064e2c327a4cf4926113ff613181c31ff908ae0e5822aa09b180488f4fdd8996203a19ac48b06693d563aa875f1ea93e6e26189689f0f1fc42344f8397a6125c5e44f7ba87a20d25d3c4c7099a2e9a7abc4c512c93d1e4ab84cb16d13c9649c84cb15a93c864a384cb16493c7e07b83b100653c4649c84c715a53c064a384c7164525ae4b584cd09962ea2774cb6308822da24b5c96b09922592771c0af017e068276fc5a50b462eaa76bd0eb08d2116475e4ec383ae07645364ea3856e29fa74fc5d11c1d35d66ba83fb07ea3a7a6bad02108023a8a010c02107ea10046ba4ebda7b205ba727d0eb08d211bc22c845727b2393a75dcbad098a2f0a74bc4c3174d3a2e2488ba4843708642dc821b239e1522741d0b31f3539569cb83a29c9f431c1d14d93a4f2344a6c1c9f7098627d26bdca6b09922992411d297104600d205cc31d01710c865938bd316d60c8456b4d71998a4b5a6b5d4710d1534562fb85fb1e8d342615a8e5499cb182c40740a181aa028200ac01520d1201600a8804994b00547714c77802a393a499c01512651cd600a8734851300541444429802a10a2156c0150559) (ReplayFast.packedGroup 6 0x143c10e86e704724b9c9e38455062a4f3c6a1894507423a942ad81c7223e03cc01953c7922e4f0e9d9933a9f4f18842c18fa6a6e300d49b8829319214dc6310830326e23e9e7d38ff9041a38329b8c21f26e24f0c2878621060611549e3846d062b0b8418a53c788aa087497f8ea50ab6000c88f80bd26214f0e76d92e6a6e318841818583006a0fa49b851e18b3616945d7849317e52b7e4ba881d15be12345674adf903a2b7a4b4c5ff23c225a440e87530f5e10fc569937715a125a626684c512d147868f0881d15b612349e151e1899a47829e1c81d15e14ef65f28ae3256e20729d5ca79092629924bac975091a2e9a4b4c969091a260a9c9d3930ea5496601a897f1eba2b928a3c4cd087e39f47abc79112dd244e8688ba7087e451c7ab925912e9087e2d285a71362244c10f89c6a02716942d393ab13e1274e98892ec88ef11dc82883ab13a5213680983c91c0109ee13d884ca77325ac9735177955245dc116521f961e275c90f8548a57b2dd495e8b72a6a7160c29d52cb8cd2511a951c59b25954a4e24592a29c9b4a4c72652fd8b4e16944eb52dd931a2d145278af29d3b179c75e804d1d394a36040807d014e02cca3b5235a46a4b726fbd28d1c29376e2e18ddb040e37da4f7c29d13dd08fe11f935325f908f69a9823ca60b169c9dc4f559eaa46aa2f3c5e72609457e8af8b5493df0a644f751fda3fa265c2628980a3fb13342638bec892f125c8fe4c778bf231da92dc0f91a59457e958925b266934b6696915ea46b125c91a53b9853207529d7c0bf02894b5e14e91d2a3a33af49d79318a00340048e84db18b3636c2813d03125ae409a9dbc9a5099a2ff27b6cf6d282651b28e2c4150096026c20680af238916262c485008ce3245c97345898b124e9a045c08b0ce21a3a912c5db24494c969928c68829b053409e53af809e3a72562d3b715894eae2498a02a7532f5c5d883d9178d15c66708570840b030410253a7a08a06829cfc3ab091e40b289fc907283234427b6d29d281a44fc6c74e9da73e3af206fcccd1e6e3db406f8e9ca73f027c05590fca46312d432d447788ee0c9c9188b10a69b519c12f5067a0ce4d329cec5a50b462fe29cbce130792410a9c9c4c7271b132c5f252258c0248929c0c43f16f14bb697684bca6ff266c648926ea6e752f412e53698b0a150a9b2d061079238ea9b1d33d159d3ef647590408fe73ef43f94df5a6c60f4c1e68df4a6c74fdc6fd4e2f895238ba66accd527d53d3e7a78da6a0030f3c1e49000a69f35fc1038d80a09f413c1e683d31c3d343e6878da2a09f413c1e78e32a69b2ec42208bce839f073c40285769e9f0f3c7a7528d9b4e0b4c6f04fada51a3eb299ec44115a93e167c28dd4a2c723dc09c403ba2c600ea927c46728f61fc2873c66721cd458e96c933ca1af3f240908f229bb3376c1e18dd89fa72ee426d8bc29f7b0f4c1e68dd89f5b40b41e48e089f0b0f247e248c19182458c6e4820b1f3123067de90d71f09229e6e483c91f5922667d7900f041a38c23f9cfd31bb91f4645c889910ba1fcc3e888c1114d3f4e1e78fd29faf37747e983c51fad373e05680bd0345371e92781a29b770e0c85b868a8b1b371c6e7858d1b75348e69191aa9c5b37b471a858d1c5947466fa83c11bed07be0f7836899ab33548e84fe59fca38ea9a2c72307821c9a88ece0d079e409a47bc8f722394cf624a848f18214a361e983c71c0940ce23d9032a3f338341e49030a31f10fc2218ae291ef23dc8fc43418182463a0c8c191019a03041a0501d83f2063280dc4e51a6140563218f8a9fcf3f9c80a901b0b1a155c80e50f5874204146a14bd9a8f60e6c87a497597b2131c4ba515fa51a37a27abd15f12f9257e7ab933d099a2564845895ea687132426284cd131d4cf65b98b6321162dea946d47b073616bc9e78415009a0054a32809b015e06ec86745c18a1a170493284710a8d3b6e76d84cd2519245e99e84cd098a245a99ec913098e280299dd33b099a13144a5533b965e131c4a44b33966613344a7531d8eae44b442a931d267d4bfe22a92d5928a0de426052b7898e13144bc44cf899e1c5c1ee517d8c8a20fc8be9264807b43b44169189007a06fc62c937f24093ac61fa84011d614abe2d28ae4a36746cc49d84c5127d25064a084c715e94a465848ab2a15742ac9fd51fba5aa4aba8f0c4c513294456040807d222946966f4839b28ca42ae0f180148a13141c781850923553e46264880e8e7f32bc39f4f678c42160a6d7c59f1b5d3b6e49384c512553b362c1920c9bcb3b344924b9ba3f6103a3b6c76d0e892b2e28390aa958f166c3a94ab98b5e4694a1f4a31864e401a4a2c45527723442420c841093212444a28bba938716746f5494590822514248849915a1251697f8841093212445b24841908225145658e45157125167b388410c1a188c3c686e7128a00d476888df01f207446f48b7d087e2dba4a2c60d0c461e343738b9b006a24de0ed88de908703fc49b82cc908321044a288431462270c0eb86290f261b3c9a58abc9083210462a8628955716cc8344937841a04b2420c841128a28c449b80ff22722aaa420c84110870a746484841928a379456386290f1641dc3c686e710862104518900719224b34137817d053e10748ea830f06622c240e8933a9bcb28c4283859d03b6)) (q (ReplayFast.packedGroup 6 0x494462190fb1a9e0c6c0b7819906aa094c0828103227a22ac9cd82f725c9015e621819300ae11540da42f785ee03f42ca4387833a07ce00580a103e6143c1c382a5038a3364179c5b106320994040850f038a187c7a683991106338488f93c504a60bca1c3c0a103e6143c0058d4f01fa0d8487d929b25ce087431485950f1a07bc37393c71db507ce005862103e616c418c82a50546481c2c18cd9241a08b413241f3a536002c149862103e64dfc97341f3814207cc303929b0016188487d8c4306aa035c0cb913d00560bc49a98ccb25fe244a0f9c3610015015e27683eb1a25002e05081f30a1e187c005831b00ae16c412f8267038a3e04049839919c2220c88f929d070e08740c6438786ca0d4c070912080af002c05081f3033a188418d850f00ae0bb4903864b045203f40cc834d893a482408288a280af4a6c02b42ed87420e6430f850f1106447c94e93c90b2a08a407e400b814207cc287800b0b620c6412f8267038a08ae66c839919c2187c0578cc1203d015e6579278801714b405081f30a1e187c310800b240e192c11480fd00ad07be18a8d4280af1884903864b2536015a005c1f3001619a4405822b0c9a07ba115c80b0142143c11480fd0b2a32bc05980b50b924a6c97389171f1a1f7c643400b83e64a6c050850f0456192c114800b01fa187c02bc05701f20c549738edb22724cea02bc66f2536350c23680570bf611643f88dbb0fa240049738299122d002e050850f01fa192c405852f0b2a002c657867084570d74334865525964f149e440fd857e03f2114c61f0b8a08a421c822b018234520f9c62103e60c6c17685b104be099c04980811f220e642d8831b0b06483429c88870cd21272176c1f30c42067494d85ff0c52160c3c687530e7e0bb417bc58307d20e6424e83bb20ca1df447542eda6a617dc214846c83e718840f982e58b620c641a6825e83e74a6c30382e50c42160c2a1891301420c546578455070e4f3c6a18ccb07420bdc441829103e60bb4a1d42e585ca14b694d93b925ce49ac4cd8e4d056e51d4303913508862462172c35d0c0e188c3c686e725360b947538cec85cb028431085830cd214e418a8caf08aa4f3c236852d0742220c88f82e50fad14e629c85f10ca933b648b880f248633b49fc92fc9d4f181c40793c31db53a2e2c1944c869b160c903920d22ed0bde17b853885e70d3464d82f29847063c6884aaf83ae4e124e6c4990922259a371c4991d150286050862110821b8c4e3918f26c5271e2d891eb10ed1b8e050897920261b8c8fd906b25cd1b8e05090130dc611544bc862120d64b9431492e725fe1e3409791cb138e2abc2648ab4938f27342648ae528b2271a4e6cb0328b22732501c4c91bd51b8e51a89a914761b8c51b4a018b36484240eca030992130c500435b9e9a461a08dcb0f087e2c32050d013023602841ad8489092611045d2435b8c1a18943c5907706b62cc490b8bf286b718948eb85ff20ae10fc5df40a18236404c30686230f1641dc050844106b649b44078a3118450d6e30686450b3649647538bea814302848f0901302360d6c30692f30b62210418d862104be338440e4f91838a4cb49fd435b8c1a188c8eb8fa70bfe4a6c5018f911402130c407411ba3c2183408d848506b643aa08dccaf014243d454588ab08aa190c80988410636478430686210c461e2c97085b122420714a2683990b0600cc08d8441050249b208dc60d023642b412f92f385264bcc5988a3117e54bce2d281d5087e16ec5e652e19f4e4b844eb844113b54b86306862305021e2a501ca190fea280a957c5b10a2622ac0498aa8a4db2cc42218b1ea4b3203ca3192118b4a2cda504ca0920ae28728f0c0a1108206748f092f314f147860508841033a2ac2809c0a1033a21027fad47513613a9e19393f099db484448f49798b364aba45ac59b0b4a25fa40ec3031d49087e45a80348143087c050906b01421214753821f0bfe1834312878d103a47844bc849312d61d4a4bcc60d0c4a1e3437385ff12f23b4407c90eb2725207630686250f1a1b9c05084851d4e087c2d2881d24da4d0a050c21f1fea02845718443159d02867fa821f1d4e0284809844319d9404e221859b175d02867fa86290f1641dc3c6912d014216c442083190c42481c1d0934d042e087c5f9859b239e4ef27fac21f20263fd42d2843d2771404e2d28ea7043e10fc676c96b19d93a9e97a821f15bf2ac453c40a1843e028456f849326c6124c4b5901310392b7e10f80a115be3a9c892cae31feb10fc56a4ea78c1a18943c686e725524c0c7534fa78c1a44949544ea79d4e124c4b5881d13893a9e48c89cd1406133440e4adfa7562ac621f92f514d508e67d18e09041a3fd210fc62106062104334821f063208747c5421f843e121411c8969862a43aa11cd29b12d22b7a10fc84101420c642d8887725964f142f880e1038a446466c85871562099a050c621060608e462180a1043e0a4c31487930cfa174c7d385b726e21b3c420925925c23a9c1cc92d318be4be481a91f903e20fec9da89f0a4b30a4c310830324b2087418a8d430a5e329a92cc21f0c521e3437392e7174e10fc64892589f4f160c6ad94848473188418188411f4e08e481c92e1234e38342328291188e156e9978ef28473087c314878d26e2210431083031f4e) (q (ReplayFast.packedGroup 6 0x17060e9878d0eae45a44d545ad93c2287414089d0891b074c3c68757254200d428391ab0c0e16ec24644f583a61e343ab851909ea46ac01a92a1123d164e06890a48ab7250426584c3127d151e26b898281bf037c0e681d128b5037e2d180df146a18340e681d10447421c283803481bf16a40e681d101be13340e681d10b52074c3c687570a4e0e3c94b8924839b088c0048425039a03f45bc81d319f62cca0e6c009039910961118009084a34ec266854703a5109607e8009044610944ae45478f1641dc3c691cb125e261c4a793d520fe43cc09788e1132109d626d82748447151c07e800915f207ee6f581d30f2e1c543c6878b0c0e07ec263855b27762cdc1118b2e83f725fc49381fb1291156e52a87a9161d152607f8fec8a8f151c2a484cd1d1e4cec4a98223862a088a2a4c5a91bd5151e07e85a928a6248c266880f0c16295a1ffc78d225a0ffa29cc469218e509c233452da68625da286c39b249d13b626192b6897f168425f448d8b42164a22ec7371e3d10e62178f48870f0c7472742f78b46394a17acf7b21d50bce2188d1283f7141c0fd8f0285db0a6463c4275889a09d20fdc38b0d2103f607e800903a61e343ab81fb15f20bb417a8a0305e50bd60e9878d0eae4ccc8b48b5485db2be40e9878b20ee181c1768a0317ee4b34279880e85db2fbc21f8bc883f7067407e800915f207eca2982ec85e74ccc0ed91ab166d0bb68d08dea83f7115418a8f6d03dd07363038af9101d03f607e81d30f1a1d5c89681cd006a21548d5804903f629e49aa85bb09aa110c114cc61267d07ee0e9878d0eae215489681d58a0e07120e6c0fd033a074c3c68757001217fc01a8d4b0a0e21541c581cd124e1ff40f78a76839b44b40e2c5bb07fd03f60048a7b01fa06742208a9881fb002453d8425125d037e912880e81670a6412240a18636511a004c6210142002c08d80090a1e07149468f4d0732220c30f850f060e087480e859480df0c7480a40098236002c15480a10c420c1c004848527ca03f42f985fb01bd002608d80a100164a6c28786290f1a475c37382f325ce0754004853d0c9601bca3a80b281bf187c2878cf3031a11640fd938924020bd2059c5ff006a073436b8b37098a2d32037c78d0dce475c31083070bfe245c504806f0bf60acc23680f905920b941c3406f8452187c2878cf3031a115c22c81fb07de4e2413b8fe7022a0bdc2f0400982360284310800b060e4a6c17992e705520bb494e807f010201f405380b1016602d47c6806f067a172427780df202e119417b8d6d0fca1a4c08e800885ef1fac19187ee85e7046c314878d0dce028430f850f0c8632bc22a911f14e20acc2ca846d01f20b2401a838728ea0b9621f89ae854b190c657845511750a8e14c81d71f2508ae1cc83a1195e220c54588ab223d07562ff92e7279a4a1c9d9881c8237046c0ea800b0c4219ac115811b0c42127417b422b8b620c742c18538839b2df43fa8b928237046c0e6800b0c4207549468f9107420e6411584851d9a221a115c6070c4a1e2c83b81d5063a16c4005822b259a32442dd829304be085c6778fd3087e4af41798bde845718943c5873305ca1694152880e839b002c31081d502364a347c883a1151622ac745411b83aa002c278814f2536181c31287930f161d9433e9077039a046c1518607101e18943c587330f261d943c6912d054a41bc2dd841d087208ac21f8fd288731e442868c690a8e0dc4214c4a1099d0a8e303929b101e18943c590770f2619f43c6912d08aa350c07c82a3085245f421f8b6d24c62ca2214c035237e10fc59542a5978a10fc152411b8016181c31287930eca19f43c59077039a046c005862105ee119422f81d51516117408a8583060e156c70642f78016181c31287930eca19f43c5907705ee0736303849926f60734475854885ef188400582f6870f3fd401a4355819641e2151d21f045645f49c18b7c8237181c31287970e2a1e2c83b91d706aa046c26e82a313a90d562ff8e4506aa08ac2de92bc86ab415c21f8b668547277c08d843f054507360e68b6516de17045b642f78b060c1c81c41d583aa0bdc303848506aa203c4b4897486ab181c312878d225a17fc1aa946f101e10fc7ab43559bd639f4266848d13150bde2d2859b17c212345d741d586aa181c00586290f1a44b43c590770f261d941c392e7122607544af82f7280a111c41f41d596fa2fec2de829d03a90e1e1aa800b0c521e5c38a859b16fa4eec50043558c521e3489685a5228e4b9a1a6d20b22810bde3cb871527762cd2179cb3520fe2fa2172cbaf054b2fec5f593a117c1073624681cc85474e0c4eb422b940e2cd453e86d716f5073621f8b72836b030437b40d58b86376c6e2409f8bee4cb4236400b801607340da80d5054a18842d8920719b20c6404f80a083e7166c98f41b5836a002c0e6c19d25b106d6050862101aa16c418c825f04ce0b948d3850f0456386a07ec2ed08cd0356005937b0dc616b43d589cc80af11544e9911e801707cc18d800b014218841c380570b62481c1d08399013e01f412480d5005a0bda06ad2af0066513407e8582813f16c4151826505e6160c0e640578c4207cc1c3800b01420c6c87d8c4300ae320c0da80d52172027c00d834c836b494487d8361036a43f40168019005e0bde24e8886836b) (ReplayFast.packedGroup 6 0x1b0c83b82450c26198432f8647065a05f420e840309e6032c852433b95a20cec2bc8bbd25621e34373856f03a2237c533456f867615e463c8bbc867716c4568850f0016513429b920d03a2299c8658bbd0c364c1c8b242d7826a0c9c6da400b8c7e2d945dd8a6705ae0a6414f829513e60cec568800b1ebe2eda005cad10ade2ef4533918d062e002a2b7c5b10a1e186c8b585791a96459c2b78ce90d8b030462f433b96ca166c53386030a82227c44d85bb0d8a2edc64a85b1177a074c6298f0d0f1a05f420e917122de0ecc3a9833b09e621dc5da46c583b645a43ae86ef16122c8216bc63f16ca2eec2cd8a6705ae16ec0f985d3177a1ddc64a875722d22eda16bcbbb0b36299c16b85bb03e6174c5de87770c361d5c8b48bb70a1e47da16bcad114ce07c415a8bbb05ae0c9c59042d78c26487416b463f977616ec14e859b0ba61dfc38a832916410e1e0eb8d9f0d8a4eca130c29d13cd073e45383d3078e371201cc039034a126c33284550b1102d61e38d891b1500e66f6875908b2115401c846f0936480431b84b50c7e23dc2df88b0807300e422f80b5070e0aa205ac45f0eb200e405a845704c21fc41d1803908b211540e784b505d63af20e7c7590bf617dc2f985ed0cca06540cd88310c7a520417f81e703f2073a3acc457217a10cc41884b484c300e422f8055073a0e2c22a838704c21f143ac8d6b10391d6691e875913cf0a644f547598c024bac29387590532279a502c48f26c1279e4f387f513d120766de8f9707963e623e2d173247a1c3c38887570d9a28143008527110e1d4c26287c51039281614e843f140a29ec0eb934884c348f46f989f916d62eac5e08a6d09ba131430182609be7180448f85270eba1d6438a917316c6415c5b34ded8bda433425a84570bf617dc2f992b90d16492c2b64039816a116422a85ed0af2433401c845f034a459c3298ebc8073115c2f685f70af24ae422c85fb0be618e4237864f007247ba05ac0b508aa1a1c41892da826f04dc2804dbb96e22f1c5398973165a04cc8ef4dada7d2294a6d0c1e303c200ca6cec2ff0c3a0c1a6ccc4d7106535de8058e2904163f626b6ce2508e6368262cc5fd038603cc62c4d6ba5d629740eb89ea9a9f081c6f94d4b8af2513269dd0eb08d211bc22c91d09a2b1cd42364131a47e04c267dce071c1612a46d644898912488a36bc6d71fed33be14e88ec99db16e405b44138132104c22a91a528ca3dd2665c6690da5331e6b590bc8f734cd49d88ed08bcf179c9ab87b8998315547ac4cb583a2321e43c800898f30c5c00445e788320fd43d145c784b2179a238d00f20123cd42388f308b87171c2e18c79040e376c23a8d9698f3371423a8d948b87170c106820b1e252cce091915b02423afa2e3cb3308ea3c5c2e38d9898d313ec6d284bc98c311646dd4c23a65611a25fdc3c71c212fae7728ded023a3cb211fc297047d2f16060926888ef0ce407083d5023211dc4394b7b9dea396c091811f1b391f6e3ed816e8f43114c3d04b339bb63e5a581c80b07752aae6d683c91ee12aa675083c91add28d662f902c8a5b0414296411b823628c61cd943e941337a408d418d8bda0632503c5790c75151e26a8546940716c400d81e3012e2aa24efc5b103c60e8490345138b62144c0f0853c93af17dc7a687f093a70b8466349d1a3c6454a2e7cd770b9e4ad24e6c64303d11f6e0bf87a0890f121c3ed499ba5024002482cc75120a0eec1c084ba93172414883840c8fc318743f049778b4e26fa4bac61124ca4424845404d809a497a4a7c455129d257e1cd8ab8929f190c93392ac92930e2c66d49438b4e437c990494188f2441c29b46df8dbe027a497c529013d17162e28708924f32341b4492380763ec23f0c6650fc1247e0ed81d9135d24660ed9330922713943a448e183b600d2443c1db03b226d240ec1db1361202e1708a608fdf03fc49047eb82662a5a3efc2e10e6d0e161c283ee8fa34e4497b4783987213245fe473f96ca4b3c5b7418d8bee17ec0c64733998a308c33846f9a6da221c1ce810508dd1bde98e87608daf46048ce469397c60eac5fe44eda68613b2338c45525d914b61ce927489db14b4276938c8cdf16ec01a466b8ea24a4a2e0c1f91969125e2dd931c812b02547dd434d8b76057498e87ae858b485487e422383a61e3424b838b0eae215406f8223058a16cc04c831b0c0e0d340b7812f0df2329c87681d11e1d0d3607c834c892f037c111918905890d3601a81db0ae90b1606f819d058a0e2c0e9878d0eae21543c59077092d0b1606f819d0c42074c3c590770f1a170423693370896181c3ab8601069a125c28391ab0f060b147ca93548b83037c07c819d03a61e2c83b878d069b0d3424b848d0b8228c48df89a88b8b47041f04497806a1c8451289e1142a38f44e8434d8c42125c1a692351d464ba22cbc5e90ca9088e07e81d128b603f40e885a30c0e088a27ac031214d054e46f803481bf21040e9815309ea0c643c98aab01bd054e0e9878d0dce146401a85c502a624dc58185970bc3132c6f54153806a171427a831901be16cc0e9878d0dce19a42d18deb098e178476881530df242022f0d44715f517164a1803503a61e342d6c6e7126d13d627a85192532074c3c590770f1a181c6f584c7091a16b42838f030716170490b86911351)))) (q (q (ReplayFast.packedGroup 6 0x8cc7bf832b1f9d010e7dc8dd50802010c9d1836d1f8a17446608fce8383107c20e8fcf113a3f2a09dc401072103167db8e4109b60c3403b813b229e137a01bc0371dc23754062811d01de3c8a01bc0ab015a02bc40f8e7f1baa00dc06b80c50bde17ec1cb80a719ee03a413d828b038224cc1b593a503d6079428c8533045e3f0c2008cbd0e360e4a145c0d71d4909ee06b80511d4903be07792008477435c0a4c11d04f503166ea80c51f9202ac86b812305d5031606280af0cb503160578cf706aa03147e28fcd19820ef4942854e818b3f2c22080ab015a02bc40f8e7f01ae3ee4062822f047608cc7bf8fb7051614f2062c0ab015a02bc40f8e7f1baa00dc02d80d71f7210741cb80c5018e1a248b793a31d4a0a540a484d919020ecc7e185410a6615fa1aacfcb01a639fc06b83f106aa3f1a1f8cdd501ae3ee41f8841d072e031421184490e5e3a948c280c7045e08cc1954423815e0fcc200842287e33f3c2e883f08a7b17447e74423a5a23f0a1f8c0d71f710d566ea80371f720e5c0568355045e08cc7528cf51f6d0e5e7c280af06e2317c7e14371879e3752195c28b1f6d0c467b28cc51e450bae3d68ee084f711947704265a13e4c1a129c099268109360cc8ca4849316ec32283110aa61c0c2ed824880cf0a640ec806684931edc0ae41b389e64b3208cc3e92081038e0b7821719f102462838645154a177c2a9408f8efe1c5426e40418c3618e200fcee305d5004683b88e6801b150c2d88011001a14cc1268414801b004467093390296042432686430bea17c42f485f307e616c4117853d072e5094384871f00be003413386e104a601048da801f074a05dc13d400d99c21c7c02f80810c860fcc0068091049203842c383e10832034413685d1074a1ac440a87270e920dc42118177065500462f88cdd0c9a190c99c85b10022099467886a1001a094a008c5b10a661054048933922fe16c429993ed045e10341f8808f0c8643248b683d5284a038c1f0887301a21c7c1d2841b036610c40088119061a05d43dd43f1a6720fc2047c08f07490fc68bf83f08f3f1074068802918991e0e8cf90fe8827104c5af43458f0603e48e486e50dce4644387834518d91e0e04c831d1dfa05ba330d1a9280e07448e5825f0e1e43ba25fd1c9148a2c22209c41317421b642098ba106461edc63e84be89a70c8c04c93bb0e1e1b9c8e591c9238e501a25fd36b0cc10b66309832705b102ce2d392a903ae1bac36180b285af184c16b441389a61e7c4f38413145a30e45af8aa723921b948c890770dd61d9c15b90dd098630b46208c7d043212fc26888f88827279c61c879f09a62d7c4d28aa723921bac3ad82b7121243742618783185a104c61e916918811e7e2cd8c4089a703e4553860313ce30e44f58c2d1836122c26989f325c5134e26984c30f3d27ce2208bfd0736168c61e49eb81f24cdc4f3c19d134b279c5fe85a516be2a9c15b93b713d626924f3cb5f1882279c5168537154d279e4d28aa716be0adc62083190b66166c4f389eb81fe43724f3c4cb098e30e49658c2c847f0c8c11f49678c061d4a473c6110b764aca453d03f20663d0a29ec53d0c9617f2450c59b0b4a2eba44bd39707a62fea2e1c5c3118103de2fb85f901ed1fc6167810f112e18dc3f8889fa20e0eec01781171a1d225e3f89107077600bc08b8f4e8fe31ab47a986371ea11c8e00d8c9c8d57127c27243f9820a1fc21dac3b5147a076c4df43b5947a28aa11ac21d046a0074017803107f21aac1f48ac9235a15541da80e08d570fe411a889f0c8617c42f4801d005e00c41ea90c9112e21cc2bb87230786150c355872a87f308d400e8643005e00c468380e121920ed644b9344846b00c42a182350d662cec1fc4235805e00c438f88a1235a4aac914811901c643fc11a830d022e0ed455648a1843a17c42f483a511d615dc1bf889fa25203823b6c5ff0ed9226e2d393208edb191c930880e8e2321e40e893848a4b136c00543478f0a1bd438883468597141c0ee8601059614943b686e4903b186c50347c590c6002a147c50f0af2186c95c8ce901820a3c85e916a8eb323ac1ed46bba8161b1a005c00b14cd18fe0e880fc8adf03fc35d4403853207d4a2b92a885db0c9c2a9400b801627cc2b78bba80170bb431f8b65033a18fc5b287590cce100c5db82ed00de2ecc0058bb90b7a2ed42df84e50f8a2e943b48bba8f8b199ca4083e91abd1d6600587c517710bb64b3800b177216f44738403176e180c3ac89f3260a075c4a182ed177a132c2638ba5176a2ecc213c39b084d1d660058bb90c7e2d943ac86670f8b2ef42288bba8eb318fc5b2831908062edc2d8896700162ee42de944717661d640a58b2107d241ea3acc403176e16c431f90c316c9100e2018b2080172c84533800b176e100e0ed82b715422eea19dc5ab2641018e39080628017002c2cd8bba8017100c2bc8bbd1d9e002c2db833b080615e45de8a67236e33042ab861f059e143c2a0889f1136174c149829d052a0a7c83e8f0d02fa10748ea9171061e45bc19883b3161207446ed456f964214de14c83868807143c20189f30b62483429b833b1142150c2ca44038676299c00585b70532075c9ed8bbd192a2d944768b208677002c2db889f11362b4419d89f30b4e0a64533860303ae4aa437586e50dde) (ReplayFast.packedGroup 6 0xcbc5a9890500d60eac17e8e04865f2c9417981b78a1e15e4a2781b6865b0cb45928071053a0cbc1accdf10c6e37fa197c3430f410cb61798b25049a01c419685791c650cb65928071167a0a741a18b53075637ec5e283bd1c4909361268b2485e70a345ab8b5109462932146c1b1149a2d44592828d05e6276c0ee87210d964d2a179ca4d03b627345a382f30eaa41dc5aa88e716790bce8d58b54851b29345a88b25162a0a1603881db053a085488686ca849b123c59e41b7887e2cc20c8c38f0b52076c0db89368283143c0a08c8681872d5c8af8ab480d72d4c55a8b3d00d60eac24787f080d7030c035414183a2237c526406b828204340a084e5156a2cf408794191e6e0cbc1968ac5032619643388433085e058479c8f3b05e615040358d9a82832cf455a810f0282199c58a8ac50cf63cdc076894c82832cf455a810f028218f42f68191161611a20c8cf3d091e2c920a0cb3d156a043c242814108fa25320a0cb3d02822d1c26d80ed1e7d05063998d111a263cdc79f8869158a1974453831b08620da4142824c81874e1c55a8b3d021e21bc18f8c470f0a1bcc3738f5d129a064479f91190682136c5a384551a2205040b08289018623147628f2b051a3cbc0b18101000a1a3473042f38cce2ad459e8b53021e21bc1ac80ff129a0c6c076836905e622742de8f4285e73cdc79f865d09b63d0c5a382f321450d6655a8b3d021e3b14a0c89071de2344426d8b4686ab2c2c899434f8b7a4aea195c4550982101497f43119aa6126c8a4430d975e2c7c4f8853714c90bbe0b1929e85db4b4c6a142eb968a043c55d42b18dce324a155d32726290a2e07f899c84ff0fcc212427b863634ea134c29d118509864eb8fbe808315e4020425780a2003a129cc19180a0f645ef423f87561fc211dc525178d08ce0288c9e8433086411f41d99762299458f86e30c1623220e0cee30b9905465548aab02a223420d4cfe31f4905de4a89385126105d62998171860e23da0b3d3171c0105261cd8580827f4994884845a82474db487140ef8b66094a076cb0b265604fa075c48b09ae13da072d44f073651ec04f40e38432092485740dd946e136c51c40d98c1612241ea90ce8097012c0738167020d033e4a7887881730c7404c80e301710316707820b1ff502060e891ee80d30c8c2dd86112589018615481e7010201a414c806080d301a406285a30102079c15483071f260a7494b89ac810335ac14e8080819307644d940c584c2020615483070b0a3fe2034c2a903ce27bc1da8061860e3e4a023c59b0b4e2892021c777113500de2d08219057a0bb2013d0111c7608347da4019a45a0f72007c10701d6119a002c0370086003c00281a0801f009c7e281811e4606147e5847b1f0a002a002c00f008600140cb8dd5008e455492f8ee10032047408a8f22808f33dc01b80050086003c0cb866904b2011c12b8ea4801f009c7e280370086068c0c08f23030a3f2c23d817f1eca01dc0c18fc102e243040d28dcf083601840028cf71baa3e14067811d1dc232b47dc85d104de3f3c8b885cb22de003a021c0271f8a106c0308005006e33dc0a7816902c63b847b280dd1baa04747918181008606a4034919b031a11b2034cdd5019e33dc034834f194e3f046548fb7274a3a942998d6480d3013c01b8068808700140b48ee11baa048c7e4816d006e33dc27f865500863f0c02780699706102c1588ea4808700140b18f6502d23b846ea81231f9213ec7e584ff09e2010c7e384a90bcd010e67b800502da19546ea80cf02d23b840b18f6501ba053c0138fc50836018420488b70b8e3edc7528ca9226e3f02013c0051baa009c0218ee110d2016e8aa86970a99010e6ea80271f8604747918181198a3d941e7886918fe002c7e384331f9612a426b85e6804f001401b8cf7004e3b8408e8f230302016a013c54d02d2455420580470302119486b4005800a3c8c0218fc304763752002c0271cfe032c0c091ff233604546628ee1005a3d940a880051f8a01846ea8f850246002c7e48069093a13ec7e5817701020bbc7e089ed0189020689b938a80d306048cd87d101e232e2002d1ff1dc239fc6628f6502a2060408a80d900863f0c63988691f9600147e3405b9f9a0ddc07783bb233606342a740279d4a009c0218fc31baa3ee402d8fc706f24e8c02a853303ce0e8c6e8882c80b7009c0a78e7f00863f0c6ea8fb90196355434485d1274a45bc7e7853300d215fc7e2854124ad009e0218fc31baa3f3402d802702923c8a013c03719ee06040d180f1233648042c28583005a009c2ca405b9baa3f2486b81231dc20394a16404386e239fc200838b0086016c89b808080b707046ea805b080244dc064822f197a1a3c39887a309e21e841af8367045e32f43428fc1038233dc0768e4104961952076cfc1019601d4392817902ea0c42064d1371f8207046ea805b019601d401b80c9029e31ac342871705564944134827f050a1c940148fb71f9e05e40ba8fcb07be3c8c7b28fc701da4262064d1371f8207046ea805b0802032c03a803701921cbc3968c8b055609a413f82850e4a00a47db8fcf02f205d47e583df1e463d941ac8fc681931e8c2788dc681033f0403f808101063d947db840f061a2182021cdd51cfe3ee40648719008639fa064c4010d12031c06485d1045e)) (q (ReplayFast.packedGroup 6 0x15c2218b6280af1734287861b0af213c464a828f09da14ec97f817f00ad17962e784cb01d62ffa2e7c4cb0b9d17362e68443175a4c6c2edc66b0f691736221896489db135c27884e509da173449d83271c721ebc45a897f0ea616ec6ae91ad1a7d17368c984f109da04cc5278ec90b762b922e3d1ab006916ae2dd8c3685df0bbc0b18ee284af0e6c69682571e0d1676282893703b63df22c9c00f08dd163e2d9920f139a17c42a187090afe13d42c0858f01c24f0486480c1086233a4910458fa35a0d0488b8a948b030bf410e4553851e47ba1f1c60307c6200c323829303a21c0c7f0825e8433168410c421b8a1e086a2a4cf07001114f62cd86070b7607cc6f58fdd18a63c3413784cd0f3d149614e81f28a270c9c9804509918203541e58dd71a9e370227bcf070afd137e67081fd19d2523226cc05305c2041c93b8529271d04de24d86650be6190c2338739026e153487c44a389a220c2244cd53093620bc22a816125a912062d9849688fb16ac38e44778af24332216cf6116111006300840085df05fc17744278c861e0a132c6b304c9109628b8f82884751ec8d24189831233f2110c37f085a08843d3441f8b364902200c59d15950ffe2f9928487eb169c68243df8a2642aa1eec0ff0996056a1d9c5e509010dc60768f36869f190c11a93dc869b03fc94985750e990a8e2ce8508851f15e414791030b621442126c31b0edd04662de8c53232e0d3c7ee824c80df071408c834d159e01bc56e800903a61e34373837080df4cf41d989390c0619941ee84c515a6126c037882f033a271429982a905fe0a8a1eec6650af22b642de8943138a44840ce84768767169430184cd1bd61d4c56e87af0af22b647fb844109a220c456a434d838a0f741a6857915b216f41ef89c507662af47358fe887bf180c4a18f25084e3c421d9c66707e207121a6c3dd15ba160c0e9850f0f1a475c3738cb5108e180c16680f9073646940d889c51e22379a08cc11915ba181c312878d0dce0d34004837183a22c24556434d81ca24e407f82cd03a2514408d4119869a0dc408c83b307ba24e407f83f107be27121f8c00d0d310f7e3018de703ae44ea1eed339138a0f7455643b3955a0ecc99c89c507bb14dc56d43b39e4a126c2f54119869a0dc417f881d15b216f408c43718c06199c3328abd22e61c3c1b8875301ca3c921b8c59b15b50d363018acf0b4a0d343338665157a2b5426484aa869b2b3c2d2834d127203fc26690dd056e2ab21a6cacf069a27140eb8371219a219c0ce8d9c86e3169456a84c910062ab21a6c543224107161b88643069a2dac536800b0c2207145e986250f1a1e2c373907707662f243348b27056e4e140e8854901fa25b4961948113f10ece9678bd0838b0dc40e28ad7069a2dac53687ff164e2f242208bab139a27e429b8bd086e3071456b834d16d62f041b883b309ca1ffc5e9437186e22f4c1d9c6070c4a1e2c83b800b26ee2f421b8c1c515ae0d345b587ff05fa2f2426a84411a622eac0f481e713f23b0c7d241c586e20714593839784e6002a1c9c83700150dc61b883930dca41dc9868bd08727335c5364371869a2dac1b8819d17910dc6593832714da0ad43e2434d964e2f44197c00b00d30a74034432d9b32002a126c17d083a09bc2c941c58a4a2f020dbc035006e0dc418c81b71532141c2dd824d0eb61d9c05b88550b66071453c424d95be0dc401b824d153e06dc54c86010b36273407792830f0109360db8a99006e0dc418c8621049a16cc93f41b7836e0dc41968c95153e0cbc01b432d806e16c40db8371153616e41968a9f05fa0fa469a920e836f06dc54f8a3b0b7634f403541b786e2199c01b834d153216c418c81b714f2003432a434d94762a1430c8adf006e16cc035832706990e46480881886e300d42dd859b14b60dc48ab830886e30a7452d436d8a0a1ebc3d887570ec646741e08d1a86d733b43c0421b8c3615e48b2853a806f0dac1af8a9f0436296c33789b7006a01ac0338a99192a28ec85d8037064e175c071436b8cde26dc01a8a9b00d6163c021d12d0085086e4db803506d62a6c10d806a86d700d44db866f26ba2a641af8a9f0af2514456f435f806a51d44db433f864e038a197c06b03a61e5c38a8e59065e4eec52d432f83a61e3428785ff10520cbc49687ab0ffa29e45478a030c860f9ca3290e0865f4ce456f432d9536114401a424d953e2a143058a79006a16ec12642f391aa0fd4826424d8a0e18941ff833e836f10fc53541b1905e4a546a1414190a62c22061c29903ae214c961406b85e601ac5ab80c303a2002424e8f06818705040358b57049a030c5a986090c461e3437381b705e64ce40d841b7949a4a944a6414180d62d5c592824d01862d4c4ed82990c12188c3c986cf2691030e0358b57049a18a43c686e7149a01ac5ab824d0c521e3436e806b16ae0bcc2878c8703a2030c30f85ff10de475c0a082c7059a0acc07c911f168e51a482b8de7166246944ed4141a3ae01ac5ab82f30a1e321c0e880c30c3e0b1c159911f168e17fc82b8b310b5e0e6c99c89db0532169c92440c380d62d5c12682f3156a1834311878d0dce030c0a08b528187030c035c32d162a2c94179832f168e06dc5268b2500e22cf45a9806b07560bf47028c7509b6382a197c32d162a29345928071167a) (q (ReplayFast.packedGroup 6 0x1c46c6849515d607d46c0809d9b9e080a043c07d21d2021c51b800b00e20d4c04e92271b0d027603e800b00e243a40078a3703ea0d4c0e082e1077602744d9829904261b2438593350069027603e82e10cce43a418c809d014607a493b857f19a9028e2f980e10e3e119c1ab83610fb102767c58257069d021e0058071001e07048748087127a07d415a91af03a2076c0eb8987026e2452043c00b00e243a404380a3013a2722051c1c121d22bc40ec82cd0dd61d6c8d58aed04ae028a0ecd0e903a2076c57681379e0e028e09b947c810f43a403e800b00e2003c0fa82b51eba0d4c8d786eb03a2076c367876504260a4c1ae8087014617cc32585f1069e0384233826710f20d5a051c6671f164cd460a4087856a002c03881f5235e075c3dc8a14801f002c54481c1131243a4176807101fe2c0c00784691b1a4cac05a400f951207048748aef17be064460982b500e2199c170800f00a6041c04383190b623e2ca23825307de161a043cbdf151226240518a1319be075c0438d66801f01c446d8a89001e119c00d89d703b10bb60e090e915de002c54489891eba1bac3ad80ff16060bb41aa800f19aa014427b43559512262407f838b0736304c3cd81db11fe1c240f48a1285db2a24237870507160e6c0f48c13229a284a02cc059118109de2218d0a83db16ec60c41d98186284a0e0c00b21d207040ce81d90b6616bc0f3807103da12546e4820501922a1a102c1db0c1107b60db8aeb181e3d7c60541d98cce0c6c05090930ede1cac27287491f7e119c7ca9019071612542d181db0d6a01aa0e0c19d0016110c21f8bda82e310fc5ef40dd8efa441c827409d83ae0b3437586cf26a101f60b8809d21d201f451b8a3301ba25d401a40dd82e243a451b809d14660eac87380dd120a44fc0388d6c80fb43a4873807d013a05c40ec81c1244e0d220e0c10f038107661a48327148d07061d5848f113e3d445858ef683430f341e98e1c82e306843338171056a027403e863d0c0a3b4437286f10711068687381a1220e3eb4005417183420e2c04e866702e207049af86d68383439c0d09107013a43a403781c1273e2bb20e0d0e90cce18f40d090e702e2067432085e90bda14bc29983a10e72041c0168201194e3a920b8c1710a32199c31e85ed21d201bc2218aff1f7e44920ddd1010ea620220d0c6671ae5060e7eb8dd907a20f2c7e8417582ea412c1e58e2082eb0f0c1e88e2a82a30eec1de803104090276333863d0bda119c0ba8151013a199c32090e721d2441c2bf853303062c045e581a11445060e333864121ce15fc47885190cce439c0ba809d00fa18f42f485ed21d2110c4fd806f0b4e0ad486e84410305068615a81d701863e841e58fa28307132c8488fbf12f905d633383190c7a17a47c581718cce1904873857e82a3199c31e85e90bda06740a88319210251f429c41518cce18f42f684670c821ce40ce8053020e00b40f685e921ce43a41008ea5029323c465340d387d651b204ec0d321ce199c31e85ed0e7243a451f809d06aa29ba069c1b721ce110c537409da1ce2a2203ec6670c7a03e48a1401f901642f200ac6510ca6193484a83191dc6069400a807d09f6007c22a926718d23444689802d01ce0bb40f5401f86321944329864d212a069403e849b002a312c771801f19a2027485e8e4302a205248fc8ba70016228467280d31e29052618c81d10a6605d40a4415186323b8c625801f1c8642f40e8858523f22be45d3800b19ca36ea0a4cd7503b2002a04ec653002a1944326909505c24f3c27a407d8ca21934329909506323b8c03e81a50a024114277407d802a1944329864d212a25a4875882f07361e6a00ac6510ca6193484a83190d023b8c0d2868d002a32bc68884e3108a13ec40f825d21d608b40168834802b1944329864d212a0c6477186810d1a069403e809d003e07340a4849b1e2a034c0c18015003a05c200ac0d7034202c40d2849b1dc6054400a82e102e105460168031020e42f418381508307069424d8ee30d020974116803102e342f40b84149813a01f432886530c9a425418c8681034a4e9c2c980d7003650ca09ccd9d2199027618c86510ca6193484a807d1dc61a0434681a519a2007c0e68c5f013a04e472140d394e62cb42b78bc6813b194c328864d212a0c6400f81391e2a034c04e413989361622069cfad093611940a88f14813b4ea45968f73178d01f632886530c9a425418c86811dc6069403e80d3103e195c0c181850d1e390c04e87df012e42f40dd8cdb0736140422f813927ce22ec0a481c123f23ef209cc84102724e54426409d81a601f42588cd9013a11b41ef801d04ee42f48b1468f86321944329864d212a20c40d2468d994a316c06b8dd28cf708d49e0460983ae28422fac59b1bd5124624c849100151796a298034844f47240354059844e2ccc2f2811f00b117be799811d1bf5089e113934f041a082c76a45e79d62400a010c69b024200822f2cb3322b1176e14c93288b9b07d457144ed845e16d225fcb0900d5015e22084cb00ae31443a6929280af015c22181c480af110c02b40eb81f2108a02bc4ed06460c9c2e784d70c22015c3d7865f259e2dbc56d8bd7192a23aa02bc0570dce12fc26580eb006913b62ed91c280af13b435d805689db132c2218a650e52071202bc5e5029e) (ReplayFast.packedGroup 6 0x373c86085cb11d616fc13840b581361e6c23740a380820eec135409b813611bc39182e121d22c2c013810c813743a43338001013602740518c230169028e874800100fa026c1a8834f0146199c04e82e124ee326c29783e901ba1d6205ac05900f9028e874866700fa000404d809d06a2186c31c91a3069e136402c409d9ab62cec0208c5c8137009c000866721d2026c04e804118ba373c0fe409da1d2009c04e409b804e003c87486ad2182317c2e14087804e021c22a84e4810f0224000846725fe1394013cd29033a01f400790e923460004333835306c20d741a7876f004e01047c58c750872026c2e18cdf2456021c895409b840603048e68686804f43a4000807d06a60d3c1ae876f004e067433385390bda17dc22b84550c7231c42da819f06c215fc33984ef0aee030426f40278cce411200dc3db1ab6009a000d0e90cce01f400786ad06ba000402085af0da6262c0aa400180fa0004874800f01361ab41b0801b023e02d40518a051465028e087913301463c5a05ac9cf22663b0c4d7409b801e01f4874809b283200040db848b00361cac05d835306c20d745bd876f006a16bc0f380e900b217bca088beb0cb202d421b842f046232ac2c640bb801e00040db848b0176039c12b40bb800206dc874809b283202ea04dc00f000206dc24590e9013644fc08b80e7030602ee00d8001001e43a405d89ab03ee26a205dc01b03ce003c245801b00fa43a41b091551182504405d418380fa006c000800f21d203a41a983610bde2dec14c80b4822f0bd404dc01b001e00040db848b0136039c0f3800f00fa06dc24583611f2a226204dc00f00fa00040db848b003643a404d87230f0e0d846e781fd1181026e007807d000206dc245801b21d2026c9b6846f06c2430485e839b1f2a11c40f38e31041a3eba04dc117233600b466f80bd1f2a07f4104401b801e000400d81b7091627340f48f9509ca356200dc5b30632003c87491e50d5a006a000c00f21d21ab400081e900370554064823518e100060c881830002047c874807d001e1ab40d681c1018202bc1b085c3282207f400d8723013602ec0e781db139e44cc0e241cf919e073c07f8910838306b40c8800121d201f400786ad1a520d740cf8155213a1a1c4178311065506b60c8800110d234a42198c71033e317c5cd4191833a00020c1c0011e0e047e007866721d2079c66f80410b5e045c4c5811f02ab1cac38384750e4d047e03e835d199503263a4872b08e61c1a000c00101921c8c08f850d00a23c1a08fc00101921c8c8748b0b26da1e6c086c00f00fa43a41b08dcf218207f485e85c2820f21a420740c9a1d60004234846f073617cc0f481e7001e43a499580c9023e273c76e8f1b023a3722064d13303ce07142df891f021e043478e40018cce0c6c000846908de3b5c2059092800343a4007831b01da199c06480f902aa186415a8001091e0714087848b0e0e2f340f482cb03ce0cca000c15521d2199c007831b01da0324083913303ce071448f800082ab199c18d80c9001e43a408f810703ce273c000411f891e122c56a400180fa43a40a7835306c205a40b08fab11823e6473d8f63282200047c741078e564202074c1e71d963b7408789ce81cf0c6c333872b0da5032636985f31f7d028e14c89ae801f002c03880c901d2039c00786670c3618e42bc90e90146079c0ed8dc91afe308c08f8d948147032407481db001e199c30d86390af2163c87481c1019203a400581070a0e3d7c0518b4a820f2bc40c88be081d3039c064800f0cce186c31c800b0af20704874898715da01c407f82b501862844333861b0c7215e4005870503d210fc5ee40e78192003c333861b0c72002c2bc81c121d20b84073927700e203a44c38aed056a030c50889cd03d2300ca128133167d03a6874807d001e199c30d86390af2032407c80e70716002c0e082e124ee014c083807101d2118c3cd8b0b03b615d447f87091b2a1b2c0f4938f0a9e0d4c1b0821113921544169850881cf070400786670c3618e42bc879b0016055403880e682ab0704417800f0cce186c31c90e90192180c2bc820503b60c644c38aed18063d7426384670dde17cc858864681cf37241e68dc28193003c333861b0c72002c2bc81c100fa2a1c038818305c21e6c0738155019226cc14c83611b7905564178a8308ce17cc01a81e914ea0fbc9b340e78382003c333861b0c7215e40c1879b05c22a1c2d1800b00e224a41c5805324ee041c0738155139a07a45419425026629220aac929019245546b38da902aa42d20c1c183001e199c30d8639001601f40388579150e43a451b8c2308de0e2c6be835316f611a416a82d10896100401a418381f243a461180f900fa43a451b8353244e2dea0a8c1db112101661b08058826f0c9c1a440b593520c9c4d540878a6215fa007c00b001e07048748071010e028c0fa80f9001601f48748353026e1dcc1008cb70406356c0a8802d035a02f40a2811716f6512c05a8e251b4617bc5f58dc91b660ea406d80790462011433a8420816b03e405a800a826f377408f86ad1b2d028e51b80ff1279021e0058071001e070403e90e9010e028c17083bb0e46080409b81f5146e2bac24a8ec70d4a0d843738dfd118104de391800b030637846ee871f0c5a466424a84d91b7206dc78391128147))))) (q (q (q (ReplayFast.packedGroup 6 0x132c0748ceb0d7a1adc3b391911a3a350443d40e981d201dc03c88571126166c0cd407580ea0432048c07301d201dc03c87c71a821f2a03ac07b00f234743b8870300e601dc0488d4100ea1f1a048c0e9038101d603d80791a3a1dc438186c100ee01d46a0809110190436074810d00ee01e443d889311f63504191870311ba1edc30884a30cc5024607f815880e701cc43f80730276047a039c0e90122045c03b80791aae01cc3f4807500f2203414b81d7047a137208bc0730fda215c03b8079037e2042039c12103160624739807500f601e474480731d56318c144407380f6062403a818b00e63adc0c1811680e7062c03a807b031239cc6278eab024201cc68f8e6503063acc0e7847b1d5a064403a807b00f20f5c744419180ea01ec2aa8eb4824301cc0c58189030601d403d80c11ce6347c7328eb323e63aac090843503b23ab2090c07b00ea04820c4c073032a030405f8431067a06440c44195830601cc0c58195031234e40e4807500f2313c74281fd23ea20b20fec07900ea34e468f8e5d1d1a428474381d988f6073a0e4c0bd058906260c58d3900ea01e4642807303921cec19c8189105a18741c241c980ea062c03c8e9103063a3432e8e84832b01cc8da81951a3206460c88183031601dc03a81c91ce90656039919e830701cc27241219d6e045e32e8eb280e7062c18e8073024216cc6618455032a345c0a1803300fa0a4c3ed80f9022e060c0db88111b3220820e7c889064621920cacd11030a19c2090c1210329070642b8d691021066e6808810831701dc03d807903160264090c4410241065603b807b00f2062e44788fb1a3a1dc43818d4100d5048603b807b00f222144638d1d0ee21c0c6a0885e821311b46a1845707dd0246074807700f601e40e0831d0212479404882510242058c7b44121863a04248f282510cca520403b80790316320c1f780bf005e058c08a8f0b00ee01e46d5812109363daa0c5c109063a47940ca82f91aa5024633281092902436c03d807500f2062c69c9073245e3a1c0cd84b71d1a331472e847b1112235c43288dd06461a0c2dd809083370764839418b89361994280807500f6073c739831d021247941258e950316066c40285d11d6d073e18e810923ca093c125807700ea073c7368e6719c2081c73441d9a64620c20e7c191097232fc39c4191a33e481487e410980f601d403c86430212073c6428191191d073e8de8108838303a40e041c99ce2197473b41c180ee01d403c81c110221f8c40683f50db646446a041c18392070442b81cf0d861c4c26e41cf80ea01e41fa41c980ee01ec3fb87e91ad2060c38080f90e82354c25987fa838301dc03c81bf83ae0722074c0e9021a06b624d800083234814213413b8dfe1d9c03c807b1a3a242a08fcd69107103a6074811f027623cc03b807b0f4a1354485807b120104ee09d81910986090c03d80770f4a01dc3a186c10e060f746b4886500f60aac41e86670f8e06862c090908323110c40b41839a4235a209dc82500ee01e4452886b1ad2072437e86ff03a243543b391c901f204ec6f488ef1a8a23a209dc43d117d047e07488e511a601dc03d81b700d635a43808741096503a608680e9022f01ac221885a81d3199c074811700ee01ec03c8d6903921bf437f90d50ece472422080f91a3a07444638de911c2240a074c07b00f206dc07488fa822f090441080a100ae1f02086c07b00f220e4485887f01d335a4073c8010dfd032e28c862100c10326950822f06be074c3c59077006a06cc84240bb9dce3cbc08e8df0802f005c72b40b5844e06da051cb2d17622f1c4b98bd70266091a04ec37724ed006606583fb0032023204dcffd04bd021e3f58a5080fb480c1334059859a3962013d12f03d5008616381b680374b6c019400f8c8e437437782b7059a075c4f140078fde26fa000c6670002009c007882f00fa021c0c984e508de041487487c3114615340b083610036119c2f9909108ae026c1f785b51ce608bc12e9411044a02d41048c490342105c003401b8136003c043866708ce17cc890800100fa115c051830d08de0ccc14c882f07de43a407683610a9a00842f3400f810e43a400780ed0cce006c02c80410a5e441c0aa909080b343a402c866700020274a08809b010e3a6c62e8d07069e42442da825d012605a47c3405980fa026c04390e9001e03b40008667017601041b085c306ee49dc02c40bb8036021c874800f01da199c883815511e2424200dd0e90136199c31c861b07d20374475801a8137021c18d8667013602ec23385350a66165c31c40bb8136021c33385ed0be618e429890908137021c33381e709ea443c04d846708de17cc1fc9449212209640df8255000220bc1f79073045e009c05a84e5017642f420b8007034237d486c87f2817709ac00384190ac902d60008027010e43a400780ed0b7e44cc8c74007810e11bc874807d01da02d405d814f019632f41a9816102761a14666800706de1c94806826d1fb502ee7408d7904163a6205ace1d1faa082c802409b89ea000402a83a2810f026c000808700aa02d42998c66816b026c04386670c724b1c2f484690e461e6c3c38535241d021e333882b0136021c007807d21d218b405a852b01762c2c91580c9271d02ee05a8667004e43a44e980a30082021c17a846b2656) (ReplayFast.packedGroup 6 0x3240e281b71af6130c1cd93bf14d10b9605182e505db17fc8c58d4685cb03240e280a30bfe17d445c81d30f1a1d4c45082d5a8ca275c07a40c98146074c3c68c5105aa028c0e9878d019216cc24b82e48193074c3c59077019227f40d989f685cb51ac01a42d58146074c3c685190bfe3b7c3a98d490146074c3c6875710aa0e2c2838d7b0f16002c305869106410b4e56089f685a30e646d040a38016028c5b88b2d00d22f5a165c58301c90b162d283ae81472cb405189ff059629ca051cb2d17ae29cc16282d3179e0b44a3e80330c86028a169cbd705a225cc2658a730c062b1c3d792cf00150b46596819d179e29cc1688bd7058a4ce42208bb085a327fc165c53717ad0b1615b8e4703890aae18e84d2854f39645848a0085170a2c0db418b8fca062c73c8e92852f16bc18b8c8714120e6c8e242899db645ec8d9427185c24f3a136c49d1dad096665d80fc84a728840f642518c42093e00e8582848f39648bd92a281a711548818cdf01a64ebc4a2422b8a8e26120f6c4bf036d01be0378a32827304e44334171801605c4544822b170e2d041238c1303da4ce47288988848f08ac5c38a89050a002a0f6ca131512075c00585a704562e1c14b8071042a1b443bf81ed0ba508ae5448c19048e0944127822b1232304a115c319181a306411586670b62511c1f88c050ed22f7a127cc19049e2a2430184a5142509460d6822a848f2a24115800104a2076c1234251849e2a2411580011542091e60982470456199c26584c9098626245ef8c050636190c369424f95120adc5a0422b951208ac60981db082608ac60981d30f1a1d5c127422b88262a241158a130632094460685b125963014019800903a22f7c2d284c50ed909461288c130826094c30388db08822f7c1cd94652672275c4c4846709961214a318c1884a7284c1158a8884a3104c54481d30f1a1d5c0ed824fa3563062123c49b1819046e08d892f190d08c615a860d2196074400482a71bd108ae0e9878d0dce075c5848b4083ab075478141c182fa0702113c6371c69087e068841d0475070612383308263077423e40d98b4e075c401404d99a6232497e92e6809748a40114033801a51f200ec01d0a1e187c0e9878d0dce321c0e88033009a0b1c16682b301f2447c69681d30f1a1b9c0e88b0925fa012a026c01d03a61e34373850f190e07445848033009a51ec43e88610f9212446d7404d8a1e321c0f0803303a200740e9878d0dce275c0268643001a074c3c686e716124cec500876c806700cc99c850f190e078400e81d30f1a1b9c0e88b090c3e03644eb804d02620c742d8850f0382451413187d901c249143c441c1a672150c299854d07bd0136287861f0b2a01342fe41318c4208d40ce8307178a114c37d81c1227a4e2c9be40d990ba10fc430403381b251ec00e81d30f1a1b9c2878c8703a203641cd910319be01341cf80331a0607e41cd861f129e143c23685f30262433a06cc491003a074c3c686e70a1e321c0e8861f043e03648bc85df25ad087e88f822b009903660e9878d0dce00742878c8703a22c2497e91d701b2340c66f8e9c81b317fc18d8b0f0fea2c4a026c5fb05661efc236404ba6761db200ec50f190e007402580d905520e6c2d7804d135a26bc14e899a81b351ec2878f4d03c24ce4006842305c24382026c5af045e0a6411382a91336294a025c01d0096089c529843f14a9012e01a804d003a143c643861f03a61e2c83b878d225a4b340f984d1052603640f0824f0c8632bc22a91cf097a16541ef8217009638fc131404d803a143c64381d30f1641dc29885b1092200d4118804d01b30b944d8404da59a3244268829b1a264dd200ec0d90cd201342d8831928fa0fc424880352596401c18f819d003a0382026c04d0922087a026c50f190e094406c804d0b5e067476d404d833a3b6c02693d284a3187c4a740d9836e4bd42878c870c3e036499c8423001a4e3c91540d9836e143c643861f03a61e342ff894f01b2169c3a984c3088629a206cc9b301b2253c4da424fa6ea092e2928034848f0c3c11d4243a8ea48e208cc5af27a501ce0398118848301cc29e402980e600a211ec07319c508ee03991d4802701cc009423780e64572066c437019908d685f806a846348bc45e843122060faa113c29b03e600d2112c61f27c645842b642138be2511491d80e0842306d4070420b98be02fc08a42098b764402102d1271a8507f639e878e83b3389431b8e28839f237c94841c98c4a1e3437382cd24b618943c686e71612252c5a691ed165d070605680af10b106fe07f910483370a6414e89e8832b0d646fd419180120e7c5ec8c8683171f9425682371f25062664d82a88307378471485451c7500860db93870041034e8818cdf01a504ee3098dca824316ec4d3411f87164efa00ec3ef006200bc00e84571095045e07c80b8821b4cfc223865e81d30d4c0d2405180a203a2051c23b01450146391805105c214ac183830303ca160c152947d001a0fbc87c819f096103a639180510a860c1ca3e81e481cf11ec005407ba242440a03cc5a125dd01ce03980790c4a181c039407980f201ec03c803480f71e348e58d6910f501e6039807b00f2377c0e94091a1ca0ca203bd127084501d63008df880e701cc03d807900ea01dc3ee80e7012101de03b807b00f2)) (q (ReplayFast.packedGroup 6 0x17c394803483532b1c01a40e781ce2dbc06b8b2a81cf166c073860300be2b1c3bb87610a8223ac22d85d30ef6081c09bc8031619032630180488167166c300836a80df0bf4037406380c602cc14d834300be15041f488eb12860aa469240b39912018a047c5bd261d018e031808f135e00a4000849b036e002c2de80b32635023e03180290cce000402f80530936002c04781c503ce076c23e89f701920d3448840c98e124242047c0290002002c24d866700be1504029808f13ee4c6c3d787b5088247a43a889f12526433c48883d501421f3a047c60311d6250a031ca5300c6279202fc0c900be023c0298029135e28cc09b8581241d04de02f80e794a636b47f440c9826e291c02fc05f026e023c4ea805f00a600a40648f011e42190c332944710ee126c72f8b0c81930b3c3228053005216741a481c5063e414499c834f241d017e0478541005203244ea89c503522794000866701ce017c0dd82d281cf014c01480e7049906a604780c91911039e3218d8301ae06744f240c98b7a150402980c901ce0c7432a83e90749039e02980e703522ab478880d70c8621dc55e41a98a8206a40fa805f12d107d601485410377126c12b886c835300a45d3849b10da5194a3d826081cf039c75484cb1f35039e790896b0052273407340c98052199433380c91e42039e06b8f46819300a43338651019200a433386650642035c5b484c916c5032699c81c501de2dbc2698b2a811f0324031c063011e16f4014842b11360a640eb806f0eee1de43ba86e70d9a41dc9d982c7276a3bec58682b303e20c7c92e408f8b7a023c44d40c98b7a018c30780291466291c0398a53001602cc98d87ff036d02ce3d9867d113501ce14d93ee80c7183c0fa85bd11361de43ba86f50ec641dc30b854b1fee178c07382da80a7014c0398a53148e0cbc01a405380a60714039806316de194c327864b1f1627942ed83871619018e32980290c96014c0e285af0c9e3e2c03180c90992133405989f7122212244fa40b38ca600a43258053038a0a6c03180c9099216bc3278f8b00e6075c15480b3093604e4020853107d223ac7ce40c98ca6193c3258053038a3e2c2d7830c80c7180c2cc84aa80a7014c039806313ca2dbc53f82b71619018e029806313fa16ec06440d7a8164e0a031c06303ba0a6c47685bb1655032648f9346816727dc6a48b6904320c82029c5b300a6032405940d18a0e0bca064c0530b6601cc2cc91690eae1ddc2dd874b1dd1014e039805316de3ca4595405380a60b3c1178e470bbe16ec0ed8f55268e2a74960817d0371014e2d9807300a62b3c5d78b6328724c4a029c029093600a43258519019216ec28385b3001609d40688ad321d6364c417805309a20e2c72a86d70c362b62068c2b5001601cc06b80d116cd035e192834681a3002c039827320a20d1c58640c980e62b6c5b782b5064a0d1c00540738052000424d80730b62071406485b3006a02ce6a4872880e7032403980d10166071456d89fd08060ad49548bd50dca1bc4014800b051e043c30c90a9043502ce06880c900e600a42cc81db01ae2b6c4fe8721248e0a6421580b30d961ddc3758bd5010a083c19d875b03e216dc40d85270a060e2c083922081af14642da40d1806a03262dd80d100e6035c0338e49135e28cc2d980c881af0344039806f0a260c9c3d886f50725034652380d1038a194c327864b1f1601cc03780d70dce4aa44ea40d781a207142d786530c9e192c7c585bb005200043bb889b13e2110424d89f681a316ec039859901a228cc0ed91691a461d6c3ab8777113627142d98acf07ee2142068c0c90b7616cc48f91ab0eae1ddc44d8f5f135d03260148f5f14ca000424d8ab080e701cc2d881c50b66028c0648baf08822f32064c2351c920122051c1ad005101ce01487e705fa194c327859900e620742d7852f11d60fa41868d3320520ff44a181bb0c1e27ea039c02905fa0004329864f038a079c48f800b00e60da462180d70cb6325c0d48fa880e70c7c30892c113fa0a646518f9280bf00a424d896a80934bd40db4029814617fc0148d4701460324014907105da17d40e288a10066074c3cb871522e62dba014c0a3005207140e9878d0eae01cc2e3803510aa01240e9878d0eae1e2c83b912d00be002a039c0a3005251ac0e2405f90aa16ec4738228805300a405180c905ca074c3c686e700be00240e89385058e178c0ce81d30f1a44b43228b2b0b7614942c883f716c5017e01480a301920b9428c80a304620394127806e8053028c06482e50a3219143038029116625c4266807317aa08c417a402983a61e3489682e50a3213c40f985bb18a63c34137841d01a2017c3e680290e5a11243c8823105ea25ba02fc1d30f261d9428c824100be116c11888ad05eb007403742e5902600d4172824112490b960ce82e5135e00d44208a53053643dc00e8a6e85cb16c418e9339006a46ec965852514a5032606481c505ca0bd417c8de5267235ea17cc0c9038a0bd417280a305f24ce4004800b0922074430588c906410be606481c505ca0bd44b5947b05a90bd606481c505ca028c0e9878d23ae1b9c17a82f912d60b4c69680f903ae0b3217cc6450bfe0c44a3d839b05f2027c64c88791e8a01aa188c0091e8a0c8217cd47b0736027c43c81d1161206c459142f585ca) (q (ReplayFast.packedGroup 6 0x4e24c860700c6020407f81d323721e343ca87570d721b9c39085750cfe03ec15c81d103be09fc02e812d024e01b405a8013071a19140af815b011a05cc0a68684816b1a2435780c702b205cc09e408180de2a5c24c860700a64b5c52c4063810201bc4cb86070932188c3c6892b00c600740858990810301bc02989931606260c1d5858327a1018e495808100c501be05a806f0cca014c2c440eb891e2e0205ac49b00dd02862a492191bd101be03780a100a62c4c4ad80571701028603780b51256028452540b580de02d44a586bb130502d605a859b1ca22d3205ac60328c2324a037c1b700a601ac5c68e51131d017e6288ac7184d014e05a805301d602d4029805f00de074c3c686e70252286c9d98b48825302d4029805f00de221ca2d40df943a4a8461340b5806a017c037805328ea26d2029c0b500be01bc0e991d71482014c01980df12560eb453b40df80be01bc05a8033039a074430381c880a7014c02f806f15222d243d4899080a702d402f806f03a61e343ab8c5100a616cc24b8877006a26545a6814b20ea311205ac0df00be01bc0e9878d0dce475c52081b7131e0eb45f280b501f2108c60f810b83b64432075c05f00de181c0e481d1052e073206fc05f00de074c3c68a4101be51842e7859b180d037e02f806f03a61e2c83b8983259e265202fc1ad00be139400582fd01be08ac0388e0a81bf017c00580df0c0606b407f844300d602d403882b70dde030c1628a1917ca039e2c081e881bf06b44958a4b036e028602b8a8280df02845a7806f0632265c54b8a4101fe472437586ef058a2fb42d98033185241a461740a1984a2d3c4cb8057181101be50f8a97169e14dc617405f80de017c0508c2915fa2a5c7af8c2e8143017c0378a9715fa0ad40508a1f0016032603880c28143017c03780a101672fb4051c43f00150286075805f00de00cc9448afd152e3424617406f814601bc0318607016651ec211839b006651944eb80f908ce1214868859b01423abc57d40b3839a074440785a514ee432c57040a380de018c0518edb046246ca051c423006603e49418eaf0ab5028649581b70b9e2a0a037c06f00150206118893e80df01bc51c89cb15d22acc15b90f080df018c1188a8302f6292a031c0df15ee2a444c880ff1d5d017e000849b00be002c5418ae91802260c7ae80ff1ddd017e0058001090a018c02f892b14724a4c087874f0d4e01c4095405f80c6017c07f893f03ee252a02fc00b00021214037893f021e017c768406f866a4a4c3a686e723922aca031c00b000212140db898f15ea03fc7ae810f00bf1bb433f80710251014e0e6869f247100a61e6800a804316ec5b0400b805200840d6805f161a014c00580290042199424d80410141017e029805f00160204677405f80a600a430d8021219a014c00580290af207147248b6e80a7017c5b6800b00be014c0318b29064601bc4fd831d068a028c45083e28147017c014805300422ca43329095068a190c75d406f864640ec00540638052008424d800b00be25bc03184c7099a2f0c5d68d5308aa20bc07c8fbf071607145ea81db24e5018e005805f0c060a7405992a68017002c014805f14de186c01086650936000475c400b801600a401087ff14a600a4010829d148e128c419402180c601bc0108a5300161aec5234021804201bc03180530052199c523800b00ae0684492406f8042017c014806f01462db417e80c90c860a0c80d40c980be028c014806f16da2ca415b800b0cce018c029909112de03fc164866b0dd9028e01080290192160405140c98192028e037806301460714040910d0f5e1cfa064c063005201bc05181c500a6199c848872909963c847248970814700a40108c950af25144774406f8146017c0378b288167166c5ea40a380c6180c0108053005202848f785790a1e459c02a94510a220a7415280a306961c3c3a984c91d2d028e014857928a22282050c081038a4434649408180a600a40e891ef010101be031829d0659018e0148021036e017c5e5805300c607148b391ef0a1e0e6c1d0839903a22ea415285a5177e1314401806a80c706dc0358e4917990086014806300a600842a981c4804300a403780a303b6146433380530016008405090910b7e244a010c02901662b54010828d0dca0c9c31340b3816624e4556842d252502ce19a810f0216251a051c1b71466002c0fb8a4680df01bc5b480a3016607144ab84cb0016135c3008abd0c26168c93e85bb16dd02ce02980290aa6018a051c06f16d2018c014805314a602cc0e291ef0af2028c07281d116c6132409b40b380de294c3018abd16d22c341cb8b670b460b62051c5a70b4a279499c8b628103076c0e2406f80de00a405181b7056a018c029800b01921b9c05988df01020712064c3250de61e12059c06f014616b40db40a380de018c192802900a63fac14e91db249a1c3c37380a3038a47bc0e88152814713cc628406f95aa002c35d8aac80c7017c5e58ad9001607dc594405f80a6017c03180e70632028c059806f01ce07d4014406f81ce00a400081bb00de126c06441bb8146039c031831900be014c059c0b3038901be02f80630c1e039c05183190052199c28c8ac70ec2107c99a806e8147039c0dd8baf0882028c5e641bb805206ec0e280e703eb018c33383f08377) (ReplayFast.packedGroup 6 0x2e1452b8b111c922e22045c08b01462dca045c08b171216ec2d7839b22ce0fa44c5800b011601c4829880702ea089a05ac01d0595022e0458b8a813f2c248e481d1022d022e045809f1709022e42081d30f1a1b9c52b808b1116007408d81d116122c4204fc62117122e2c0e9878d0eae46ac0ed8a568117256452b80ff237e2c42040c2dd18c9014e54680ff1319011e88e800a802f022c0238053002e4a6c0e880d30922181c14490d0802f1884181821d1082022c0238053007e002c4ef81e1138e0204299858311ee005c04f85fb093a11aa04fc55918c2153a00bc1e1002e2afc4eb854e8103002c70683d30101022e0238053007e18844208d2d04ae1c8c3c380330939020602981d1009245ec30391f112f2203a023c053007e18840058841008e271c2488303093a3de42999038808f011c4208081033a0122040c04700a621040e88621221603e413d819d0939011e01f85af00a60744310800b1082011c8f59182808f51ec1cd809f2672011c01b871100d5011e023839b092618a4973878b098641dc00981b1036600d2023c2470926011a029c03f00120c5c7b38a30808344bc62b403f8c421614005862106060c2a009c053002600fc0208ac3001610fc2218b75171a126c418936d16260ce46388327112d004e05180530002126c009406391ee002a009c01300c5017e1b68ff68027014c009808b0002017c0f4821d0c6e150a02fc04100be221c05a81cf0c02020451c40b580821bac372875b20ee46ac57d8b4d06ea38e2045c66706361b4c2d7839b0be611b40b484148083002c02980130082199c3f382fd0b0202d42a0808b21224484297853111ee0eec1de80310182310c0ff8ea4816b004c02980410b021f9c333831b01161b4c2bc8be908820674610408b8026014c02085810016022c5488b49056e067460f80710882030c5f381e91435022e02980410116039c020800b0026067470c408f80e2002a045c1e7110e014c02082fd00df002c0388dbe8083002c01f808b171a12540378041007e002c0388b9100a62e041d5808f0c6e076400580711eb20ef45e28fe4811f3894046c3bb220e4a3a045c03f001601c40208b9100a6126c5c0848f0756389463a883080df00fc029806f0fc22e32037c03f001601c427892c909ca382a020c03f00a601045c7800b0af21874a2890cd1c31010601f800b00a601745c6866500e2126c075803f14b2076c00585190026372439581e7290210fc5ba403f80a600fc0458a9100de06dc332800b1506123c0468a39021e126c8d180411e7a08fc549406f807e023451c84f100dd0236005803f011a110c0db408d807e023c0458a9100a618740468477152502362cd829d0b72174c3bf8715007e0232059c3990742220a047c03f0069022e01f829d0b46022c3a5877f0e2a02361948a4a811700fc3374081936a00d452582bd067d01be192803f15063e54431848b076500fe0058285007d01b61c586d6807f0d0c01f806d00de066c1548053001601c424d8a0d1bf501be029806f00da199400990db0be6126c39c8467008247fc1dc83e902aa0e942dd8c0680df300c6138069169101b601f805f00da002c2218a1880bf307c02ec443001500fe01f805d00160204037831f00be514470c406f81020a6c1178343055201bc7ff408180a615e4005805f00df0c8c221806a80bf169c14d830908860eda01fc05309e20174005805f0af2169c14d86030026053c0eb8071042a1b2c36886cf0efe1c4c21f808f054200fc615405f80a60d0c09c405d853608bc1a182a9001608bc0298c03091e079c0eb8e8280a7017402981d30f2e1c5402f91731725017e040805f00a6004c99c800903a2017442081d30f1641dc3c686e7059e181c0f992cd02ba022c584806f04de05f44468331061e087a045c05300ba092c52c405f80ba014c02f8b8f0a4a309a02fc0530c0e017c0e9878d225a022c04681d514ed023602f80348117014c303805f0102074c3c6912d0eae004c151803480bf014c0e9878d0bfe017c02986450116514c613408b80ba014c04585251625022e029860700ba004c04081d30f1a44b48e586e71612472474781d101f22e3c5c980b903aa2dd2040c05d00c20234040403f8dce1b741228ac7059a00fc045408180a6074c3c686e701022c245a681f300ba066a046c053011a004a040c05300ba296401a89b5053607ca037c29d00a632840e9405d80a60174009808100de074c3c68757235603bc31f406f80de00d2040c1d30f1a1d5c28c88872356037c2e3406fa6662d3202ec05d0102014c009806f270a02360e8819080df00d42dd805303a61e4c33e806f113626d2040c05d00de014c5a6947513b101be009819d00db004c99c80a300c7464c5f2405d802606745a48a9100a601745578a1a80bb014c00981d3237e4e143c680f903a2472c05c9237050e259a029c0b3169e004c0298c292672287c6178537152d014e0098053169e287c54b82b714fe30ba029c0ef185d004e005801300de02040298c2900c603fc61785071695014e031806f00a6004c5ca808101fe01740e882b105990176037801300c6020407f895f23fa2fb42d29105169d004e031808101fe181c24c801300ba474c311878d0f2a1b9c33f884280bb181c0298b8f243607440e68317073616bc5c893251725)))) (q (q (ReplayFast.packedGroup 6 0x164042803f01a6032c00440d3810a00fc06580d280b303f40e9878d0dce021401f815503a207b42f080a124b6016207ec1d30f1641dc042822b232e4b344d140df8bfe22d43a940b583a61e3437380350882114409540a18012074415340858c0e02d406f80a1010a4a6c07e880e810b00fc042813d1081028605a803f02aa00fc042884104a2499c06f808503ca06f4154894f1b3a4e92042c1290c8a037c05a81d30f1a1b9c36e803f02b2028414c947503ae503c12282cd010a055c08c897e814300fc06f815903a61e3437380a1007e02d406f815903a61e5433f878b20ee1e3437381f308a24b342688d29090a052c421891c82b300d422894751376052e00e80168253074c3c685ff035200fc06f81d30f1a1b9c2ff8deb158e169c050c0a113c103f6121891681bf00fc06f8033001207442d88319259602d40e9878d0dce0a9c07e803524721db207ec03f016a16c406f8033001207440e9878d0dce0a9c18c92cb002607cc14989d1042e4afc6f540df816a00fc42081d30f2e1c548eb85ff01be03f409483ad027a2cda07ec52508a2007458c40df908200fc0e9878d0dce037c29284510142007452f40df83a61e34373803f014200d205ac03f016a002c0ce80df00120744292843f14aa4e1458740df8012074401a9385163631540e940b581fa00fa026c03f08aa01346958017013602d41198154819711544668fbe81370e6c3218621277e005ca3e813c809b190c01f8621009a026c00b947d003a0c1c00585830615026e01f8009009a0744310800b002e0074482809b07d2160c0bb85bd26c9026e657845515160b44972404d807e002493381d10c86074c3c686e70c0e253c88181e5037a026c06585350a66002c00b890f0c3e07b48fc83e9092206240268d7709920f240c1812a8197115431092e48137032c01f80092206251493381e5037a188422a864301360584236409b8a6a14cc8c1809a819700fc069800881370aa418393a4807f032c06f803f0136267ca3a891a813700fc065809b137251d401a409b8c0e074c3c686e70922032c07f93f9059a075c4ee403f819600fc06f899f03a6475c31085ff0136002c2c283ad17ee16cc038936923b2383204dc0cb133e30cc06585cf182900fe0e9878b20ee181c065800b007e0b3c04d8871259a07cc0ae852508760a7c14a81c08137037c04d800b01961884292843f029625ec4ae93690d39052e2cd85ff01be026c0e9800b002a1e343fe80130c86052c965869d04b2369419581ee8297190c0f982930a4a074c3c590770f1a44b4065815f27024e142d991cf0caa074410b92128137074c3c5907701be032c04d859b259e17844c3409b81be032c0ad859b13320c6401f81d30f1641dc0f980cb08a230c4149878d225a17fc30f87fd0f56004c5f786430b66473c22a82170135037e0a581590196037c01a817316b1037e0a58159033a074c3c59077019618840ba817301be01aa0bac1d30f1641dc0658621036e037e96780de82e7074c3c691cb0dce4e1404f863e829705640ce81d30f1641dc3c686e7253205cc129814b019600d49d98a2882e7032c5ac947513b90566310806102b2057e06580350a4a29720acc15f03a61e348e586e7013e05620afc15f03a61e5c38a829d065205620afc0cb01462de20adc0cb186614945cb415981962d642928b1682ab18844af81cc829706cc6f5413d8b5e18841cd800b003a262c2c18307204d03f600b80b58c4202d2050cb0903a2028400440cb81fa074c3c687570196076c01a811110a904de8fc800a81fb032c2d484911045032e09b81d30f1a1d5c06580fd03a246ac09e41378b46032c0fd85a30196074c0a58deb09e21e348968757029e124409b88550b7641bc99f841d06de10a20a5c78b20ee1e3489680cb0922052c2dd906f267e13441ea8d1313861284009414b82962df20a9cd430025053668a85fc82972f845f986c7166d04f659b9333006904de59b8e8f16f904ae59a8b0914f9032e06581db28b6032a094c95327762582065c1d30f1a00d424080cb0446074c3c590770f1a44b416783430bfe123409485070c0e16ec9aa866d02ba4cfc268817d03720f543a2844b094e046a094c5a30bc9049e2f9818c823712ec00941179a22004a088c38f0015043e0058d6311ed03ae62183410521015602a8c6681c30384325831b0b16097c67083ed07c1038610e864301d60d4c07090c90016043c1ab9344821f0d8418d80e10c86192c03e8263240a333c75e40eb83a24ce40ce8049046a2c24377879706a60d3c17e81d320cd039e00080c98c6e0872054c0e701d62a8c5ad89a101fe472486a8db101ce2e7405482b70c060eb43a38bf9098e004c00586430d3a032451540a996b62a8c05480e701d703ac5ce40a981522682085d08d1a6e49f207dc487001503ae07d80eb033a2d6c55182b7186a042c16486e520ee305c9678c3e81d706740758c3481530adc07f82c90dda1d4435f8c350ade0f74009812f186a305c24580a91a21042e04c831d01f209b207dca2b154630fc29b8b5a81d711045fc40e786862adc0738343156e476a073cc3f0e1a41dc0ae8611182d024604893d4812b01f4133809519764bc206fc59b182e17fc24885bb022218a42798ce6818f409481084a91edd030e135800a81730dec93b408b8116) (q (ReplayFast.packedGroup 6 0x134426d8087002e11b408d906300a108ae0d681fa844f3bac2e88f088437046c06780f32835084e30d8e6322d6143c47e82650c96193c96385fc840f00240ed8033041d081600b8468827306b409c41ff83fe40c40ae9039040a31cc09b42059c1a08144348157206107fe4348c7303fe3834102d03d206a117c232811b1de612a408e8f77198a3d020ffd039025a38320bac4c3098a05d20fdc03303ef021401bc66f006d07d600b811a80170e9c00541cd8782002a0e4c4450015063621d800a82bb0f1c0054159878a002a0abc3c9001504b61e9800a821b123c00540e38756002a06bc49f07dd034624f90fc802712f400940cf8982004a05bc4e10025021e32180128033106400c40798bd2084a019c66f00f200cc004801d1cb2021c068817c810f19bc03c80330012007472c8d510f0216cc46a83d51df2252405b4079801a002c00e8033001210fc077817c80e70f6426d839080670164337806d0066056c0d0861126b20562036c05d036d019e99c8008808712bc3a187410e061ed436a4037840e00740ac82d702ae01b400e815900ce0024287861f00e6056c01b8043019e0166051817c808700740ac820703fe01e402185e3033a003402c879d010e33fa021c0431c2d01e60ac85d70bb2448c043819d00b101ce03983230baa177c0714077888205f2038c49d0df100de02e803680db08640218078801f180c007405f86b6119a006c00d03ea190c22a805f00e229c403684cd02fa32bc03b8d430b2a002c07f8009004e495203bc00d062a07d2038c00d00da13340be81f5031a057414086e51eb901b60068051814605ca026c11105ed003600e804d019600340048e4900b10136005805f009a131c009845507ca0f9c85e806d00120e6c18b8d2d00a223da036c4c700260074005864500e2123c308806c80e306c411781a080db16ec005806d00e20e2c3518d4301f20f3c0964071a0ee1d7c086406d8a0e147c427875507aa41dc6938d1280bf01dc006800b04320024036801d01ae24140f083e900e20eac05a81a100be077426890b31a45035e00984c7043625d402b4077814608640fa85bd07d2002c0fd89050b064182036c00b00da05740fa8643009a01dca3e80d682bb03f426680ca81af08640ae84cd01ae05da0aec43f02e501de00581f5001215ec482843f001608640bd8875071619e2036c06d0026131c0058219001a002410d805e80db002c2d9821900da06c4006800904560072038c57b20c101b600e804d0b66190c43b800b0432191403683d5107e42243b583230ec61854045406d9a2601dc10284d100da0022006c00d00e1047e005839b0b5e14fc7118051204d01c6026839b1572160c7118051008d003608f861f062e002c1388071062e143ca3d800d1b424e3c211407183a2253c00984c700ae086c0ae8611053201c410a86c920ee048432f411f9a5a0e6c18b94510016095c1818abf08c208742a788f6809b047c0e6804d0391047e00581cd001207dc00e811f0b76141c637884f08861d543ae83d5044e41dc3778d13059213442ef865e845f392400e422b8c2a16e437b41559df200720a5ccd50015050e06c801d001239240de40dd81ba002a094c1c3004d037e15b82b501bd027e0a18012806b1b9c8e5809e803b08bc00e8155029613446888129025e45d401a414b803a08ac0a5422f802600740a584db0457055414e8833025102a63d7866280130024054402180120082114c00925b9014e0048052844f0024145422380124e62003c009000d04860048120801f002400740878012021a10fc00905d5086e004908284330024209420f80120ed2103c009275907fe004897683f7002434941f7801249c20fac00923f907ce004906683df00249ce41ed80123d2a0f2c00913dd07860048c7c83bf00249ca41d5801223d20e9c0091219073e004928a839b002494441c9801249ba0e2c0091b61070600488ca837b002441d41bb8012238a0dcc009112906ce0048af2836300245a241a9801230420d0c0091519066e0048b1c832300245cc418d80122b9a0c4c009141505f60048a8082f700245f1417780122dfa0bac00917e905ce004898082bf00244ce415d801224820adc00914c505660048a5082af0024521415580122e8a0a5c009183905060048acc827b0024513412b80122c12094c00916c103f60048b3881eb00244f140df80122aea06cc0091101034e0048962819700244aa40b58012285a042c009137d0166004893480af00244c6401d80122d8401a860300b2004c00e8085134e015c61d80a109063072050c009013600cc6d84057801202144d3805716c1026e00493f480b30164042c009033a017461d405980122d844d380591876015e02b8c1c80b300244d3801d16c2190ca3e869d1b622ffc26681bf006900760048035145e007405481dd16c20a6417b8141007f0f3c005401d807e067400e403f807e002461d84c30992004c5ff804d88aa03d201fc009006a28bc06c8b60803b00244d38b61006a0adc30180ff05921bbc1628bff1a5a0e6c39187871571005e22a8012801300fc00b801d0012053c0268013007e00240c881d1010a188416581d30f1a1b9c0f691d70bfe0a9c64c400980b2074c3c686e7010a00fc2ff80090136055405084910c0e07440f680b51192518472680de8013) (ReplayFast.packedGroup 6 0x3e2cd800e80230044043803b00660674a3e8058802300ec0218011006606740508603003a003430884db2615004601b803b0086021400380f523921b94008801c806f014c01b801d03ee019c0e88317041d019e01d8043000e0b3400886e4806f019c01b80fc80cf067c021c043016a00dc0d84043834200ec003819d0142003488281b08077010c01d807700da06840d481b30452180c16c81f30b4e168c03380b480db01dc01d81cf008601b4301807d00ba04ac1938e3920da1ebc0af91cb01c20884a208753042e05d44168367290101f602180770076073c03e812b027a38e43d786e7255101f606f8603089a073c9ad84c303aa042c00e407780ba01aa038c01702c2066408b8077019d00ee01d800d00e100ee01d81f280ef0124156403b80e200ec021801d03ee037c00b92e50736002428383f30716053c9ad8c6f08021d548c88119089e075402e818d03ba133c4244071802e4b941c581f307360554004403b80ee00340f98319010e16cc840933925f60264038849d007601f41b1937880ef014c05381f3038a0c5ca328076814f010c01986030c8e1bbc04b800901fe03e421181f2812f1ca4019407783c61274286405b8b660e7404b84148087016c02185b10b5e00741178441036e01ac29b813c808700240538077003a392402140a780b6192c02980a714e201b402c814300e1029e00b81cf0d56029c2d98585041e079c7d940a7802e073c2258d510b3205d40be908f0039016e0f9805b07364a041cd849d0185016e2c2805b041e079c24e892280b7161418c93692102127401d836520710166006805880a7014c05381350b62160c4a0805b03e5029e0298583014e0fa40f08fb5015a11e4883853a815b08642c1906101c606840eb80b4814f08642c19103077602b407180a7034102b60478e28814f440c1dd80530b06016c0f9800703a2029c0518188814f0a6416686eb0d9e023c10a405b81ca17ac08f849c80b31ca4004405380b20864029803304320024282881b040e26f43ae8d0d0445014e0048505041e07b409885210eaa1d7483b86ef1612088c7fb4049817a1ba2021c06b088203f201bc01d0a6e00da00cc1330085004e00080130c6e043c0318869035a0064230811b003e01060b080c6803f430400f4019835a00642bc80e70002004c31b810f00c615740028cc10cce11b422c801707fe480402490c103ce424412a80bb0ba2031200cc0010c6e039c009806310d2157466081e9081a103c02d846d07fe049c07540138082000431b81ad08be00640d190c10d2a05fc00f823500250066000845f08ca15e40738637035a199c18d90910326029c0b7801918e621a42a7811b01e60342024c0491162014c26d80ac80a736fc78c811d1db100660008579035a18dc073801903d2079c05780531b7d02be02e8a208033000418d84650af206b431b80e708be199c84880a702de31740138cc50af201240558d851b3638146df8d6f020202b423d800b1c161aac2758e0709da0062056c05d222502ae0ab8e6f1dd9029e2058357009e058c06783a30d560ddc1194041800218dc05380ad015e0104232806302e6007a020c0010c36039c33381ad0c6e0334108823f0636051407380010cce06b431b823f0ca6329c22f861b063215e4020831b015e317c0558ea50abe4c4432d8242828b02bc62f800108be02ac017837906f6051432d8233043508fe05780ab015a029c0b98926819b186c07381ad000218dc2bc821108be02ac11f802f1976090412280cd01e632342af8ea4848b02bc62f800108be18dc0d68cc5024a090e00983010465090605780ad014e05ca11fc0af042202ac05680a7022a03340b98144819b02bc62f845f014e08fc08b80cf019a0b9c2fc851708ba363a11fc0af18be02ac659823584660de419b4211815e52d403140c7818e00fc67d40e781ce08742f9863708ce08d4434821118bd08d631b872b02ba1c9a119ccfb02ae40bc7b884a9205508c626d817083df07bc06742218b360072085c5a10215075602e813c824704b470240a983aa070203cc3950246220c3ea81f92792171411080788087130c26a804306261774054407780ee06da0bec17d01fa081c401422f831205f429b80fc83ff035c0f7d3090025076e473801c833f01cc00e41978106033a05bc017022e033c23380b725a105ce0c98c4881df03bc00e405f93ae017a09ac5830269054677f8f0509523b4a09ac0590b6207841f48d6110ed016602c857d026a1a740f083e91ac104d610c8009000e04d40ed8c7a826b002410c81318856021202cc00903de016410c800702a200ca02cc007001208641078c7b00b104660d980b5026a06c207fc0df0591014e0ab8fa080a3055c8254007835a067400380a301fd001e07c805108da17dc2f98007199621e46258118800f06b407c819d00a211b42f9869d000e0034004813103f501460b98197035a03e4028819d00a604340cf81ff045e046c05180ff1a56101c20280092682007207fc0ff02f907fe0d6821d1162382c8cd811502ae0b040ff902f0a9e160a0cfc01708be08bc81b417381f201440ce81ad00a604340cf81970d2a11a469785ed0bee008c13e40ff81fe05ca117c4db00a508ae71b8e2f1b6d01461ae822b035a0674334801d01fe180c2dd859b01f2014c308800d24fa))) (q (ReplayFast.packedGroup 6 0x1c00983190002003400886370c5e0bf422f86670a8642043e98f8b00aa1f5c1b080108027004c92880070002003422f80110c5e004c058863705fa02f410185430039004e003801105fa000400686370c5e117c3e185430fa6004c00ec7d719be070c4544013800e004400581ad034d00460038001001a117c10e801d0c56004c883857f0a520e641d085fd005a220c03f80830022139c119402d800e0034000801d002615fc299862b043a117c3e98ea5000e003410e801d0026052200ec007003a0036003802d02a6003400980010c6e002c0d686ab00c621a41de83bb017e00bc0a380c6805b001c0058001001a004c17083bb0c6e018a006c007000200343178046801b001c0d6800b21820032010c03503e9003600387e70065002e0038001001600b43f380210c5e003405f80338a86331c00cc0191c3e0734714400d800e008401687e70f860664000862f001606b401986ab001a00ec47e8543029a17dc2b9915105be4f7c01a403b800e06b401986ab005a002c4348035001605849ef846c801b001c0d680330d5600b4005800d10d20eec5308161006b08ac01f8064801b0034019c007001606b40388152803300fc0ab9048801b001c0108353005a1f9c0008033069e06b400586ab003208c4317800d08c21f4c1f481830b7a00fc028400d801611b49ef8007001600b43f380ed02120032019c007035a0004005831b00421aac1b0862f005a1f9c076866701ca00f40f3803308da424c9ef816f081200361158151023a0032019c46102d2105432587d30fad0086003800b005a199c31d85ed08da06b403886ab004100b600380010c6e004c005806310d231d41dd81f514c2008603188690081006600c8e1d039a389a00cc03f02ae411a005c00706360004005876f0192001c18d800b0a861dba005c0070002119422f831b0cce192c00c87e7004218bc005802d0b62143c369916504264c642fe81c7115e0b0a016c007001600cc000831b004218bc00c864b08ca3b0422f8129005a102c296816f006a03cc3eb8567006f023c7f240358e6e02943de91dc805b001c000845f0c9600843178129001600cc00c87e70b6a317472a809304ba4dcc36285708017001c00080190fce441c01980ed08ca00b400583e9001a0474113403386c20082016c3530041002e0038001004218bc22f864b00321f9c3e99107063603b423281ad090a199c01a944b0fa600b401981cb1bc236446d38df71c2a009c06d8fdf083605e413c8dcd039208dc02281af001608f201ad10701da192c36983e9030637dc13b8b008067512c0168de11b22369c6fb8e151bde036c7ef841b02f209e40e4823b046e19dc07188d8805b07640034021800e006400ec7f9220e04da00cc007002623c2007ce011f3e08347f7400d82ae3d4a004c1610349001e00780330c06001c004801d00324ce4211800d01f22b1c2cd85bb220a1ddc2e9829d033500660078033000e026c00c819b004200340df80d28043002401680070032022c00e817700e6005c043800f006a16ec0cd803b025e027c09d86df0042050402f920d14e2160a00cc01d001e00cc00485b10032003418e803706460adc1248043042e05ec33084c5025e00ea021c069003900ee0168009001e16c404380b7022e13e484a4037801e0074004802d006a06c407e8073010e005c010846908ce431c0298103073202cc4558da119e63a2a00cc019001e026c01986030f3a46443a987af06464f54097803b014605ea01ac00f0066180c003800928f606e40dd80a901b2074c00e861106460822016c007001200b4041947b037206f40dd80a90382378c06c8603003a07d42cf914a805b07cc00782d500110086004800f010e13fc890400f800e07941548007060e003a008c07f032d003e0478df08013003c00880090033028c07e40098066004400480a302f6184401b83230ba20aea004c00702b600440bb80090222066c2d4802c802300d400c804d0042004419180ca80430c8c0d84011809a00640108043039e004422683230c2201ac2459055252501360108043039e00d400880070116034c0c887990336113430881fd08fd00660038043006a006404580d320da066a00cc0350042010c0e7804d00ae06c400c81a880af0034836861101f601aa026c04d006a01640108043039e002430080570196057c2268611056e1b1c35487af0a361474291404d806a010c00680090c020df40264059804200d400680090c0206dc72c81a1091648ca021c035002e00840068009003a3be41c592e48043008401a8009001a31443d785a3009a01d40ed86d9036100860078033008600d4006800903ea00740e283d511aa00840df8120809b002430080070116034c241819a8087004427d936d18e21c9c00784fd002b00548404035801e03bc004402d840e1ad2008c0110086001c0fd8009009a010c0fd8f29001100460218011001e07ec003803505561bcc045925301c605040168218809b01340bb40438362016402180e3043101660088053800e077c19c8007060a087c1b84043814603f4016c02d0022003c04c85b3063a2c1c02d81ea805b187c003802d057e0c1c2e0403b8c22198c26884db022d00de419809109a2136c09781168023003c00680970011003e0308007802207dc00e803b0022001c007819d0019) (q (ReplayFast.packedGroup 6 0x14662816102ca058c17d8153015a17e462c87d6800f000c04680070025003e00a800f00060372002d4370009005603380048023010c002400f80760012003c00707360e642a6800f010e035c87c400f800e0e6c007816b0006037400280672329003e002800300120374043806109b1001e00180068017136c03d4009809a002c04240078afe0372001c00500b600240218047001e001c0088e9b00aa005426c80b9013a1cd401982dd00e633240014015800a0024023800f0022317474d804308d200847c34011800a002402184670186115c002800900ce010c63890bd0a0201da007c0050012019c02180070032003c00e9155002200540b08103020a006c08380c28037001400380670caa011c0f3804500864db402d840508c629c40678079216e006c0588cb1010900560028009000e019c00886550086016c0268085001602f40448017080a033a008c0050012010c0038067001e007400c804722aa079c0228653003e1044231942b0005003e0028009000e019c00a4009800a02d40578077009a0064004882702ca01d4007947905c6004403885f70a2a03dc3de83b103fe07bc355808f0455004600280b5015e01dc00c8009001e51e4040804d02da209c32680390acd003e00c80b5014e02bc03b805b001e004417d85c91eb5004603b818118fd003e00280b5009a0024413816d0c9a006401c80c48013001400c8023016a02bc03b803b001219542f8913123624f041bf82248013001400c805b0c96003c00482dd07060dec00940098a2a02d403b805b0ae6196462f838106fe11b400481f4801f02d4026807500b6003c0088735257100460078019016a013403b80a7012242f49ff400f800a00640fc80b500ea0044007864b015e426c8708561006d0046007802703ce02d4026852d0b69003e0028023016a013418e8077015e009c01d80750066150c32a80a50b92004432c8025045a09740b480a90126024463b800f044900260048034804f00140118033016a01dc05780290a1e00ec2a182250b92317c85e80250a76115c0134029816a0132011c0050066016c034806500ee0134011805b00d21944327809721a6192401584690052119a015c05b0bf61a2c11240238032017c0348065009a01d403b80230df24db4064402380be01a403280770cb2013403a90d30ca219240118009022e00a40a58869006900a6002805f24f6317c040402388de11a498c8163007100762378469073a00e400e925e8043013c01c401980660012009c0050186010c00c4005800a027c053801300620084002805f004602fc0898187031e045c014802b0aee21a410580c6805300a4002821d00be0ba4345813700c6117c2af4023843a00f401185510ac604da011c00500be008a01ec00500be00f2010c0130052029c01880a5000a0bc4010855d00c6119405d80ab1d3d00c600280a700be00c401582f1043a012a018c0130aae00c201ec02b004500c62b481368043029482d401380ba0fa401f808f1c1d003e4348c5f004100160028013001e026a009c041014a010402e80490062004c04780571be100c60f38a2100dd004e18e85b301320252007c029007a004a002c041001e0144002850b1ab65024036400f80920874014805301161dcc6ad8203196e080441680c1001e00c41df807f00c6062c09b803d0039022e10e80290116520404c85b3007a51cc09b408b800a014c0148485008a059c9d28ea500fe15fc05b853325be0a640598ff302b23fc2036c05d0116392a028c0a300ba17345f84049809a01060068028807f16f42d54029807e010405080510052317c065404180b60104032804880af028c14e8056809300fc036804901a61554068812d1d3d034e065804980924dbc050805181aa28d40144049809201b42aa80d5205901260699037024a012406c805126dd034e06d80a101a5036e1f484d123ce08e4888901681b301246a6403f805203548838123205900a601f8029025a380a01fd023007e382206ac15d02ae3822069c0d31c1200fc0ab902309d240b2069c029025a057470184e91c0903460968df0819b0334096815d1c21033670981572085032e096815d1c09032685e842480f701ec713815d1c6101ee096815720b1000e00188c0804f01ec01340c585ba15aa05ec0c308ce10cc2fd868a816f16bc2bf400781ce001a05ac139000d02ce0ca8006800300040da40af8002425a00dc001003502b600087da815300041774039800e000401c40a780023e22052c0010f4102860008bc4813f1f84003409b903a001a04bc001222902460008d708117000456240859062001a041c0f1000d01fe00089c080fb43340034077800212d203ac00125b501ce910800680e34544003406d8356001a034c639000d019e319800680cb199400340618c5a001a02fc61d000d016e30d800680b300045cf405780022dda029c0010671014600082ae809b00040d240478af2001a022c0010551010e31b8006808318f4003403d8c62001a01dc635000d00ce00082fe805f0004918402d8002022a00fc653082900260008008803b102c7934013811e3832008c001000e186c12d812908c200e2006c49b000d002e0008ee3030a32c2001c15d01a900060038013001a000400886370c5e0bf422f800b035a03a48608dcf003e19ec001911a8027) (ReplayFast.packedGroup 3 0x10006004400382048007021c00c805f001e01f403480a7005e0012000c01900be000c00b800100fa1aac03b83bd00250006004801900060044003808d08d2002c22c8185022a32c40008437085e03341b990c5001a0054047810d1c5900565ae832300b1003607185bd20ba04b47154009802e00640048003001e05c400a800d0a024114003808d010632c42348001019a0dcc0f8802d064604fc5a1401580ba01ac00a81b6802f002402e84d1010a01ac0db84db002b180c01683232076283c1a28bdb181e13142cf8268802738dc0ab905e800b00440268003015e017c00b811703ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36654 : (runProg 6 (evenMask 217) (s36654,get4 s36654 0) p36654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h40 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36654 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4235,Z7705,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5260,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),(R Z5789 u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6839 u28 28) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5371 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z6048,Z2212,Z2212⟩,⟨Z3339,Z6968,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z454 12),Z4675,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5489,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6440,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3595,Z7167,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5010,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1700 65),(R Z5617 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6735 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3833,Z7492,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4279 u90 90) u107 107),(R Z7742 u28 28),(R u65 Z25 65)⟩,⟨Z1047,Z5292,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R Z6862 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z297,(R (R Z4480 u100 100) u107 107),Z297,Z297⟩,⟨(R u56 Z1202 56),(R (R Z5404 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2297,(R Z6132 u28 28),Z2297,Z2297⟩,⟨Z3430,(R Z6994 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z555 12),Z4935,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1554,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1554,Z1554⟩,⟨(R Z2582 u52 52),Z6524,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5045,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u106 Z1758 106),Z5645,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2781 62),(R Z6757 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,(R Z7524 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4317,(R (R Z7768 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R Z1100 u30 30),(R (R Z5323 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5864 u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z3123 u122 122),Z6887,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4524,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5434 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u110 110),Z6232,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3458,Z7041,Z3458,Z3458⟩⟩,⟨⟨Z629,Z4959,Z629,Z629⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5554 u93 93) u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3739,(R (R Z7255 u28 28) u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z845 65),(R Z5208 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1819 40),(R Z5681 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u63 Z2836 63),(R Z6797 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4059 u90 90),(R Z7588 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4380 u93 93),(R Z7832 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R (R Z5348 u90 90) u117 117),Z1125,Z1125⟩,⟨(R u106 Z2166 106),(R Z5984 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6907 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4614 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,Z5456,Z1373,Z1373⟩,⟨Z2429,Z6356,Z2429,Z2429⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z679 80),(R Z4987 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),(R (R Z5582 u93 93) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,(R Z6712 u52 52),Z2652,Z2652⟩,⟨Z3786,(R Z7310 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z897,(R (R Z5231 u93 93) u117 117),Z897,Z897⟩,⟨Z1895,(R (R Z5721 u107 107) u117 117),Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R (R Z6816 u52 52) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4116,(R Z7633 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4248,Z7715,(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z5264 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1960,(R Z5794 u107 107),Z1960,Z1960⟩,⟨(R u57 Z3020 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,(R Z4435 u107 107),Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨(R u57 Z2515 57),(R Z6456 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R Z7172 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z5024 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R (R Z5621 u107 107) u117 117),Z1706,Z1706⟩,⟨Z2729,(R Z6740 u68 68),Z2729,Z2729⟩,⟨Z3854,(R Z7502 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4288 u90 90),(R Z7747 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5299 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6867 u52 52) u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4486 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5413 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2310,Z6160,Z2310,Z2310⟩,⟨Z3437,(R Z7000 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4943 u90 90) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u63 Z1568 63),(R (R Z5527 u93 93) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2589,(R Z6536 u28 28),Z2589,Z2589⟩,⟨Z3665,Z7227,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5193 u90 90),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1768,(R Z5656 u100 100),Z1768,Z1768⟩,⟨(R u62 Z2789 62),(R Z6765 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3879,(R Z7530 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4336 u107 107),(R Z7801 u52 52),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1105,Z1105⟩,⟨(R u40 Z2052 40),Z5902,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4540 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5438,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z6248,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3508,Z7047,Z3508,Z3508⟩⟩,⟨⟨(R Z649 u93 93),(R Z4968 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5560 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2635 u52 52),Z6628,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,Z7265,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z853 65),(R Z5213 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1825 40),(R Z5687 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6802 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4068 u93 93),(R Z7593 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4390 u93 93),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1129,(R (R Z5355 u90 90) u100 100),Z1129,Z1129⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6000 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z6919,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5473 u107 107),Z1381,Z1381⟩,⟨(R (R Z2450 u107 107) u127 127),Z6372,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3566,Z7124,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z689 80),(R Z4994 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1654,(R Z5591 u100 100),Z1654,Z1654⟩,⟨Z2658,(R Z6718 u68 68),Z2658,Z2658⟩,⟨Z3803,Z7337,Z3803,Z3803⟩⟩,⟨⟨(R Z913 u84 84),Z5239,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z5727,Z1919,Z1919⟩,⟨(R u121 Z2954 121),(R Z6822 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4199 u93 93),(R Z7646 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4263 u90 90),(R Z7732 u52 52),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5279 u107 107),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5800 u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6849 u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z289,Z4451,Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5391 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2252 12),Z6092,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨Z519,(R Z4925 u100 100),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5512 u93 93) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6484,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7185,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),Z5030,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u42 42),Z5627,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2740 u61 61),(R (R Z6746 u52 52) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3861,(R Z7510 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4297 u90 90) u117 117),(R (R Z7752 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z1077,(R Z5314 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3114,(R Z6878 u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z324 71),(R Z4495 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5422 u93 93) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2319 u61 61),Z6184,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3446,Z7023,Z3446,Z3446⟩⟩,⟨⟨Z606,(R Z4947 u90 90),Z606,Z606⟩,⟨Z1574,(R Z5535 u93 93),Z1574,Z1574⟩,⟨Z2599,(R Z6560 u28 28),Z2599,Z2599⟩,⟨Z3696,Z7241,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5661 u100 100),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R Z6772 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,(R Z7562 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4351,(R Z7815 u52 52),(R u65 Z69 65)⟩,⟨Z1112,(R (R Z5338 u90 90) u93 93),Z1112,Z1112⟩,⟨(R u57 Z2100 57),Z5942,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),Z6895,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4594 u107 107),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1353,(R (R Z5445 u100 100) u107 107),Z1353,Z1353⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨Z3515,Z7055,Z3515,Z3515⟩⟩,⟨⟨Z657,(R Z4974 u93 93),Z657,Z657⟩,⟨Z1637,(R Z5566 u93 93),Z1637,Z1637⟩,⟨Z2643,Z6652,Z2643,Z2643⟩,⟨Z3762,Z7274,Z3762,Z3762⟩⟩,⟨⟨Z864,(R Z5218 u117 117),Z864,Z864⟩,⟨Z1833,(R (R Z5694 u100 100) u117 117),Z1833,Z1833⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6806 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨(R Z4076 u100 100),Z7605,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4397 u93 93),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z6016 u68 68),Z2194,Z2194⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4636 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R (R Z5477 u107 107) u117 117),Z1388,Z1388⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3572,(R Z7134 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z4998 u100 100) u117 117),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5596 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z6723 u68 68),Z2662,Z2662⟩,⟨Z3809,(R Z7355 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z917,(R Z5247 u100 100),Z917,Z917⟩,⟨(R Z1923 u117 117),Z5733,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4206 u100 100),(R Z7689 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4268 u90 90) u100 100),(R Z7738 u28 28),(R u65 Z21 65)⟩,⟨Z1032,Z5285,Z1032,Z1032⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5807 u107 107) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3034 57),(R Z6857 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z293,(R Z4472 u100 100),Z293,Z293⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5397 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u12 Z2262 12),Z6116,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3388,Z6989,Z3388,Z3388⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4930,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 Z1541 126),(R Z5516 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,⟨Z3635,(R Z7205 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z798 80),Z5036,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u106 Z1746 106),Z5636,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2772,(R Z6753 u68 68),Z2772,Z2772⟩,⟨Z3866,Z7518,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4307 u90 90),(R (R Z7764 u28 28) u52 52),(R u1 Z37 1)⟩,⟨Z1086,(R Z5319 u90 90),Z1086,Z1086⟩,⟨(R Z2024 u104 104),Z5845,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3118 u122 122),(R Z6882 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4500 u100 100) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,Z6200,Z2339,Z2339⟩,⟨Z3452,Z7031,Z3452,Z3452⟩⟩,⟨⟨Z621,(R Z4954 u100 100),Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5540 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2608 u122 122),Z6576,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3733,(R Z7250 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u1 Z828 1),(R Z5202 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u100 100),(R (R Z5675 u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2826 56),(R Z6793 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3907,(R Z7578 u28 28),Z3907,Z3907⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4374 u93 93) u100 100),Z7827,Z88⟩,⟨Z1119,(R Z5344 u90 90),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5964 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u63 Z3229 63),Z6900,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z387,(R Z4603 u107 107),Z387,Z387⟩,⟨(R Z1364 u28 28),(R Z5449 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,Z6284,Z2408,Z2408⟩,⟨Z3524,(R Z7085 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4982 u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1642 80),(R (R Z5573 u93 93) u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2647,Z6692,Z2647,Z2647⟩,⟨Z3778,Z7289,Z3778,Z3778⟩⟩,⟨⟨(R u20 Z877 20),(R Z5227 u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1879,(R Z5717 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2937 57),(R Z6810 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4096,(R Z7616 u52 52),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4406 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5366 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,Z6029,Z2206,Z2206⟩,⟨Z3328,(R Z6949 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z440,Z4655,Z440,Z440⟩,⟨Z1392,Z5483,Z1392,Z1392⟩,⟨Z2486,Z6416,Z2486,Z2486⟩,⟨Z3589,Z7155,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,(R Z6728 u68 68),Z2694,Z2694⟩,⟨Z3828,Z7367,Z3828,Z3828⟩⟩,⟨⟨Z958,(R Z5252 u100 100),Z958,Z958⟩,⟨(R u40 Z1927 40),Z5741,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u121 Z2962 121),(R Z6833 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4220 u107 107),(R (R Z7695 u28 28) u52 52),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,Z7708,(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5261,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1939 40),(R Z5790 u107 107),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6840 u28 28) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,Z6052,Z2213,Z2213⟩,⟨Z3341,(R Z6972 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z473 106),(R Z4679 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5490 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2507,(R Z6444 u52 52),Z2507,Z2507⟩,⟨Z3596,Z7169,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5021 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1701 65),(R Z5618 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6737 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3835,Z7494,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4280 u90 90) u107 107),(R Z7744 u28 28),(R u65 Z26 65)⟩,⟨Z1049,Z5293,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6863 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z298,(R Z4482 u100 100),Z298,Z298⟩,⟨Z1210,(R Z5406 u90 90),Z1210,Z1210⟩,⟨Z2299,Z6136,Z2299,Z2299⟩,⟨Z3432,(R Z6995 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u12 Z561 12),(R Z4939 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u63 Z1557 63),(R (R Z5524 u93 93) u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2584 u52 52),(R Z6528 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5047 u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1761 u100 100),(R Z5648 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6760 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3876,(R Z7527 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4319,Z7778,(R u1 Z42 1)⟩,⟨(R Z1101 u30 30),(R Z5325 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5878,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6888,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4528,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5435,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2351 62),Z6240,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨Z632,(R Z4962 u117 117),Z632,Z632⟩,⟨Z1606,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1606,Z1606⟩,⟨Z2630,Z6600,Z2630,Z2630⟩,⟨Z3741,(R Z7256 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z847 65),Z5209,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5682 u100 100),Z1820,Z1820⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6798 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4060 u90 90),(R Z7589 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4386 u93 93) u107 107),Z7837,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5350 u90 90),Z1126,Z1126⟩,⟨(R u106 Z2171 106),(R Z5988 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6909,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4616 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨Z2431,Z6360,Z2431,Z2431⟩,⟨Z3534,Z7100,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z680 80),Z4989,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1650,(R Z5587 u100 100),Z1650,Z1650⟩,⟨Z2655,(R Z6713 u68 68),Z2655,Z2655⟩,⟨Z3787,Z7316,Z3787,Z3787⟩⟩,⟨⟨Z909,(R Z5233 u93 93),Z909,Z909⟩,⟨Z1897,(R Z5723 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6818 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4191 u90 90),Z7639,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4256 u90 90),(R Z7716 u52 52),(R u1 Z13 1)⟩,⟨(R u20 Z976 20),Z5266,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1969,(R Z5796 u107 107),Z1969,Z1969⟩,⟨(R u57 Z3021 57),(R (R Z6845 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z269,(R Z4436 u107 107),Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2249 12),Z6072,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z497 12),(R Z4715 u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1459,(R Z5504 u117 117),Z1459,Z1459⟩,⟨(R u57 Z2516 57),Z6460,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7176,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5025 u107 107) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5623 u107 107),Z1712,Z1712⟩,⟨Z2731,(R Z6741 u68 68),Z2731,Z2731⟩,⟨Z3858,Z7503,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4291 u90 90),(R Z7748 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5301,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5828 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,(R Z6868 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z320 71),(R Z4490 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5418 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3441,Z7003,Z3441,Z3441⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4944 u90 90),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u63 Z1569 63),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2590,(R Z6544 u28 28),Z2590,Z2590⟩,⟨Z3670,(R Z7228 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5194 u90 90) u93 93),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1773,(R Z5657 u100 100),Z1773,Z1773⟩,⟨(R u62 Z2790 62),(R Z6767 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,Z7535,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,Z7802,(R u65 Z66 65)⟩,⟨Z1106,(R (R Z5332 u90 90) u93 93),Z1106,Z1106⟩,⟨Z2083,Z5906,Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z6892,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4548,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1312 u28 28),(R Z5439 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2364 62),Z6252,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3509,Z7049,Z3509,Z3509⟩⟩,⟨⟨(R Z650 u93 93),(R Z4971 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5561 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2638 u52 52),Z6632,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3758,Z7266,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z854 65),Z5214,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5688 u100 100),Z1827,Z1827⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6803 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4071,(R Z7594 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4391 u93 93),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1132 7),(R (R Z5356 u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6004 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6920,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4628,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5474 u107 107),Z1384,Z1384⟩,⟨(R Z2451 u127 127),Z6376,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,(R Z7126 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z690 80),(R Z4995 u100 100),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1659,(R Z5592 u100 100),Z1659,Z1659⟩,⟨Z2659,(R Z6719 u68 68),Z2659,Z2659⟩,⟨Z3805,Z7339,Z3805,Z3805⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R Z5728 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6823 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4200 u93 93),(R Z7649 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4265 u90 90) u100 100),(R Z7734 u28 28),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5280 u107 107),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z1975 u110 110),(R Z5802 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6852 u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z290,(R Z4455 u117 117),Z290,Z290⟩,⟨Z1182,(R Z5392 u90 90),Z1182,Z1182⟩,⟨Z2259,Z6100,Z2259,Z2259⟩,⟨Z3384,(R Z6982 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z531,Z4926,Z531,Z531⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6488 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7202,Z3617,Z3617⟩⟩,⟨⟨(R u80 Z787 80),Z5031,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1735,(R Z5628 u117 117),Z1735,Z1735⟩,⟨(R Z2741 u61 61),(R Z6748 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3862,(R Z7512 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4298 u90 90) u117 117),(R Z7753 u28 28),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5315 u90 90) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5839 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3115,(R (R Z6879 u52 52) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4497 u100 100) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R Z5423 u93 93),Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z6188,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3447,Z7024,Z3447,Z3447⟩⟩,⟨⟨Z609,(R (R Z4948 u90 90) u117 117),Z609,Z609⟩,⟨Z1584,(R Z5536 u93 93),Z1584,Z1584⟩,⟨Z2602,(R Z6565 u28 28),Z2602,Z2602⟩,⟨Z3716,Z7244,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5199 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R (R Z5672 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u126 Z2818 126),(R Z6775 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,(R Z7564 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4354 u117 117),(R Z7817 u52 52),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5340 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z5950,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),Z6897,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4595 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,(R Z5446 u100 100),Z1358,Z1358⟩,⟨Z2402,Z6268,Z2402,Z2402⟩,⟨Z3519,(R Z7066 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z659,(R (R Z4975 u93 93) u117 117),Z659,Z659⟩,⟨(R u80 Z1638 80),(R Z5567 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2644,Z6664,Z2644,Z2644⟩,⟨Z3763,(R Z7276 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z866 20),(R Z5222 u93 93),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u40 Z1836 40),(R Z5696 u100 100),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6807 u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R Z4086 u107 107),Z7608,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4402 u93 93),Z194,Z194⟩,⟨(R u7 Z1141 7),(R (R Z5361 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z6020 u68 68),Z2196,Z2196⟩,⟨Z3322,Z6926,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),Z4643,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5479 u107 107),Z1389,Z1389⟩,⟨(R u40 Z2456 40),Z6404,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3574,(R (R Z7135 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z5000 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5599 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2663,(R Z6724 u68 68),Z2663,Z2663⟩,⟨Z3823,(R Z7356 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5249 u100 100) u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R Z6830 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4208 u100 100),(R Z7690 u28 28),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4271 u90 90),(R (R Z7739 u28 28) u52 52),(R u65 Z22 65)⟩,⟨Z1038,Z5286,Z1038,Z1038⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5809 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z3046 121),(R Z6859 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z294,(R (R Z4477 u100 100) u107 107),Z294,Z294⟩,⟨(R u56 Z1197 56),(R Z5398 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2280 106),Z6120,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3390,(R Z6990 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z545 u107 107),Z4931,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5517 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2566,Z6504,Z2566,Z2566⟩,⟨Z3641,Z7211,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z799 80),(R Z5038 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u106 Z1755 106),(R Z5639 u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6754 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3868,(R Z7520 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4308 u90 90),(R Z7765 u28 28),(R u1 Z38 1)⟩,⟨Z1088,(R Z5320 u90 90),Z1088,Z1088⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5848 u117 117),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R Z3119 u122 122),(R (R Z6883 u52 52) u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4506 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1245 57),(R Z5429 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2342 u110 110),Z6208,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3454,Z7037,Z3454,Z3454⟩⟩,⟨⟨Z623,Z4955,Z623,Z623⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5551 u93 93) u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2610 u122 122),Z6580,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3735,(R Z7251 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z830 1),(R Z5203 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6794 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3931,Z7581,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4375 u93 93) u100 100),(R Z7828 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5345 u90 90),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z5968 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3230 63),Z6903,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4604 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R Z5450 u100 100) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),(R Z6288 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3527,Z7088,Z3527,Z3527⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4983,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1643,(R Z5575 u93 93),Z1643,Z1643⟩,⟨Z2648,Z6700,Z2648,Z2648⟩,⟨Z3780,Z7291,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z879 20),(R Z5228 u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1888,(R Z5718 u107 107),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6811 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4103,Z7620,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5367 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6032,Z2207,Z2207⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩,⟨⟨Z446,(R Z4659 u117 117),Z446,Z446⟩,⟨Z1393,(R Z5484 u117 117),Z1393,Z1393⟩,⟨(R u80 Z2487 80),Z6420,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3591,(R Z7156 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5603,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6729 u52 52) u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3829,(R Z7375 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z961,(R Z5253 u100 100),Z961,Z961⟩,⟨(R u40 Z1928 40),(R Z5743 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2963 121),(R Z6835 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4223,(R Z7696 u28 28),Z4223,Z4223⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4239 u117 117),Z7709,(R u1 Z7 1)⟩,⟨Z969,Z5262,Z969,Z969⟩,⟨Z1956,(R Z5791 u107 107),Z1956,Z1956⟩,⟨Z3018,(R (R Z6841 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z247,Z4427,Z247,Z247⟩,⟨(R u71 Z1165 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6056,Z2242,Z2242⟩,⟨Z3372,Z6973,Z3372,Z3372⟩⟩,⟨⟨(R u106 Z484 106),(R Z4695 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5492,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7170 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5022 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5619 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6738 u28 28) u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3837,Z7497,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4283 u90 90),(R Z7745 u28 28),(R u65 Z27 65)⟩,⟨Z1050,(R Z5294 u117 117),Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6865 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4483 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R (R Z5408 u90 90) u117 117),Z1222,Z1222⟩,⟨Z2304,Z6144,Z2304,Z2304⟩,⟨Z3433,(R Z6998 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z568 12) u16 16),(R (R Z4940 u90 90) u100 100),(R (R u12 Z568 12) u16 16),(R (R u12 Z568 12) u16 16)⟩,⟨(R u63 Z1560 63),(R (R Z5525 u93 93) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2585,Z6529,Z2585,Z2585⟩,⟨Z3661,Z7223,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5049,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1765,(R (R Z5654 u100 100) u107 107),Z1765,Z1765⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6761 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3877,(R Z7528 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u100 100),Z7799,(R u1 Z43 1)⟩,⟨(R Z1102 u30 30),(R (R Z5327 u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z2048 40),Z5890,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u62 Z3191 62),Z6889,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z334,Z4535,Z334,Z334⟩,⟨Z1296,Z5436,Z1296,Z1296⟩,⟨(R u62 Z2356 62),Z6244,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R Z7043 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R Z4966 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5557 u93 93) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6604,Z2632,Z2632⟩,⟨Z3742,Z7261,Z3742,Z3742⟩⟩,⟨⟨(R u65 Z849 65),(R Z5210 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z5683 u100 100) u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6799 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4064,(R Z7590 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4387 u93 93) u107 107),(R Z7851 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R (R Z5352 u90 90) u100 100),Z1127,Z1127⟩,⟨(R u106 Z2177 106),(R (R Z5992 u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3302 126),Z6911,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5460 u117 117),Z1376,Z1376⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3563,Z7114,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z681 80),(R Z4991 u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u80 Z1651 80),(R (R Z5589 u100 100) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,(R Z6715 u68 68),Z2656,Z2656⟩,⟨Z3789,(R Z7322 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5235 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨(R u57 Z2947 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4192 u90 90),(R Z7641 u52 52),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4259 u90 90) u93 93),Z7720,(R u1 Z15 1)⟩,⟨(R u20 Z982 20),(R Z5277 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5797 u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3022 57),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z270,Z4437,Z270,Z270⟩,⟨(R u71 Z1172 71),(R (R Z5388 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,Z6076,Z2250,Z2250⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z500 12),(R Z4716 u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,(R (R Z5509 u93 93) u100 100),Z1461,Z1461⟩,⟨(R u57 Z2518 57),Z6468,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7178 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z5027 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1715,Z5625,Z1715,Z1715⟩,⟨Z2735,(R Z6744 u68 68),Z2735,Z2735⟩,⟨Z3859,Z7506,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4292 u90 90),(R Z7750 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5305,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z5830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3106,(R Z6870 u68 68),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z321 71),(R Z4493 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R (R Z5419 u93 93) u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2316 u61 61),Z6172,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3443,Z7016,Z3443,Z3443⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4945 u90 90),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u63 Z1571 63),(R (R Z5530 u93 93) u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2592,(R Z6548 u28 28),Z2592,Z2592⟩,⟨Z3689,Z7234,Z3689,Z3689⟩⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1779,(R Z5658 u100 100),Z1779,Z1779⟩,⟨(R u62 Z2792 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,Z7548,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4342,(R Z7806 u52 52),(R u65 Z67 65)⟩,⟨Z1108,(R (R Z5333 u90 90) u93 93),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5918,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),Z6893,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4590 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5441,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z6256 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3510,Z7050,Z3510,Z3510⟩⟩,⟨⟨(R Z651 u93 93),(R Z4972 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1634,(R (R Z5562 u93 93) u117 117),Z1634,Z1634⟩,⟨Z2640,Z6644,Z2640,Z2640⟩,⟨Z3759,Z7268,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z856 65),Z5215,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1829 40),(R (R Z5689 u100 100) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6804 u52 52) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4073 u100 100),(R (R Z7595 u28 28) u52 52),(R Z4073 u100 100),(R Z4073 u100 100)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4392 u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1135 7),(R (R Z5357 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6008 u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,(R Z5475 u107 107),Z1385,Z1385⟩,⟨(R (R Z2452 u107 107) u127 127),Z6380,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3569,(R Z7130 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z692 80),(R Z4996 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u1 Z1663 1),(R Z5593 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R Z6720 u68 68),Z2660,Z2660⟩,⟨Z3806,(R Z7353 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R Z915 u90 90),(R Z5243 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),Z5730,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),(R Z6825 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4203,(R Z7651 u28 28),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4266 u90 90) u100 100),(R Z7735 u28 28),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5281 u107 107) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5803 u107 107) u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z6854 u52 52) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z291,Z4464,Z291,Z291⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5393 u90 90) u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u12 Z2260 12),Z6104,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4928 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7203,Z3619,Z3619⟩⟩,⟨⟨(R u80 Z788 80),(R Z5032 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u106 Z1743 106),Z5630,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2743 u61 61),(R Z6750 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3863,Z7513,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4299 u90 90) u117 117),(R (R Z7757 u28 28) u52 52),Z35⟩,⟨Z1080,(R Z5316 u90 90),Z1080,Z1080⟩,⟨(R u71 Z2022 71),Z5841,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3116,(R Z6880 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4498 u100 100) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5424 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2334,Z6192,Z2334,Z2334⟩,⟨Z3449,(R Z7025 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z615,(R Z4950 u90 90),Z615,Z615⟩,⟨Z1585,(R Z5537 u93 93),Z1585,Z1585⟩,⟨Z2605,(R Z6568 u28 28),Z2605,Z2605⟩,⟨Z3719,Z7245,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z825 1),(R Z5200 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,(R (R Z5673 u100 100) u107 107),Z1791,Z1791⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6776 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3885,(R Z7566 u52 52),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u117 117),Z7819,(R u65 Z71 65)⟩,⟨Z1115,(R Z5341 u90 90),Z1115,Z1115⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5956 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6898,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4596 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,(R Z5447 u100 100),Z1360,Z1360⟩,⟨(R u63 Z2404 63),Z6272,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,Z7082,Z3521,Z3521⟩⟩,⟨⟨Z661,(R Z4977 u93 93),Z661,Z661⟩,⟨(R u80 Z1640 80),(R (R Z5568 u93 93) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2645,(R Z6668 u52 52),Z2645,Z2645⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩,⟨⟨Z871,(R (R Z5223 u93 93) u100 100),Z871,Z871⟩,⟨Z1871,(R (R Z5698 u100 100) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4088 u107 107),Z7609,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R (R Z6024 u52 52) u68 68),Z2198,Z2198⟩,⟨Z3325,Z6929,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5481,Z1390,Z1390⟩,⟨(R u40 Z2459 40),Z6408,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3575,Z7141,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R Z5003 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),Z5600,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2664,(R Z6725 u68 68),Z2664,Z2664⟩,⟨Z3826,(R Z7359 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u20 Z926 20),(R Z5250 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u40 Z1925 40),Z5736,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2960 121),(R Z6831 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4218 u107 107),(R Z7693 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4272 u90 90),(R Z7740 u28 28),(R u65 Z23 65)⟩,⟨Z1044,(R Z5288 u117 117),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5812 u107 107) u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z3048 121),(R Z6860 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z295,(R (R Z4478 u100 100) u107 107),Z295,Z295⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5399 u90 90) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6124,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3425,(R Z6992 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z548 12),Z4932,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1546 126),(R Z5519 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2567,Z6508,Z2567,Z2567⟩,⟨Z3644,Z7212,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z800 80),Z5040,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u106 Z1756 106),Z5641,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2777 62),(R Z6755 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,Z7521,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4315 u93 93),(R (R Z7766 u28 28) u52 52),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z5321 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 Z2041 40),Z5855,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z3120 u122 122),Z6884,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4518 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5431 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2344 u110 110),Z6212,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3455,Z7039,Z3455,Z3455⟩⟩,⟨⟨Z625,(R Z4957 u107 107),Z625,Z625⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5552 u93 93) u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2611 u122 122),Z6588,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3737,(R Z7253 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5204 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5678 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6795 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨(R Z3939 u107 107),Z7584,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4376 u93 93) u100 100),Z7829,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R Z5346 u90 90),Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R Z5976 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),Z6905,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4607 u107 107) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5452 u100 100),Z1369,Z1369⟩,⟨(R u63 Z2415 63),Z6292,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3528,Z7091,Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4985,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R (R Z5577 u93 93) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2649,Z6705,Z2649,Z2649⟩,⟨Z3783,Z7308,Z3783,Z3783⟩⟩,⟨⟨Z882,(R Z5229 u93 93),Z882,Z882⟩,⟨Z1893,(R Z5719 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6814 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4107 u117 117),Z7627,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5368 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6036,Z2209,Z2209⟩,⟨Z3335,(R Z6957 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z451 12),(R Z4660 u117 117),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨(R u80 Z2490 80),Z6424,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3593,Z7159,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5604 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6731 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3830,Z7489,Z3830,Z3830⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5254 u100 100) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1935 40),Z5745,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6836 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨Z4224,Z7698,Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4240 u117 117),Z7714,(R u1 Z11 1)⟩,⟨(R u20 Z971 20),Z5263,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1957,(R (R Z5792 u107 107) u117 117),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6842 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z267,(R Z4434 u107 107),Z267,Z267⟩,⟨(R u71 Z1167 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,Z6060,Z2247,Z2247⟩,⟨Z3373,Z6975,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4703,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5495 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7171,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5023 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z5620 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,(R Z6739 u68 68),Z2722,Z2722⟩,⟨Z3839,(R Z7499 u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R (R Z7746 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),Z5296,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5824 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6866 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4484 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R Z5410 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,Z6148,Z2306,Z2306⟩,⟨Z3434,(R (R Z6999 u28 28) u52 52),Z3434,Z3434⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z4941 u90 90),(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u63 Z1566 63),(R (R Z5526 u93 93) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2586 u52 52),Z6532,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3663,(R Z7225 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z808 80),(R Z5052 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1767,(R Z5655 u100 100),Z1767,Z1767⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6762 u52 52) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3878,(R (R Z7529 u28 28) u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4324 u100 100),Z7800,(R u1 Z44 1)⟩,⟨Z1103,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1103,Z1103⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5898,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6890,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4539 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5437,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6245,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,Z7044,Z3505,Z3505⟩⟩,⟨⟨Z647,(R (R Z4967 u93 93) u100 100),Z647,Z647⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6620,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3749,Z7262,Z3749,Z3749⟩⟩,⟨⟨(R u65 Z851 65),Z5211,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1823 40),(R Z5685 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6800 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4067 u93 93),(R Z7591 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4388 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1128,Z1128⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5996 u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z6918,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5462,Z1378,Z1378⟩,⟨(R Z2449 u107 107),Z6368,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3564,(R Z7118 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R (R Z4993 u100 100) u107 107),Z683,Z683⟩,⟨(R u80 Z1652 80),(R Z5590 u100 100),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2657,(R Z6717 u68 68),Z2657,Z2657⟩,⟨Z3801,(R Z7333 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5236,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z5726,Z1902,Z1902⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6821 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4196,(R Z7643 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4260 u90 90) u93 93),Z7727,(R u1 Z16 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5278 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5798 u107 107) u117 117),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6847 u28 28) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z271,Z4443,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5390 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2251 12),Z6080,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3380,(R Z6980 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z503 12),(R Z4921 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1464,(R Z5510 u93 93),Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7179,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),Z5029,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5626,Z1724,Z1724⟩,⟨Z2738,(R Z6745 u68 68),Z2738,Z2738⟩,⟨Z3860,Z7508,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4295 u90 90),(R Z7751 u28 28),(R u65 Z32 65)⟩,⟨Z1076,(R Z5308 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5833 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R (R Z6872 u52 52) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R Z4494 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5420 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),Z6180,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3445,Z7018,Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨(R u63 Z1572 63),(R Z5534 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2598,(R Z6556 u28 28),Z2598,Z2598⟩,⟨Z3690,(R Z7238 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5659 u100 100) u117 117),Z1787,Z1787⟩,⟨(R u126 Z2815 126),(R Z6771 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,Z7561,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4344,(R Z7813 u52 52),(R u65 Z68 65)⟩,⟨Z1109,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1109,Z1109⟩,⟨(R u57 Z2097 57),Z5926,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),Z6894,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4592 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1341,(R Z5443 u100 100),Z1341,Z1341⟩,⟨(R Z2370 u42 42),Z6260,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3512,Z7052,Z3512,Z3512⟩⟩,⟨⟨Z652,(R Z4973 u93 93),Z652,Z652⟩,⟨(R u80 Z1635 80),(R Z5564 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2642,(R Z6648 u52 52),Z2642,Z2642⟩,⟨Z3760,(R Z7270 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z859,Z5216,Z859,Z859⟩,⟨(R u40 Z1831 40),(R Z5691 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6805 u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨(R Z4074 u100 100),(R Z7596 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4396 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1137 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6013 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4635 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5476 u107 107),Z1386,Z1386⟩,⟨(R (R Z2453 u107 107) u127 127),Z6392,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3570,(R Z7133 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z703 u110 110),(R Z4997 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5594 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R (R Z6721 u28 28) u68 68),Z2661,Z2661⟩,⟨Z3808,(R Z7354 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5245,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5732,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z6827 u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4204,(R Z7688 u28 28),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4267 u90 90) u100 100),(R Z7737 u28 28),(R u65 Z20 65)⟩,⟨Z1023,(R Z5283 u107 107),Z1023,Z1023⟩,⟨Z1977,(R Z5805 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z6856 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,(R Z4470 u100 100),Z292,Z292⟩,⟨(R u20 Z1193 20),(R Z5395 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u12 Z2261 12),Z6108,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3386,Z6988,Z3386,Z3386⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4929,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7204,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z794 80),Z5034,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨(R Z2744 u61 61),(R Z6751 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3864,Z7515,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4300 u90 90) u117 117),(R Z7763 u28 28),(R u1 Z36 1)⟩,⟨Z1082,(R (R Z5318 u90 90) u107 107),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5843 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3117,(R (R Z6881 u52 52) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4499 u100 100) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5426 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z6196 u28 28),Z2336,Z2336⟩,⟨Z3451,Z7026,Z3451,Z3451⟩⟩,⟨⟨Z620,Z4953,Z620,Z620⟩,⟨(R Z1600 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2607 u122 122),Z6572,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3722,(R Z7248 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z827 1),(R Z5201 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5674 u100 100) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,(R (R Z6777 u52 52) u68 68),Z2825,Z2825⟩,⟨Z3886,(R Z7568 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4371 u93 93),Z7820,(R Z87 u68 68)⟩,⟨Z1118,(R (R Z5343 u90 90) u107 107),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5960 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 Z3228 63),(R Z6899 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4599 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1363 u28 28),(R Z5448 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2407 63),Z6280,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3522,Z7084,Z3522,Z3522⟩⟩,⟨⟨Z670,(R Z4979 u100 100),Z670,Z670⟩,⟨Z1641,(R Z5570 u93 93),Z1641,Z1641⟩,⟨Z2646,Z6672,Z2646,Z2646⟩,⟨Z3776,Z7287,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z875 20),(R Z5224 u93 93),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1876,(R (R Z5703 u100 100) u117 117),Z1876,Z1876⟩,⟨(R u57 Z2935 57),(R Z6809 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4092,Z7614,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4404 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5365 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,(R Z6028 u68 68),Z2200,Z2200⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩,⟨⟨Z436,Z4654,Z436,Z436⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6412 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3579,Z7154,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),Z5004,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6727 u68 68),Z2665,Z2665⟩,⟨Z3827,(R (R Z7360 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨Z943,(R Z5251 u100 100),Z943,Z943⟩,⟨(R u40 Z1926 40),(R Z5739 u117 117),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2961 121),(R Z6832 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4219 u107 107),(R Z7694 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4278 u90 90) u107 107),(R Z7741 u28 28),(R u65 Z24 65)⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5817,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z3059 121),(R (R Z6861 u52 52) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z296,(R (R Z4479 u100 100) u107 107),Z296,Z296⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5401 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2295,Z6128,Z2295,Z2295⟩,⟨Z3427,(R Z6993 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z550 12),(R Z4933 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,(R (R Z5521 u93 93) u100 100),Z1553,Z1553⟩,⟨(R Z2581 u52 52),Z6512,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3645,(R Z7213 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z804 80),(R Z5043 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1757,(R Z5643 u117 117),Z1757,Z1757⟩,⟨(R u62 Z2780 62),(R Z6756 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3874,(R Z7522 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u93 93),(R Z7767 u28 28),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z5322 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5858 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R Z3121 u122 122),Z6885,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5432,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u110 110),Z6224,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3456,Z7040,Z3456,Z3456⟩⟩,⟨⟨Z626,Z4958,Z626,Z626⟩,⟨(R Z1604 u127 127),(R (R Z5553 u93 93) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2612 u122 122),Z6589,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3738,(R Z7254 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z5680 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6796 u28 28) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4056,(R Z7586 u52 52),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4379 u93 93),(R Z7830 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R Z5347 u90 90),Z1124,Z1124⟩,⟨(R u106 Z2164 106),(R Z5980 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6906,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4608 u107 107) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5455 u107 107),Z1372,Z1372⟩,⟨(R u63 Z2418 63),Z6352,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3530,Z7096,Z3530,Z3530⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4986,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u80 Z1646 80),(R Z5579 u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2651,Z6708,Z2651,Z2651⟩,⟨Z3784,Z7309,Z3784,Z3784⟩⟩,⟨⟨Z884,(R Z5230 u93 93),Z884,Z884⟩,⟨Z1894,(R Z5720 u107 107),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z6815 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4108 u117 117),(R Z7632 u52 52),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z6040,Z2210,Z2210⟩,⟨Z3337,(R Z6961 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z452 12),Z4666,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5488,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2499 80),Z6428,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3594,(R Z7161 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5008 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6734 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3832,(R Z7491 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R Z966 u84 84),(R Z5256 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1936 40),(R Z5748 u117 117),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4228,(R Z7703 u52 52),Z4228,Z4228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36654 ok36654)
