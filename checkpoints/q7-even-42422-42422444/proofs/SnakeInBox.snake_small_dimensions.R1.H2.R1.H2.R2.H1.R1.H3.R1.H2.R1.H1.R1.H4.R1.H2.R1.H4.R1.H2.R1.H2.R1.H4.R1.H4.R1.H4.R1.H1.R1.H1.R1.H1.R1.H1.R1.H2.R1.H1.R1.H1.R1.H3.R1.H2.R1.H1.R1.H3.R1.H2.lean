import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s20461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150449837458353291292) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 1008918473160163404) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 7453376400973216923670) (lf 5436465223) (lf 5436465223)) (lf 2007261)) (node (node (lf 352267) (lf 125357748158536) (lf 352267) (lf 352267)) (node (lf 30239992635415) (lf 1103509463061299236) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 7453340380972290916390) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 12013756563) (lf 8634103141776224976940) (lf 12013756563) (lf 12013756563)) (node (lf 46734412128323) (lf 828753600028393480) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108474425509) (lf 7969885257028256448574) (lf 128108474425509) (lf 128108474425509)) (lf 1106004)) (node (node (lf 14832345229) (lf 1117004865827602486) (lf 14832345229) (lf 14832345229)) (node (lf 119311039013063) (lf 101164465766412) (lf 119311039013063) (lf 119311039013063)) (lf 7449960551) (lf 1008916277022687304))) (node (node (node (lf 1335435) (lf 11543167020) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1035953265466703956) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 828753601236353050) (lf 53331750395977) (lf 53331750395977)) (lf 2105569)) (node (node (lf 112711552835717) (lf 125358956118106) (lf 112711552835717) (lf 112711552835717)) (node (lf 103366643826842) (lf 134705744511018) (lf 103366643826842) (lf 103366643826842)) (node (lf 120960977617050) (lf 127555697705002) (lf 120960977617050) (lf 120960977617050)) (lf 3293511)) (node (node (lf 86871553228934) (lf 1053947873035026484) (lf 86871553228934) (lf 86871553228934)) (node (lf 112713432342661) (lf 7305793433487435923464) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777095) (lf 8781560015069509140550) (lf 131407277777095) (lf 131407277777095)) (lf 94567328563244)) (node (node (lf 15100797085) (lf 8412616119798322495546) (lf 15100797085) (lf 15100797085)) (node (lf 8560262138234951729288) (lf 7453178241490100633620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7047094321) (lf 119856096297044))) (node (node (node (lf 4630814725) (lf 688180) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 1103496267042521096) (lf 11879702695) (lf 11879702695)) (node (lf 696403) (lf 828753601907441700) (lf 696403) (lf 696403)) (lf 3293449)) (node (node (lf 1433739) (lf 1053936877918650412) (lf 1433739) (lf 1433739)) (node (lf 12819325087) (lf 1103492972131467326) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018385) (lf 7305793455477668479024) (lf 53332690018385) (lf 53332690018385)) (lf 1105931)) (node (node (lf 972878684649324680) (lf 128649974677556) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047258185) (lf 109960491499572)) (node (node (lf 2886000675) (lf 9150593972437638709312) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 7969885233938512265236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023651) (lf 1117012563684425818))) (node (node (node (lf 581639) (lf 12482936890) (lf 581639) (lf 581639)) (node (lf 864788446912544912) (lf 134702523645972) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973368903) (lf 7674737337554715590692) (lf 5973368903) (lf 5973368903)) (lf 3277079)) (node (node (lf 1187981) (lf 8265042159511796252716) (lf 1187981) (lf 1187981)) (node (lf 9445602264933595545776) (lf 1103512764549021776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 909835988728627270) (lf 7181459523) (lf 7181459523)) (lf 1116978477548142603)) (node (node (lf 6862900449933387776138) (lf 918839882200645686) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964745) (lf 7453232280287582666764) (lf 48933166964745) (lf 48933166964745)) (lf 60480320978986) (lf 136348502523958)) (node (node (lf 94569074278532) (lf 1117002666804412488) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 7969741119849947774998) (lf 112713566560397) (lf 112713566560397)) (lf 2040055) (lf 10469425180)))) (node (node (node (node (lf 548899) (lf 8412616103305648078876) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 9150593979034708475980) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 7674755344256643710998) (lf 6375989323) (lf 6375989323)) (lf 1810621)) (node (node (lf 1663115) (lf 13690896460) (lf 1663115) (lf 1663115)) (node (lf 16644571321) (lf 1103489671985922086) (lf 16644571321) (lf 16644571321)) (node (lf 15101272265) (lf 7969885243834116915238) (lf 15101272265) (lf 15101272265)) (lf 3244337)) (node (node (lf 46732801122323) (lf 112155286749236) (lf 46732801122323) (lf 46732801122323)) (node (lf 42336097181701) (lf 828759097586614280) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108474179749) (lf 7674737355146901635140) (lf 128108474179749) (lf 128108474179749)) (lf 15033491552)) (node (node (lf 2080595991) (lf 128649974677558) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125705) (lf 7453367388276404027404) (lf 119310502125705) (lf 119310502125705)) (lf 13503516619794991923246) (lf 1035937874786959432))) (node (node (node (lf 1597603) (lf 11543412780) (lf 1597603) (lf 1597603)) (node (lf 1062952877965025420) (lf 8634103167064992415834) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510223433) (lf 7453277323980437848090) (lf 6510223433) (lf 6510223433)) (lf 17248821441)) (node (node (lf 7527046280383705464964) (lf 125359358771296) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559213) (lf 1103492971191943216) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 972886377069330474) (lf 15101305051) (lf 15101305051)) (lf 3178833)) (node (node (lf 1237129) (lf 981894675969933364) (lf 1237129) (lf 1237129)) (node (lf 8412634141899923931268) (lf 7674737322161552801800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 972886377472131142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 918828891312324652)) (node (node (lf 1581213) (lf 9150503897146556252218) (lf 1581213) (lf 1581213)) (node (lf 58829979623499) (lf 855765297221943316) (lf 58829979623499) (lf 58829979623499)) (lf 6979977264) (lf 123154631229524))) (node (node (node (lf 13221568645) (lf 15435874356) (lf 13221568645) (lf 13221568645)) (node (lf 16040452263) (lf 1103512759717183496) (lf 16040452263) (lf 16040452263)) (node (lf 680003) (lf 891802890870800420) (lf 680003) (lf 680003)) (lf 3244301)) (node (node (lf 1695879) (lf 94563637575724) (lf 1695879) (lf 1695879)) (node (lf 532542) (lf 1103509465208782916) (lf 532542) (lf 532542)) (node (lf 6510280784) (lf 7969885249331675054128) (lf 6510280784) (lf 6510280784)) (lf 10469212171)) (node (node (lf 32437673615379) (lf 1117012562409111604) (lf 32437673615379) (lf 32437673615379)) (node (lf 1035937878814244998) (lf 7305586270103599759372) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108608659657) (lf 128652189450292)) (node (node (lf 12013854883) (lf 918844280784126024) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 909808494898135060) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 1053965467436007520))) (node (node (node (lf 1630343) (lf 112163071557696) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 1103509462121775126) (lf 3691421747) (lf 3691421747)) (node (lf 5973270551) (lf 909818389160345638) (lf 5973270551) (lf 5973270551)) (lf 3277083)) (node (node (lf 11879456905) (lf 918828887621337132) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 1103512766159634536) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1044943977549987910) (lf 15369789635) (lf 15369789635)) (lf 1105972)) (node (node (lf 15944730714125) (lf 1116998268757737526) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 909804095509184524) (lf 44535120437257) (lf 44535120437257)) (lf 130857723322594) (lf 981886979388424203)) (node (node (lf 1026915284114751620) (lf 8634058121173113978952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 7453277321781414592534) (lf 121510062301325) (lf 121510062301325)) (lf 8121139304) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 9150639015030982262860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 936831192174034966) (lf 14027448523) (lf 14027448523)) (lf 17248936127)) (node (node (lf 42334217805837) (lf 136353133035596) (lf 42334217805837) (lf 42334217805837)) (node (lf 34088820293674) (lf 1103500667102363686) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794139) (lf 909818390502785062) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 10182981046450943836164) (lf 136347495350324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505150469) (lf 891813890416492552) (lf 55530505150469) (lf 55530505150469)) (node (lf 9003074083391570215076) (lf 8560199085085080240196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 15436144742)) (node (node (lf 6375596055) (lf 1117012562409111606) (lf 6375596055) (lf 6375596055)) (node (lf 128107668906181) (lf 891789698342109196) (lf 128107668906181) (lf 128107668906181)) (lf 16040943823) (lf 1117002668079775816))) (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 9150639028225121796196) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 7453340374375221149722) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 1103512762401538096) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1071967769371164714) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 1220745) (lf 1053952271081603124) (lf 1220745) (lf 1220745)) (node (lf 43435608825923) (lf 7674755336560062316552) (lf 43435608825923) (lf 43435608825923)) (node (lf 1908841) (lf 972891875030270032) (lf 1908841) (lf 1908841)) (lf 981879286095626284)) (node (node (lf 1581201) (lf 900825484228100160) (lf 1581201) (lf 1581201)) (node (lf 113813212455107) (lf 891813891221798932) (lf 113813212455107) (lf 113813212455107)) (lf 811091) (lf 136347495596039))) (node (node (node (lf 11074183301) (lf 688182) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 1103490769752735756) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 7010555471708161441828) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 1187857) (lf 7379562415175108132908) (lf 1187857) (lf 1187857)) (node (lf 12953575609) (lf 1103500669249847366) (lf 12953575609) (lf 12953575609)) (node (lf 17248821465) (lf 909823888060923952) (lf 17248821465) (lf 17248821465)) (lf 85771235541020)) (node (node (lf 85232590831888008332066826) (lf 1053967664244621364) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535120453701) (lf 6493947545257412608012) (lf 44535120453701) (lf 44535120453701)) (lf 136355080093924) (lf 109955995058183)) (node (node (lf 29140078338083) (lf 8486421118188385828936) (lf 29140078338083) (lf 29140078338083)) (node (lf 43985633099844) (lf 693636808805924886) (lf 43985633099844) (lf 43985633099844)) (lf 2007269) (lf 1117015862219309152))) (node (node (node (lf 9740205138888510980100) (lf 125357211287616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959840803) (lf 1103478676735262756) (lf 3959840803) (lf 3959840803)) (node (lf 6510288981) (lf 882806693175001126) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 14027202705) (lf 1008900880974118956) (lf 14027202705) (lf 14027202705)) (node (lf 14161584323) (lf 7674512142180183867400) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 111063023206474) (lf 15772442787) (lf 15772442787)) (lf 1138742)) (node (node (lf 10537361557) (lf 1008916274136809526) (lf 10537361557) (lf 10537361557)) (node (lf 57730333810761) (lf 7010555458514021908492) (lf 57730333810761) (lf 57730333810761)) (lf 15906726117) (lf 105562176651328)) (node (node (lf 10847144907794593103878) (lf 8634085142770878251080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132676) (lf 936849887629803542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445854497302812360920) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204359) (lf 9150593952646429409308) (lf 1204359) (lf 1204359)) (node (lf 24741830492172) (lf 1026943867054456916) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714443) (lf 6493992588950267789338) (lf 16040714443) (lf 16040714443)) (lf 17181884606)) (node (node (lf 95118293082253) (lf 15435874388) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911276699) (lf 16443179050) (lf 105015911276699) (lf 105015911276699)) (node (lf 51683154083866) (lf 1044931877552914474) (lf 51683154083866) (lf 51683154083866)) (lf 3195205)) (node (node (lf 1237015) (lf 105558753935412) (lf 1237015) (lf 1237015)) (node (lf 97926681115943860034904068) (lf 101164197330952) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 8560262135479863541828) (lf 61029942616103) (lf 61029942616103)) (lf 16644104312)) (node (node (lf 10671579287) (lf 1117018059967332406) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035209) (lf 972854491634925580) (lf 128107132035209) (lf 128107132035209)) (lf 1076488969238724782) (lf 1026932871938015243))) (node (node (node (lf 2483134469) (lf 12482723892) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 134702523547656) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7969885237237047148570) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 1302673) (lf 900814488306352172) (lf 1302673) (lf 1302673)) (node (lf 12953575611) (lf 134704134553680) (lf 12953575611) (lf 12953575611)) (node (lf 53332690034767) (lf 936849889374634032) (lf 53332690034767) (lf 53332690034767)) (lf 3309935)) (node (node (lf 1515657) (lf 1117004865827602484) (lf 1515657) (lf 1515657)) (node (lf 5302181955) (lf 7969930263337716285448) (lf 5302181955) (lf 5302181955)) (lf 8121032807) (lf 1026915279751708683)) (node (node (lf 1008911880251736208) (lf 9150485886046581620800) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 129206375243971) (lf 7453367392674450538516) (lf 129206375243971) (lf 129206375243971)) (lf 2023669) (lf 1008926169741606923))) (node (node (node (lf 1105927) (lf 15435874358) (lf 1105927) (lf 1105927)) (node (lf 106114751766673) (lf 1103509461450686476) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 1044936279626416164) (lf 48384216547396) (lf 48384216547396)) (lf 3195157)) (node (node (lf 3288473609) (lf 8633941012189639344172) (lf 3288473609) (lf 3288473609)) (node (lf 12953559217) (lf 1103500669518282826) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 104465953439806) (lf 6913040483) (lf 6913040483)) (lf 981870490002604060)) (node (node (lf 120407060603027) (lf 900822184887795766) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852103) (lf 8560027917512914272268) (lf 48933703852103) (lf 48933703852103)) (lf 136355080077512) (lf 119856096297014)) (node (node (lf 55528894275589) (lf 1008916274136907848) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082885) (lf 7453223278585886048278) (lf 114912724082885) (lf 114912724082885)) (lf 8121147447) (lf 1117019160754192486))) (node (node (node (lf 900799099506311300) (lf 112163608428616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102266595197074) (lf 1103492970386636836) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120967257) (lf 972878685722574886) (lf 8120967257) (lf 8120967257)) (lf 3326247)) (node (node (lf 1812127763) (lf 8265123224305089069100) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 7453160220494521352200) (lf 15235375299) (lf 15235375299)) (node (lf 57181383442500) (lf 118759604600920) (lf 57181383442500) (lf 57181383442500)) (lf 13422878792)) (node (node (lf 121506572230797) (lf 1117002666804314166) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614661) (lf 891813890684928012) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909) (lf 109956800512011)) (node (node (lf 95668720124038) (lf 9150611991234194735176) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854107422429315212) (lf 7453340372176197894166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105581) (lf 1116978477548355612))))) (node (node (node (node (node (lf 286725) (lf 900805693018800156) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1117004865827668044) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 7674737329858134196246) (lf 6376005711) (lf 6376005711)) (lf 2007229)) (node (node (lf 614411) (lf 126457259802696) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1103512761596231716) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 7453367402570055188518) (lf 66526963769417) (lf 66526963769417)) (lf 3309867)) (node (node (lf 14161240211) (lf 8634112148975479734316) (lf 14161240211) (lf 14161240211)) (node (lf 55530505150531) (lf 7305658325498614562824) (lf 55530505150531) (lf 55530505150531)) (node (lf 125909316706469) (lf 7674755366246876266558) (lf 125909316706469) (lf 125909316706469)) (lf 1138772)) (node (node (lf 121506572181645) (lf 119852807913526) (lf 121506572181645) (lf 121506572181645)) (node (lf 128107132035271) (lf 1044936278015803404) (lf 128107132035271) (lf 128107132035271)) (lf 7449960527) (lf 1026930672914726919))) (node (node (node (lf 1597579) (lf 105564659515436) (lf 1597579) (lf 1597579)) (node (lf 846773498580074636) (lf 1117018059967332436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 7453232287984164061210) (lf 5436448841) (lf 5436448841)) (lf 2105537)) (node (node (lf 112711552966797) (lf 126458467762266) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559227) (lf 134702523875376) (lf 12953559227) (lf 12953559227)) (node (lf 120960977551514) (lf 909831583300042794) (lf 120960977551514) (lf 120960977551514)) (lf 3342663)) (node (node (lf 1237141) (lf 1116998268757737524) (lf 1237141) (lf 1237141)) (node (lf 125907840311429) (lf 7674728314962298044424) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 7969930297422576746566) (lf 131407277777063) (lf 131407277777063)) (lf 864785690750451723)) (node (node (lf 1581215) (lf 8486403096093294919738) (lf 1581215) (lf 1581215)) (node (lf 8560262142083443769480) (lf 7453223277486374420500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7382827088) (lf 123151745449991))) (node (node (node (lf 9463472261) (lf 14630469684) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1103500665089097736) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 7305658340891777351716) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 1695883) (lf 1116987273641361452) (lf 1695883) (lf 1695883)) (node (lf 864796144299262110) (lf 1103490773510832196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332622901328) (lf 7453367408067613327408) (lf 53332622901328) (lf 53332622901328)) (lf 9328574471)) (node (node (lf 1269787) (lf 136347495596084) (lf 1269787) (lf 1269787)) (node (lf 113812943986883) (lf 7453151215494289850380) (lf 113812943986883) (lf 113812943986883)) (lf 8121032777) (lf 112159514787892)) (node (node (lf 11208532131) (lf 8486529200181396406336) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 891794096388620308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023635) (lf 1026943867054456843))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (node (lf 105564995960976) (lf 1103490770289606676) (lf 105564995960976) (lf 105564995960976)) (node (lf 6376071239) (lf 7969885242734605287460) (lf 6376071239) (lf 6376071239)) (lf 3293463)) (node (node (lf 11879456909) (lf 8412616112101741101100) (lf 11879456909) (lf 11879456909)) (node (lf 1597507) (lf 1103509466550960216) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 936857586492899398) (lf 7181459491) (lf 7181459491)) (lf 1116978478823964700)) (node (node (lf 8043618172539944263818) (lf 105558753935414) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 57729259986953) (lf 101164465340428) (lf 57729259986953) (lf 57729259986953)) (lf 60480320782378) (lf 136348770959414)) (node (node (lf 125355869642914) (lf 8265123239698251857992) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301381) (lf 909809593067323414) (lf 121510062301381) (lf 121510062301381)) (lf 16712130791) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486403079600620503068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 8634103159368411021388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 7969903249436533407766) (lf 6375989319) (lf 6375989319)) (lf 1153055660864929980)) (node (node (lf 1155085) (lf 123158993305676) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 1103490771497566246) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8560181054193896308774) (lf 16711950553) (lf 16711950553)) (lf 3309873)) (node (node (lf 46732801187861) (lf 5637586996) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042054213) (lf 7453277314084833198088) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 7969885260326791331908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 15033524320)) (node (node (lf 4228112411) (lf 136347495596086) (lf 4228112411) (lf 4228112411)) (node (lf 128106595147913) (lf 7453376395475658784780) (lf 128106595147913) (lf 128106595147913)) (lf 16040943847) (lf 1117002666804314119))) (node (node (node (lf 7158066364012550996100) (lf 119858310889516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763625100) (lf 9150612004428334268512) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 101553310987325458780586000) (lf 891813891624452122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162371)) (node (node (lf 139275) (lf 126458870415456) (lf 139275) (lf 139275)) (node (lf 12953559197) (lf 1103496269726875696) (lf 12953559197) (lf 12953559197)) (node (lf 14832853197) (lf 936859778536783914) (lf 14832853197) (lf 14832853197)) (lf 3244369)) (node (node (lf 1515671) (lf 1008916274136809524) (lf 1515671) (lf 1515671)) (node (lf 1026930679425286276) (lf 7969885227341442498568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 8560262136579375169606) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94567060373548)) (node (node (lf 1843357) (lf 1116994970223018042) (lf 1843357) (lf 1843357)) (node (lf 58829979607107) (lf 909808493555695636) (lf 58829979607107) (lf 58829979607107)) (lf 974947) (lf 126453166162004))) (node (node (node (lf 10000375941) (lf 15704342580) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 1103472078054785036) (lf 16040583343) (lf 16040583343)) (node (lf 679955) (lf 909817289648717860) (lf 679955) (lf 679955)) (lf 3293453)) (node (node (lf 1433759) (lf 981879282806997036) (lf 1433759) (lf 1433759)) (node (lf 532528) (lf 1103512763743715396) (lf 532528) (lf 532528)) (node (lf 15101305049) (lf 891809489551409200) (lf 15101305049) (lf 15101305049)) (lf 10470121500)) (node (node (lf 50031738740763) (lf 1053965465221333044) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177416278150) (lf 7453160222693544607756) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136904835915977) (lf 136348502523956)) (node (node (lf 15235080355) (lf 8043699260418551283784) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 8781559987581718446100) (lf 44535388921869) (lf 44535388921869)) (lf 1728691) (lf 1117015860944044039))) (node (node (node (lf 1122313) (lf 12885590080) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 134702523695130) (lf 3959857203) (lf 3959857203)) (node (lf 6375923735) (lf 828759099599880230) (lf 6375923735) (lf 6375923735)) (lf 3293467)) (node (node (lf 14026940553) (lf 8633995055385167888428) (lf 14026940553) (lf 14026940553)) (node (lf 3615931174303144902723) (lf 7453115184498247565320) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15369789603) (lf 1071965575314260038) (lf 15369789603) (lf 15369789603)) (lf 425995)) (node (node (lf 1946370068) (lf 918844280247222326) (lf 1946370068) (lf 1946370068)) (node (lf 57730333745221) (lf 972854491231895564) (lf 57730333745221) (lf 57730333745221)) (lf 130857723322570) (lf 1026922976333217803)) (node (node (lf 125355869642884) (lf 9150566955237920948296) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 7969786155846221561878) (lf 130306155323533) (lf 130306155323533)) (lf 8121139288) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 1008892084881096732) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1008926169741606996) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 972859989193064470) (lf 14027448519) (lf 14027448519)) (lf 16577847487)) (node (node (lf 80999653353768227677749252) (lf 14630469716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34088820293658) (lf 1103509463195516966) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909840411) (lf 8560199068592405823526) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 10537312403) (lf 900822184887795764) (lf 10537312403) (lf 10537312403)) (node (lf 97926090784102505085681668) (lf 909828288926007304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 7969930296323065118788) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 15435874315)) (node (node (lf 1302683) (lf 1053965465221333046) (lf 1302683) (lf 1302683)) (node (lf 128106595131529) (lf 7674755338759085572108) (lf 128106595131529) (lf 128106595131529)) (lf 16040943791) (lf 112159514853452))) (node (node (node (lf 2483101701) (lf 128654404042796) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1103472077786349576) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 7453367395972985421850) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260675)) (node (node (lf 81605370723245044590002182) (lf 136354743648356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244535) (lf 134703329247300) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 855785096081817648) (lf 14832738461) (lf 14832738461)) (lf 3309929)) (node (node (lf 1515669) (lf 1117002666804314164) (lf 1515669) (lf 1515669)) (node (lf 56629748359235) (lf 7969903241739952013320) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274597) (lf 8560262142076933308496) (lf 7047274597) (lf 7047274597)) (lf 1008900880973791243)) (node (node (lf 1843345) (lf 8265042170506912530496) (lf 1843345) (lf 1843345)) (node (lf 120410416455883) (lf 909828289731313684) (lf 120410416455883) (lf 120410416455883)) (lf 811059) (lf 136348502523988))) (node (node (node (lf 13221666949) (lf 14630469686) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 1103492968776024076) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 8560081973902582349860) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 1140957193) (lf 864785692092792876) (lf 1140957193) (lf 1140957193)) (node (lf 12953575601) (lf 1103509465343000646) (lf 12953575601) (lf 12953575601)) (node (lf 17248821457) (lf 972874282844225584) (lf 17248821457) (lf 17248821457)) (lf 900805696709787676)) (node (node (lf 85232590957989897410068490) (lf 1117018059967332404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 828747003226963980) (lf 48933166964805) (lf 48933166964805)) (lf 128108541542600) (lf 109955995058187)) (node (node (lf 55528894275619) (lf 8633995070778330677320) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633099788) (lf 7453178242589612261398) (lf 43985633099788) (lf 43985633099788)) (lf 2023543) (lf 1053967664244621323))) (node (node (node (lf 1188989884648439812) (lf 126456722931776) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3959840787) (lf 134702523777060) (lf 3959840787) (lf 3959840787)) (node (lf 5973385289) (lf 891813892429758502) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 1204243) (lf 1035922479140995116) (lf 1204243) (lf 1204243)) (node (lf 15235326147) (lf 666607517949919240) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 972891881070067792) (lf 1876069) (lf 1876069)) (lf 12483387450)) (node (node (lf 10537361549) (lf 1026930672914726966) (lf 10537361549) (lf 10537361549)) (node (lf 48933703852041) (lf 7453277316283856453644) (lf 48933703852041) (lf 48933703852041)) (lf 15906726093) (lf 1026926274868150283)) (node (node (lf 10847144912192639614982) (lf 9150593976835685220424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8117504253868195217548) (lf 972878684648833046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9445854497302812360888) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335431) (lf 9150611967044938924060) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 1035951066443415636) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 7453223280784909303834) (lf 16040714439) (lf 16040714439)) (lf 17181819070)) (node (node (lf 112711552868493) (lf 15704342612) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637234) (lf 134703462531114) (lf 104466222637234) (lf 104466222637234)) (node (lf 50033282596890) (lf 111063023042602) (lf 50033282596890) (lf 50033282596890)) (lf 3227973)) (node (node (lf 3691175955) (lf 981890277923356724) (lf 3691175955) (lf 3691175955)) (node (lf 112713432342723) (lf 1044936277747367944) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273252903) (lf 1044942872669569092) (lf 57731273252903) (lf 57731273252903)) (lf 16643981323)) (node (node (lf 12819095707) (lf 1117021358502264886) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906121) (lf 7305586274501646270484) (lf 128107668906121) (lf 128107668906121)) (lf 7449944145) (lf 1053954470104891403))) (node (node (node (lf 4630618117) (lf 12885426228) (lf 4630618117) (lf 4630618117)) (node (lf 4228243499) (lf 1103489669972656136) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 7674755346455666966554) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211529)) (node (node (lf 1433745) (lf 94563637559340) (lf 1433745) (lf 1433745)) (node (lf 12953575599) (lf 134704671424600) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034719) (lf 101166881685552) (lf 53332690034719) (lf 53332690034719)) (lf 3252619)) (node (node (lf 1777801) (lf 119852807913524) (lf 1777801) (lf 1777801)) (node (lf 56630151012419) (lf 8560226073697495678984) (lf 56630151012419) (lf 56630151012419)) (lf 7047274569) (lf 1053936877918584843)) (node (node (lf 1335331) (lf 9150503900445091135552) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 7674728321559367811092) (lf 129207314784459) (lf 129207314784459)) (lf 2007267) (lf 1008926172627337306))) (node (node (node (lf 73735) (lf 15704342582) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 1103512759985618956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48384216547348) (lf 7453340379872779288612) (lf 48384216547348) (lf 48384216547348)) (lf 3277077)) (node (node (lf 5435957257) (lf 7527172396562072010796) (lf 5435957257) (lf 5435957257)) (node (lf 12953526449) (lf 1103509465611436106) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1044939579503476798) (lf 7181475939) (lf 7181475939)) (lf 1008892087766876188)) (node (node (lf 120409073885339) (lf 1053944574500094006) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729796874311) (lf 747674506776330252) (lf 57729796874311) (lf 57729796874311)) (lf 1925227) (lf 123154631229494)) (node (node (lf 10773348923200854310916) (lf 1026930672914825288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510062301387) (lf 7969732112650693017622) (lf 121510062301387) (lf 121510062301387)) (lf 974951) (lf 1117021359777448042))) (node (node (node (lf 1138699) (lf 13422461000) (lf 1138699) (lf 1138699)) (node (lf 3557179428) (lf 1103496268921569316) (lf 3557179428) (lf 3557179428)) (node (lf 8120901705) (lf 101166210596902) (lf 8120901705) (lf 8120901705)) (lf 3162411)) (node (node (lf 10403094675) (lf 9150566939844758159404) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 7969669054559328321544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57181383442468) (lf 1071984267011932264) (lf 57181383442468) (lf 57181383442468)) (lf 13422911560)) (node (node (lf 10537312397) (lf 112155823800374) (lf 10537312397) (lf 10537312397)) (node (lf 119310502125765) (lf 909828289194442764) (lf 119310502125765) (lf 119310502125765)) (lf 15906480301) (lf 981894679258415176)) (node (node (lf 1035923583015338118) (lf 8634112164368642523208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 7305793441184017317910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105565) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 548869) (lf 8043681221830785957916) (lf 548869) (lf 548869)) (node (lf 58827831861283) (lf 8412697194487219961932) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449747535) (lf 7969885235038023893014) (lf 7449747535) (lf 7449747535)) (lf 1941725)) (node (node (lf 1155211) (lf 128656283091016) (lf 1155211) (lf 1155211)) (node (lf 531458844581576726) (lf 1103478676869480486) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 12691900407449987481672) (lf 7453376409769309945894) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326251)) (node (node (lf 1220629) (lf 9150638997438796218412) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 7453232278088559411208) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 909831584642318398) (lf 130307766132933) (lf 130307766132933)) (lf 14630469643)) (node (node (lf 8117414155484147122316) (lf 123151745450038) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614601) (lf 1071957875780075532) (lf 114912455614601) (lf 114912455614601)) (lf 7449960495) (lf 1026930672914726923))) (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 1117021358502264916) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510223437) (lf 855768595756826650) (lf 6510223437) (lf 6510223437)) (lf 17249018081)) (node (node (lf 6346382602072256233604) (lf 128657491050586) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107373) (lf 1103489672657010736) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 909834881834975274) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162443)) (node (node (lf 10134659209) (lf 918844280247222324) (lf 10134659209) (lf 10134659209)) (node (lf 1026932878649893058) (lf 7969876220142187741192) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608413863) (lf 936857580453101638) (lf 128108608413863) (lf 128108608413863)) (lf 900814492802809900)) (node (node (lf 1843359) (lf 8633977048683239768122) (lf 1843359) (lf 1843359)) (node (lf 8560262142083443753096) (lf 828753600833699860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7382827056) (lf 123154362794068))) (node (node (node (lf 10000343173) (lf 15033172020) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 134699301978120) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 7453232293481722200100) (lf 5704933443) (lf 5704933443)) (lf 3178765)) (node (node (lf 1302663) (lf 900814488306368556) (lf 1302663) (lf 1302663)) (node (lf 1581121) (lf 1103496271069052996) (lf 1581121) (lf 1581121)) (node (lf 6510329944) (lf 7969876242132420296752) (lf 6510329944) (lf 6510329944)) (lf 9060139019)) (node (node (lf 32437673631771) (lf 1026940568519524404) (lf 32437673631771) (lf 32437673631771)) (node (lf 927851487757353094) (lf 7674512144379207122956) (lf 927851487757353094) (lf 927851487757353094)) (lf 13282196222757368004680) (lf 119852807651339)) (node (node (lf 12013838499) (lf 8634103152771341254720) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 7674755343157132083220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023603) (lf 1026943869671735392))) (node (node (node (lf 1237127) (lf 136351925076026) (lf 1237127) (lf 1237127)) (node (lf 105564995944592) (lf 1103478675795738646) (lf 105564995944592) (lf 105564995944592)) (node (lf 7986733145) (lf 972867685774458916) (lf 7986733145) (lf 7986733145)) (lf 3162395)) (node (node (lf 14026940557) (lf 8633977040986658373676) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 1103512765085892696) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 972886383511928902) (lf 15504023779) (lf 15504023779)) (lf 11543085067)) (node (node (lf 8043618172539877081226) (lf 981890277923356726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 855760899175432204) (lf 48933703852101) (lf 48933703852101)) (lf 58830449360938) (lf 918836583665713163)) (node (node (lf 1026915284114751620) (lf 8412697192288196706376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 828759098526138390) (lf 130306155323589) (lf 130306155323589)) (lf 2023655) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 8633977032190565351452) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9150611993433217990732) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 909809594409762838) (lf 7449731143) (lf 7449731143)) (lf 17249001711)) (node (node (lf 24740957921293) (lf 125358016593996) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638576050203) (lf 1103492970520854566) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 7674755353052736733222) (lf 16711885001) (lf 16711885001)) (lf 3211583)) (node (node (lf 46732801122309) (lf 119852807667764) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042086981) (lf 855785093397463048) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 891820484667686980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 15301927012)) (node (node (lf 6375596059) (lf 1008926169741606966) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035269) (lf 7674737324360576057356) (lf 128107132035269) (lf 128107132035269)) (lf 131407411994831) (lf 1117002667811340360))) (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 9150639026026098540640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 909828290133966874) (lf 114912858317001) (lf 114912858317001)) (lf 3187075)) (node (node (lf 253969) (lf 128657893703776) (lf 253969) (lf 253969)) (node (lf 12684992669) (lf 1103500667773452336) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 972888576092618794) (lf 14832853149) (lf 14832853149)) (lf 3342673)) (node (node (lf 1777815) (lf 1026930672914726964) (lf 1777815) (lf 1777815)) (node (lf 1026932878448541828) (lf 891787499318853640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 1044943972181196870) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 94563637493771)) (node (node (lf 15100780689) (lf 9150639005135377612858) (lf 15100780689) (lf 15100780689)) (node (lf 99739700883462732043010058) (lf 972858889278406676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974931) (lf 128649974677515))) (node (node (node (lf 11074117765) (lf 16643981364) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1103478675124649996) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1044925280483098660) (lf 6107586627) (lf 6107586627)) (lf 3162383)) (node (node (lf 1695919) (lf 1008900880973873196) (lf 1695919) (lf 1695919)) (node (lf 12953575613) (lf 1103492972668338246) (lf 12953575613) (lf 12953575613)) (node (lf 15101305041) (lf 7674755358550294872112) (lf 15101305041) (lf 15101305041)) (lf 774704907143184412)) (node (node (lf 50031738707987) (lf 1117015860944044084) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035941177349128326) (lf 6051225687487578062860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136904835899593) (lf 136347495333899)) (node (node (lf 1017911383462019235) (lf 8265060189303468556360) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 42336231399437) (lf 936830092662407188) (lf 42336231399437) (lf 42336231399437)) (lf 1108019663920054450) (lf 1117015861950873696))) (node (node (node (lf 1188959098322862084) (lf 119859653066816) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3557187603) (lf 1103492969715548186) (lf 3557187603) (lf 3557187603)) (node (lf 7986536471) (lf 7453277330577507614758) (lf 7986536471) (lf 7986536471)) (lf 3195173)) (node (node (lf 1450129) (lf 9150503889449974857772) (lf 1450129) (lf 1450129)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 936859785516154954) (lf 15772475619) (lf 15772475619)) (lf 1138740)) (node (node (lf 1946370060) (lf 109956800512054) (lf 1946370060) (lf 1946370060)) (node (lf 48933166948361) (lf 1044912086343565324) (lf 48933166948361) (lf 48933166948361)) (lf 129758144512202) (lf 1116994970222805003)) (node (node (lf 56628540137507) (lf 8412724213885960978504) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 891813891356016662) (lf 121509793800333) (lf 121509793800333)) (lf 8121024600) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 1116978477548601372) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1026940568519524436) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 8560262110191096102934) (lf 16040730831) (lf 16040730831)) (lf 17181884654)) (node (node (lf 81000833945388945089052676) (lf 15033172052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438948806682) (lf 1103512761730449446) (lf 32438948806682) (lf 32438948806682)) (node (lf 50033349713947) (lf 972868785286086694) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 10537312389) (lf 1116994970222805044) (lf 10537312389) (lf 10537312389)) (node (lf 97926681079912863791333380) (lf 936849886690279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8560226106682844512324) (lf 1892455) (lf 1892455)) (lf 15436177510)) (node (node (lf 1302679) (lf 1117015860944044086) (lf 1302679) (lf 1302679)) (node (lf 128107668971721) (lf 7969903243938975268876) (lf 128107668971721) (lf 128107668971721)) (lf 16040911055) (lf 981896878281670732))) (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 1103473177297993736) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 8560172040397571784730) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163)) (node (node (lf 1187979) (lf 136354877866086) (lf 1187979) (lf 1187979)) (node (lf 96111964126363120197550110) (lf 134703463465030) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008927827197264028) (lf 891813893100847152) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3162479)) (node (node (lf 1777813) (lf 112155823800372) (lf 1777813) (lf 1777813)) (node (lf 56630151028807) (lf 909801897828368392) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1044953867785846872) (lf 66527500755045) (lf 66527500755045)) (lf 1008900883859898412)) (node (node (lf 1843393) (lf 8412616123096857378880) (lf 1843393) (lf 1843393)) (node (lf 129206509478091) (lf 936849887495585812) (lf 129206509478091) (lf 129206509478091)) (lf 679987) (lf 136347495596043))) (node (node (node (lf 13221798021) (lf 15033172022) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 1103496267310956556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119860928987282) (lf 891813892295540772) (lf 119860928987282) (lf 119860928987282)) (lf 3293455)) (node (node (lf 3288473613) (lf 8043645201829859950636) (lf 3288473613) (lf 3288473613)) (node (lf 17248559295) (lf 1103512763877933126) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214430691536) (lf 891817192172601406) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 918820095219302428)) (node (node (lf 102815008792731) (lf 1117019159478976564) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729259987013) (lf 7453178237092054122508) (lf 57729259987013) (lf 57729259987013)) (lf 1117020816129425608) (lf 112159514787894)) (node (node (lf 29140078338053) (lf 9150503904843137646664) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336164282380) (lf 738672805079711766) (lf 42336164282380) (lf 42336164282380)) (lf 8121147495) (lf 1117018061242564708))) (node (node (node (lf 1188989885118226438) (lf 128655746220096) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12550824099) (lf 1103489671851704356) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 909828290939273254) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 1543675923) (lf 1053936877918912556) (lf 1543675923) (lf 1543675923)) (node (lf 13624729795) (lf 828744803935240200) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264581) (lf 114361558089808) (lf 57731139264581) (lf 57731139264581)) (lf 12886007872)) (node (node (lf 12684861595) (lf 1035937872303685686) (lf 12684861595) (lf 12684861595)) (node (lf 57729796874249) (lf 8560081960708442816524) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061) (lf 1053947873035026443)) (node (node (lf 88859811120685952352403462) (lf 8486529204579442917448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 101165136855062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445854497302812229816) (lf 900805692213329948)))) (node (node (node (node (lf 1597575) (lf 9150638988642703196188) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 1053965465221333076) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8560027925209495666714) (lf 1712209) (lf 1712209)) (lf 16510730430)) (node (node (lf 95118293049477) (lf 16643981396) (lf 95118293049477) (lf 95118293049477)) (node (lf 855787295844221082) (lf 134703730999338) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 114361557975082) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 3691241495) (lf 1008911876090232884) (lf 3691241495) (lf 3691241495)) (node (lf 125907840311491) (lf 1071957875511640072) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 7969903275824812474438) (lf 61029808136231) (lf 61029808136231)) (lf 16644137080)) (node (node (lf 12819095703) (lf 7527172404258653405242) (lf 12819095703) (lf 12819095703)) (node (lf 7969930299079227113608) (lf 7453160227091591118868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449944113) (lf 1053954472319729740))) (node (node (node (lf 2483200005) (lf 13422362676) (lf 2483200005) (lf 2483200005)) (node (lf 7449468971) (lf 1103490769484300296) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 7969903251635556663322) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227913)) (node (node (lf 1695889) (lf 1008900880973856812) (lf 1695889) (lf 1695889)) (node (lf 12953575583) (lf 134705745166440) (lf 12953575583) (lf 12953575583)) (node (lf 6376087631) (lf 1044936280431722544) (lf 6376087631) (lf 6376087631)) (lf 3187075)) (node (node (lf 1777849) (lf 123151745450036) (lf 1777849) (lf 1777849)) (node (lf 6912794691) (lf 972852292611670024) (lf 6912794691) (lf 6912794691)) (lf 66527500755017) (lf 1116987274916986924)) (node (node (lf 2617548835) (lf 1026926274868314176) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 7453376399873705295892) (lf 129207314800843) (lf 129207314800843)) (lf 2007251) (lf 1026940571136852058))) (node (node (node (lf 188423) (lf 16643981366) (lf 188423) (lf 188423)) (node (lf 105564995961004) (lf 1103473178103300116) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734747664404) (lf 7453367401470543560740) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 5436219409) (lf 900814489111822380) (lf 5436219409) (lf 5436219409)) (node (lf 17248559289) (lf 1103512764146368586) (lf 17248559289) (lf 17248559289)) (node (lf 7181492323) (lf 891820490707484740) (lf 7181492323) (lf 7181492323)) (lf 1035913685531148316)) (node (node (lf 120409073901723) (lf 1116994970222805046) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453641) (lf 828753600296828940) (lf 44535120453641) (lf 44535120453641)) (lf 61030076604459) (lf 126453166161974)) (node (node (lf 125905692565667) (lf 1035937872303784008) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323595) (lf 828753600967917590) (lf 130306155323595) (lf 130306155323595)) (lf 7986798647) (lf 94568469331996))) (node (node (node (lf 106507) (lf 119860189937736) (lf 106507) (lf 106507)) (node (lf 3557179412) (lf 1103500666968145956) (lf 3557179412) (lf 3557179412)) (node (lf 53332287332425) (lf 1044936279760633894) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 14161191059) (lf 8634085127377715462188) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 675614717204676616) (lf 1613893) (lf 1613893)) (node (lf 55531914428452) (lf 7453367415764194721854) (lf 55531914428452) (lf 55531914428452)) (lf 13690830859)) (node (node (lf 14832345237) (lf 1008918473160097846) (lf 14832345237) (lf 14832345237)) (node (lf 128106595147973) (lf 936849886958714892) (lf 128106595147973) (lf 128106595147973)) (lf 1067481769849749676) (lf 1008916274136809479)) (node (node (lf 126455045701766) (lf 9150620998433449492552) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695823) (lf 7453367393773962166294) (lf 1695823) (lf 1695823)) (lf 2105533) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 286739) (lf 8265042150715703230492) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 9150566957436944203852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 8560181045397803286550) (lf 5302214727) (lf 5302214727)) (lf 1941693)) (node (node (lf 1269899) (lf 136352864600136) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 134702523793446) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 7674737338654227218470) (lf 136904298930377) (lf 136904298930377)) (lf 3178801)) (node (node (lf 29139004465171) (lf 109955995058228) (lf 29139004465171) (lf 29139004465171)) (node (lf 55530505183301) (lf 909801896485928968) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 8560199081786545356862) (lf 130307766132901) (lf 130307766132901)) (lf 14630871130)) (node (node (lf 1302559) (lf 126450682986550) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 7453340366678639755276) (lf 128107668906183) (lf 128107668906183)) (lf 7449927727) (lf 1026930675532202056))) (node (node (node (lf 1597587) (lf 112161729380396) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 9150593986731289870426) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448785) (lf 909811792090578970) (lf 5436448785) (lf 5436448785)) (lf 17249018049)) (node (node (lf 7526974222789667537028) (lf 136354072559706) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12685107357) (lf 1103490772168654896) (lf 12685107357) (lf 12685107357)) (node (lf 120410617757850) (lf 909835981346619434) (lf 120410617757850) (lf 120410617757850)) (lf 3342667)) (node (node (lf 12416376981) (lf 109956800512052) (lf 12416376981) (lf 12416376981)) (node (lf 918844288368394372) (lf 8560172030501967134728) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 8560226107782356140102) (lf 131407143297191) (lf 131407143297191)) (lf 918828887084204043)) (node (node (lf 1286289) (lf 9150485882748046737466) (lf 1286289) (lf 1286289)) (node (lf 1663051) (lf 7453232284685629177876) (lf 1663051) (lf 1663051)) (lf 7382630448) (lf 123151745449995))) (node (node (node (lf 11074084997) (lf 15301640244) (lf 11074084997) (lf 11074084997)) (node (lf 12819226791) (lf 1103509461182251016) (lf 12819226791) (lf 12819226791)) (node (lf 745555) (lf 855774093314965540) (lf 745555) (lf 745555)) (lf 3195149)) (node (node (lf 1433735) (lf 918828887084285996) (lf 1433735) (lf 1433735)) (node (lf 4362584112) (lf 1103500669115629636) (lf 4362584112) (lf 4362584112)) (node (lf 6510329936) (lf 7453376415266868084784) (lf 6510329936) (lf 6510329936)) (lf 10470088732)) (node (node (lf 50031738724379) (lf 1035947767908483124) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486430125394151096454) (lf 675616912738271244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835916005) (lf 123154631229492)) (node (node (lf 15235063971) (lf 9150639008433912496192) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7969903248337021779988) (lf 1679437) (lf 1679437)) (lf 1859795) (lf 1053965465221333003))) (node (node (node (lf 1368199) (lf 109964048269376) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 134702523662358) (lf 1466419) (lf 1466419)) (node (lf 6376071191) (lf 101166210170918) (lf 6376071191) (lf 6376071191)) (lf 3244315)) (node (node (lf 1187977) (lf 9150485875051465343020) (lf 1187977) (lf 1187977)) (node (lf 5033730115) (lf 134705744511070) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 108863999950918) (lf 15772459235) (lf 15772459235)) (lf 11543863340)) (node (node (lf 1286173) (lf 1026926274868150326) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 882782497342308364) (lf 57729796874309) (lf 57729796874309)) (lf 1071986469458690250) (lf 102260219002891)) (node (node (lf 125355399856260) (lf 8486484168583169130568) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 7305703369191469744150) (lf 114912724033677) (lf 114912724033677)) (lf 66528373178456) (lf 119857237147676)))) (node (node (node (node (lf 1138821) (lf 9150485866255372320796) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 9150621000632472748108) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7969930271034297679894) (lf 7449862223) (lf 7449862223)) (lf 17249001663)) (node (node (lf 24740957888517) (lf 128656551526476) (lf 24740957888517) (lf 24740957888517)) (node (lf 32439015923739) (lf 1103496269055787046) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007624) (lf 7969903258232626429990) (lf 136354476007624) (lf 136354476007624)) (lf 3244351)) (node (node (lf 10182836931262867980292) (lf 128649974431796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734412128261) (lf 882806691161735176) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003056068993060733092) (lf 8560181070686570725444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 15301959780)) (node (node (lf 4228112407) (lf 1053962166686400566) (lf 4228112407) (lf 4228112407)) (node (lf 114912455598217) (lf 7969885229540465754124) (lf 114912455598217) (lf 114912455598217)) (lf 131407411994799) (lf 1117002666804314123))) (node (node (node (lf 872488965) (lf 125355869110316) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9150621013826612281444) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 101165405290522) (lf 123709085556937) (lf 123709085556937)) (lf 3195139)) (node (node (lf 385041) (lf 136354475212896) (lf 385041) (lf 385041)) (node (lf 864795044787617948) (lf 1103509463866605616) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305037) (lf 111056983244842) (lf 15101305037) (lf 15101305037)) (lf 3277145)) (node (node (lf 14564139159) (lf 1035937872303685684) (lf 14564139159) (lf 14564139159)) (node (lf 1026932878649892996) (lf 8560181037701221892104) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 972888576495386698) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94567328809004)) (node (node (lf 15101075613) (lf 7527172407557188288576) (lf 15101075613) (lf 15101075613)) (node (lf 99740291179273090748661770) (lf 7453277320681902964756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974899) (lf 128652189450324))) (node (node (node (lf 13221601413) (lf 13422362678) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 134702523580428) (lf 4362477615) (lf 4362477615)) (node (lf 6107586579) (lf 828759099465662500) (lf 6107586579) (lf 6107586579)) (lf 3211535)) (node (node (lf 7600842271574581133446) (lf 1116987273641377836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691389105) (lf 1103496271203270726) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272273) (lf 7969903263730184568880) (lf 15101272273) (lf 15101272273)) (lf 85771235524636)) (node (node (lf 85231410240267290920763402) (lf 1035953265466703924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 693631311247785996) (lf 1646665) (lf 1646665)) (lf 1117020816129425608) (lf 136348770959412)) (node (node (lf 1351717) (lf 8412634141893413404744) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 972858889681436692) (lf 44535388872717) (lf 44535388872717)) (lf 2040053) (lf 1117015860944044043))) (node (node (node (lf 9740205138888510980100) (lf 123158187999296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 1103473179177041956) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 855785095410728998) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 1712273) (lf 981879282807242796) (lf 1712273) (lf 1712273)) (node (lf 13624713411) (lf 7453151213295266594824) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 972888582535184458) (lf 15772442819) (lf 15772442819)) (lf 1105974)) (node (node (lf 15944663597068) (lf 981894675969933366) (lf 15944663597068) (lf 15944663597068)) (node (lf 57729259970569) (lf 828759097855049740) (lf 57729259970569) (lf 57729259970569)) (lf 130857656139978) (lf 918839882200645643)) (node (node (lf 10846928735012479320070) (lf 8486511190180933402696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 909828289865531414) (lf 130305886822541) (lf 130305886822541)) (lf 141303956185273) (lf 136349911810076)))) (node (node (node (node (lf 1138823) (lf 8265123215508996046876) (lf 1138823) (lf 1138823)) (node (lf 26391299309580) (lf 1117012562409111636) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893198023) (lf 738675004102967322) (lf 13893198023) (lf 13893198023)) (lf 140753999085758)) (node (node (lf 81000834017446539126980612) (lf 15301640276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105016045559963) (lf 134701985955882) (lf 105016045559963) (lf 105016045559963)) (node (lf 51683154083914) (lf 909823886718533674) (lf 51683154083914) (lf 51683154083914)) (lf 3178821)) (node (node (lf 85771907383428) (lf 900825483422728244) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 972878683709308936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 972885277960503364) (lf 61029942616135) (lf 61029942616135)) (lf 15704612970)) (node (node (lf 1564831) (lf 1053967664244621366) (lf 1564831) (lf 1564831)) (node (lf 119311039013001) (lf 8781559983183671934988) (lf 119311039013001) (lf 119311039013001)) (lf 16040911023) (lf 1008918476045942860))) (node (node (node (lf 1409392645) (lf 442420) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1103478674856214536) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 7453376403172240179226) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326211)) (node (node (lf 1187975) (lf 136355146301546) (lf 1187975) (lf 1187975)) (node (lf 11732412989545260630046) (lf 134703731900490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338139) (lf 909828291610361904) (lf 6510338139) (lf 6510338139)) (lf 3285391)) (node (node (lf 14564139157) (lf 1053954470104891444) (lf 14564139157) (lf 14564139157)) (node (lf 6912811079) (lf 8781559980984648679432) (lf 6912811079) (lf 6912811079)) (lf 57731273498697) (lf 1026915282100977708)) (node (node (lf 15101075601) (lf 8486403099391829803072) (lf 15101075601) (lf 15101075601)) (node (lf 120410282221763) (lf 7453340371076686266388) (lf 120410282221763) (lf 120410282221763)) (lf 64877763379250) (lf 136348770959444))) (node (node (node (lf 7231862348606289805445) (lf 15301640246) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106114751783085) (lf 1103500665357533196) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 909828290805055524) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 5435957261) (lf 8412580083304722071596) (lf 5435957261) (lf 5435957261)) (node (lf 12953559225) (lf 1103496271471706186) (lf 12953559225) (lf 12953559225)) (node (lf 1859683) (lf 909831590682116158) (lf 1859683) (lf 1859683)) (lf 85771235786780)) (node (node (lf 102814874558611) (lf 1117021358502264884) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 7010501415318493364236) (lf 40136939708425) (lf 40136939708425)) (lf 136355080093896) (lf 9328820278)) (node (node (lf 55528894341157) (lf 981894675970031688) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633050636) (lf 7305649325995941199894) (lf 43985633050636) (lf 43985633050636)) (lf 991351) (lf 1117019159478976519))) (node (node (node (lf 13490069641) (lf 136352327729216) (lf 13490069641) (lf 13490069641)) (node (lf 12550824083) (lf 1103490771363348516) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 936849888703545382) (lf 6510288969) (lf 6510288969)) (lf 3309863)) (node (node (lf 1812111379) (lf 1116987273641623596) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1044949475108126800) (lf 57731139018789) (lf 57731139018789)) (lf 12886040640)) (node (node (lf 103914386186381) (lf 1053952271081603126) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745161) (lf 882806691430170636) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941) (lf 109956800512007)) (node (node (lf 127005338427555) (lf 8634103157169387765832) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 1044936278686892054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2105589) (lf 900805692213346332)))) (node (node (node (node (lf 1204363) (lf 11543150636) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1117015860944044116) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 747682203357724698) (lf 5436465225) (lf 5436465225)) (lf 2105593)) (node (node (lf 112710479093893) (lf 123159932829786) (lf 112710479093893) (lf 112710479093893)) (node (lf 104466222637210) (lf 16442441770) (lf 104466222637210) (lf 104466222637210)) (node (lf 120960977617098) (lf 12348801066) (lf 120960977617098) (lf 120960977617098)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 1026926274868150324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840344261) (lf 7453340364479616499720) (lf 125907840344261) (lf 125907840344261)) (node (lf 4353927054535982596166) (lf 8560199086184591867974) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 94567328546860)) (node (node (lf 1302685) (lf 900822185693216826) (lf 1302685) (lf 1302685)) (node (lf 8560226109437932765320) (lf 7969669061156398088212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449747505) (lf 1117004867103031372))) (node (node (node (lf 4630683653) (lf 13690830900) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 1103492968507588616) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 747687700915863588) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 1302667) (lf 1026915279751774252) (lf 1302667) (lf 1302667)) (node (lf 12819325103) (lf 134706147819630) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 7453340386469849055280) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 14564139145) (lf 126450682986548) (lf 14564139145) (lf 14564139145)) (node (lf 6912860231) (lf 8560262102494514708488) (lf 6912860231) (lf 6912860231)) (lf 8121032805) (lf 105562444922932)) (node (node (lf 2885984291) (lf 8412697187890150195264) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 7674737328758622568468) (lf 129207314768067) (lf 129207314768067)) (lf 2007219) (lf 1053962168901124186))) (node (node (node (lf 319495) (lf 109963645616186) (lf 319495) (lf 319495)) (node (lf 97318457409680) (lf 134700106858516) (lf 97318457409680) (lf 97318457409680)) (node (lf 48384216432660) (lf 7453376408669798318116) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 9731940489) (lf 8043681230626878980140) (lf 9731940489) (lf 9731940489)) (node (lf 17248559281) (lf 1103509466014089296) (lf 17248559281) (lf 17248559281)) (node (lf 6913024067) (lf 936856486981271620) (lf 6913024067) (lf 6913024067)) (lf 1053928084040663068)) (node (node (lf 120409073868947) (lf 900825483422728246) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745223) (lf 7305658327697637818380) (lf 57730333745223) (lf 57730333745223)) (lf 60480320979018) (lf 128652189450294)) (node (node (lf 125905692565637) (lf 1053952271081701448) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 7453232285785140805654) (lf 114912724082829) (lf 114912724082829)) (lf 974903) (lf 10469408796))) (node (node (node (lf 221195) (lf 123158724870216) (lf 221195) (lf 221195)) (node (lf 3557064724) (lf 134701181026340) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769429) (lf 1071957877524906022) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 10403111059) (lf 9150593961442522431532) (lf 10403111059) (lf 10403111059)) (node (lf 42336097181763) (lf 7453178234893030866952) (lf 42336097181763) (lf 42336097181763)) (node (lf 57181383196708) (lf 7453376422963449479230) (lf 57181383196708) (lf 57181383196708)) (lf 13691347020)) (node (node (lf 12684861581) (lf 1035940071326974006) (lf 12684861581) (lf 12684861581)) (node (lf 110514274869385) (lf 972878683977744396) (lf 110514274869385) (lf 110514274869385)) (lf 1957999) (lf 1008916274136809483)) (node (node (lf 126455515504774) (lf 9150639012831959007304) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436465227) (lf 7969876227838769135638) (lf 5436465227) (lf 5436465227)) (lf 2007277) (lf 7379562406379015110684))))))
set_option maxRecDepth 524288 in
private def p20461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec0df820d1b3e3112038c1f500be08fc198828317a62fa457c8be300fe062c14681c1041619fc33e86bb0d7e18f4339864f03e2145460680d901660ff470b840b181230040728d4f17fa00d4038834f06da37cc6054331847e0cc457f8c2917a603647154331847e017c03f8965031608fc64b8be30c962c1a0fac3310bfa07d43418c6d18d22c146118b61046a0204146818b04220824346c67d0d7e193c64880d900b608d420f4683850638d45e941f58662232c198807f031607d46368c6916c208d4146821104120ade33e86bf0d1a0ada0fac18b00fe017c11f86831616325c5f48b73051a070407c80d3005e082c33f867d0d761afc31886730c9e002c0fa80b305c60cec28a83fd198f331c4c7c06906991a0e11f805f00fe1a0c4b2c28d0382082c33f86bb0ce6361a341cbe3160e062c11f864b81b2198a20fc4bd01650cc66408cbf1862328c58f8bf9170e017c119807f038203640c480f9005e08441038dab0cfe19f434185150d761afc35886310c7a193c325800b00e202cc04b82ff0662107c67e8cff1a9e340a2fece390bfa232e6118c2916aa309c02f823f00fa08446d845fd9c7201fc0c58e37031601fc11f85fd192e2fa414681c101f2054c335cdd7041517f611f818b0bfa0b1433580d90cc6232a335c18b00fe2c1c57c828d1bd203e43358152919708fc02f807f17c62d2c1468d87042236bc10445fd9c62263c4b28251119615d42b682290b8217f430c4e399c72308c1418bd29c7301fc0c58e351c6f31b46348bdf16c208d414680f90422054c1048dd79bae19a271ac18b00fe017c11f828317d22be45f18b4b01b20a340e0802f0422082c33f867d0d061aec35f86b10c7a193c32580710166025c1a783fd083e0f1c60480ef086d1a3e11f805f031637a43478d869c6717ec30482e08d1f19cc35d868e9c63129c25185c30bf61862717cc751c5b0a0c5f74e2b831e198a353c6950d4d38a635e86649c4f01f406a82150072024a712c22b1c47038c1314e21804e0cb26c0c0671b01387e0e182491b3538760ca80ce9c37070c0f34dbf9b7e082a70cc063008e01e270bc0dd080602ca329c6530165364602f8d909c2b03c420980ce9c2711042db4e11848a098a32dc6b70cb5383e34e86389c1b016c0364e0b878e10da704c2391b0d0f1604483c49c0f019c12080ce9c0b0da42154e03817a033412f4e018506198a6ffc5df0b6d37d66fa83c483ff019c0ff4dfd805e025a6fdc0bd04c537e66dc867e9bef0ffc02d82e906ba0d026fac01d019d37ce267843a9be3086c6cf4def8172032c12f4ded9b721aaa326c64d016537ae17683268cef016c33b4de9851a0ad26d4cdb90d11363e02d80748cef00cc036466380b6198c358867703de001c0018d8e8cc7016c32086631b511a4635b86909bcf083412d4de5843609926c8c0f9031202041468283029e37746d086668d47002c0598d910c5d1a6e35d869a8d271a54351466b8d261ac43354de38c9e02ca6f0c05b01a6024c0378ddf9b7219226eec0f9023d376e22384b7093137260338dc89bab032c6ea4dd9848608926ebc6b70d01375605c82629ba703b41314dd180d2104c1a2c2ed0689373e34186b10c953736071821b04b5372e04280e3043636ca0fcc24103f136160598d8500dd37261208d809b8f368433f46558caa02ca343c26b04f919ee33d868704a936c60e08db11b0d37160708d828cb3196435f863a9b871054067462d81be18b26e0c26b04f536fe0598d910cf936f635e867a9b771aec3394db98d7618f26dbc05f006201b2323c6bf0c8d36d6326867b0166052c1054db3809a02926d5c08100be07046d58db1840e36be33886a18d7e19f231ac05f1b5518b604280430149011602180450309001633786770c5a18d431c86a10009194632880b2800b0014038469f8d761a7a6d6c66f1b5707040f84da980da000408f4da7808e35726d2c0891b4710440674d679ace02ca6d0c6bb0cbd359e3298d67023d1a2e31a868a800b00141a04d9f809a07826c1c08502f6360a32ec6bd0cb936760598d859b0a18e26cdc06703f1366635b86689b17362c3374d978312047a6cac54903cd364e35e866e8d3b1af434e4d918d7e193a0b1c08702c519d605c825a8cc3198435b86749b1f047c0368d8d8cba362e35e86389b131afc32c41eb8c6a19da0f1c1e3002607aa6c3c1c103dd361635e864c9b07012c0524d81838607e26bfc2431aa935f603482ed0691353600a802903c1072e0248d4c82cb021c0b241c98392072c2e6453d8baa14f42f34d7b849a0b1a6bcc5e10c2d10f62b984ab07760fc2219c433017a10f26bbc61f0be535d62398d73888211626a9c2f51aa535c6044841705ea0f12343c6bd0d0d35be15282a09adb188c6b5c2a90c1535a603483449acf1adc33041c78186032401541c5838a071c2e64d6580d2105c1a24d63895e0fda6b0c027022d357e25783fa9abb018c1cc80789ab7173c2f085f49ab3098c06581b89aaf018c07480789aab03b416d82629aa7022420b83c09aa3134c266860a9a9f104c034837905da0d1a6a6c06301d60e3c03c4d4b89660ab43054d498966182a6a3c3a9092d35161d485629a870ea424d4d418bb217aa69fc5eb0b5e09ea69ec2510b5134ee13782b3052134e625b8447092d34de21184291411) (ReplayFast.packedGroup 6 0x65c0958be30312193c31c864d17fa32c42078cae97fb0ff412580cf00d2329c2058cae87d30364613807f0466017c5e3812b17c606245fe418381ca060c1f480a68d6303843584bcb85da35a2358c075038208c409c81eb15fe3414099812b027a306c5d08bd30d620134018864f01ea083431c863b014a36f46c481671b612f262018cd0978f100c6574bbd88ae04425d1cdad0585196e32d8632972b04cc5bd46899c1a00bc5bd4671838236f4105828b058507ae0f5868901b201d40e082310ce204cc5bd8211005e32fa338c1eb0d1201d433880d90382017c1188081025604f4358821116862d2c5ca80f70062193c0c486390c9a364c31583fd0c6a0b8c2348515131e2e2a358c1c104621ac410385150cfe36e45d14671838208c45bd8bb30422193c6fc82068cd7053c6eb820a83d71a2403a81eb00e118f66dc806e84430bb41a341eb832e03640e082310c7a013411081eb0ce237140bd8135041a19ac10382c50cfe36e46c78ab781c22adc677864b06e633b2338c1eb0c7a013468280e1038208c45d980f70c9e00c431c863b1b7a3624103820b041a02940b38dae83d718f402680e101b2070411882d1026604ac09e8bbd0ce207ac3508641040e193c6c78db5041a2f1c1b980a907ce2f125decd0501c2065c06c81c100be08c404086350a2a2e8c31c863b1b7a3624103820b041a0a2c05282c302ce092c5de80f7006236ba5decb9d17960624326840f17912e8e06c864f1b1e36d45e3837306c22f146a78bbc8c7b341462b8d0501c203640e0805f04620204099812b1b6618f45d18bd902ce083407b864f0062062405286390c56193400a804f1b260ff462e863505ca14544c78c5e9b6b03643278e0d006a2ee26d9c1c1046218f41078ba301ee193c01886390c7636f46c48db1841636be6e0810e8c7b03640e082311b1a081c31e8ba29b5b092c30a4cf185ca0d02344ccf10d11192e053864b037136ae14580cd0585369e1f580a899e304a409d813917de33bc2338cf0844f106c0674223844e181c1114d9f826204cc58946898d122c4a649c2ed06fa0caa110c04d01c2088459ac17f01492cce2b9860a8d1304ac09e8af91666119c59a467d8d02198433e466b8462020412a866b0d12000c6474c85869e0dd41ae8c93190a14246cbc2ed065536360df8033197d361e2ba82289b0700e40df8d778126373c10342f39bf201ba178c2f305e217326b2c18d0c9935867068d8d0cf9356e2f7828880eb01d463a4bdf8c3e356a03ac12b027a01d45ef4d5984d209ea682c0d9046200cc10781bf197f081c33f8c8f9b723832606c13918e9302e0b486be97fb3674327496588860c1422c48cb8876192c21b46bf81ee02ca335c2310cd51af600a8d60800b018400240b3847602ca35dc0db1c091ae603e8de08d6f03b46ac46b580d23852359c07d1bf91ac611c8daa80e7016c039406f80b601ba0a7c07f029d07be02f81ee812f01f404b42078102081a0a8c07f02a1054e03f8152868301841a0409380fa024a1d7c083075d07ce02f81f283e3017c0f8411f80ba047a1d6c0830759025603e80948d5f10941e8420b8102082a318c6bb0c61193635e864c8c571af431546ad8d7a1ad2352c6bd0d491a5634a86ac8d331ac435c468d8d621aca341c6b70d5d18be35f862e8cdb1afc34c46378d7e19b2005c637001518ce319800a8c6318c4005462f8c5e002a315c62b00150ad6146818b04760ad2340c05f1c1119f607c805d1b2d07e603381f88cf7173c6bb43c181120f02054c085015114362e8850c878702241e141fd80ce07f20fdc06703f517c62e785f0868f01a41a3412180ca0482053c085014d029604280a48a17174428545138ba2144a287c5d10a1d14462e8851080f3018c03c45f38b9e17ca2fac5cf0be905860438160869301a41a4434b80d20d2a339c2f51ac919be0238d568cd303ac6d342358c42182a038c071046a19a2335c67b040d19a60958cd68ccb15dc305463d8cfe1aec31e864e8cbf2bbc0b48aea846b01c411a812b196d08d60388235066117f6277802a866304ac64d4235810208d419880710bfa070409581230cbe1aec33f820b051a30b232fc63d16262ecc327c0d91b6d192e1f58d508bfb01c40958c74866304a403840b38102062c146866b029d01c603880b3056f04e466b40b3816630a46368c9717d201fc0c5828d047e070414182b7041502ce05983310699107e2bd83f0869b04e464d433186620d1609c8c2c866307040408235051a082c33f86bb0cbe07d409c8bee83eb062c02f82831bb902ce5ef813b00eb323c2338c9080e307d40388c81197e30c46518b1f17f2335c059818901b2070403f823300be01d45db80e11b06083410383311a0901d607c80d9038201fc119805f006236dc31c86bd0c5619bc6da800b03e20ff4171833b19fe01a4036c05f00da0d3431c85150d7a36b2036c06d00ea00d41a7834519f902ce07c818901b2070403f82330166081c33f86bb0c7a36dc104c133176d02ce07080d900fe0214106820f1b8a316c5db804d1b6e029431c81670d7a19940a8407183ea01c46368c69160a308c5ef8081051a062c07c80b302a6053c0b38081046a03843468081010a082c10481bf041a36cc62243318cfa1afc327841e81670a3404082350cd21adc340820b0412)) (q (ReplayFast.packedGroup 6 0x61c1218239059e19c431c86771c1a00bc0188209024e2d2a104c2cf048637340958bd880db08240368221848608e416981970ce218e4344406d838208e40368207041a082c1458243059e19ac12d420985a6090c7114151994e315a000c001186205440c7818a82a301d40008151000d062e5e9812b185905466168c31047238040958bd2800301c40768000829300bc1b483cf00de02566ef8094828b0ad45bd41199696302c5ce400180ea001c11c81c10102017c0388209023200040c58151170e00bc70686390c76364c6de86471b1218d41058207028a05241098123012a18ac62d8bb7078e0b8c26f8111088a0c0467e82eb00aa0cb428d85091a0d05460c58239038210146e28bb70062383431c8d931b7a1a0431a820b0bba0a3c142400180e2001c03a820904720704040805f000201b4105828d170e00bc70686390c76364c32686471b1218d40a88123176d0546714815080db08e4040805f0cfe1a846dc8dbb1bc638346c7863507fa00d4017834f066a14545c4822117150006038800700ea08240008239080a01b219cc5730ad901b603282390382020402f8dc5176e03dc0188e0d0c72364c326862b0c6a0ff4171833b00da33fa000c2390382020402f828d0002082c0b3867f0d42372c6dc8dbb1bc619dc7068d8f0c6a0ff401a834f066a145462e822118bd054607b81690c56054404a811109be0cec226830105d50ad66058bb2841308e40e0820917f20a34000820b02ce19fc6dc86771c1a2f640178684841308e415a86630506335c07c833918b6197c6f28b8717fa082219cc2390cc60a0c0e0808100be00cc33b86391b261934315863507fa0b8c19c8515131e33fa32fc2c50cbe2fe434782db1c591a166e58b4a8cbf08e4331828305b6335a202c20d0436363462d407580e2024c03a434589ce142a03ac07101da01d4092c34515fd01d600380750382194c0928b1f1816364420242b7848a096a092c125056d195e122825e824b07046058d910249194e0458239038205a43298b1f0cbe0a34105867f1b4207d40918af88ca70adc11c81c1051a082c33f8da103ea04960948131173902ce717868080eb01d400381c1024a2c7c0598d9101ee101657c812315dd049603a8007038210145c380b31b2203dc5a581251685101603a8007027210140bd864599ae070405980f7176501d603a8167000e08e40e0808100be101458f8aeb051a062c042820b0cfe1a846d08de303ea0ff457c84d380ca3872202c007047207042028b87051a082c33f8da103ea04a45a5440584720704316820d040e19fc6d081290272335c0fa8bee856b062c0c48bf880eb059c03a8006819736840fa407580e208e40e0805f0cae01d40388245019606e4269861a80eb032c0dc8071048a020403a8653056a2c7c3228b36856b12fc122862d0086083410f8079014e081c1a783c7095e1a141f8869506fe10ac20284011a4101d60388d0316622e4c15a828d025204e410e821f1c5e0a7c03a465784ae0b6c5bd862d1625194e0408b87172e1916146818b080a36fa15acb310c5a2e4a003c071000e024e16982431ba5001e6068b0518d2320411d8b0b16c2034c6488c29188a00bc61180070c7201bc32280950126083432b8ba7190632341a783c70316016c03f807101da321406683fd04b6194c34882b4990b03b421b4c8380a20da46428c828caf001c32b80f7181604440dd830503c201546414c9198462c2c5b08169174e04cc63a42b5858a0b6c15a81231c5d2c2e648807101c631a46118b0b02f62e9c6528c81195b090c1698262994b03dc65280b29923059c585cc0d160a01c463a8c6918462a3416d8c6d191a036c5858d7f19012c2e6e58c45037e01fc11d828d0316082c33f86a11b722c2a636c0e30d6e099426984cd043a087c3054b0b9b963114019805b1bc601bc5858c8d08063242000c0070c72383400080030165001e146823b1c5236f463680070415329e16982431b9932960dd81bf1be23112636c28d0316053a585c34f01c62a3416d826304ca03344adc21d119501d62b5895a80e301c465b807100ea326a0f5c4e70ad901d603881eb185901c60388075161631b2614c2131b052c2e64b8c2916e604e45858bfd02662eba649c02f01a635da5fec16901ee00bc06981c10472383431c863b1b7a3624103820b042636ba5e3c26b0521049e0938b42975702ec335c0b90585043e0758d5c80eb01d41198071021e309c5aa81c104220354103867f1b7204e457f8281805e3832087c07500e207ac5b48139160e0354119810f02562f8a087c02f1c1a18ec6c4863900fe017c0c480f91ac219341408bc719562ff40de810f17550fa66568467195d043e0b4827b021d01c6038813907d231b43358b0a97d3104c6b44bc98a42263a358c509192519ae6148c97025604cc5f48baf006201fc0c486b101f20b440cb82390382017c33580730c72364c338862b0c6a0334171833d0a2a331a335c2d1032e2aa41a78bc902ce05fc3358dab11952f26652813d009e2f22652c0e1014e04f41f38bc9999e0db466148cb81c2232a358cccd01b608e402f8e0d0c722f2432643e9827201c43588c69160e0fa45d5c13317552ff61fe8d9300be07c428a833f194e263c6a782e3194a00d431543e987d232ac0728c2701b201fc119805f010a) (q (ReplayFast.packedGroup 6 0x2dde1378b0695830a3436d879701221ea404480850046003c0438b6316a6080456080af0f8a0cb41868b7697130ea464d4b87811202bc3e2830d08b12dee0eb8dc096e312cc1fb4b6b96ae1d5c23c8d4096cb38cc048824d042d2d6e0488b5296af11fc58fc5d70bd51c86390872f0bb22c7c0da873496a312a45a04b1f88fe17aa146c28d0de62c7c39081a916a12d561fc83f7085e0caa5a8c26f0e5e1b3438f8b4d821609f258fc2db05522bfe0428229044615e45824aef84d209f2146c6f3050e1c7458581a9163e0a3436582d116ca051c38384a915de1c0c385813d16b611fc57f4b478a7e1c3a146c0c1041a02d412f828c966317642ea875c95831d7c3df85d909522b042f5428d841a0214007802105a22cc41468b4d03c22d52598c20d001e00845ab4b1f9616083416d82d116622d941008b51168e2c7a5b2c0c10042366c0438bd1183e309414186f0966306a45984b5b810a2ea45b281690d952d36109820f16e12d1e044800f00420794057871696630b5c16e82d105b603040108d9b041a0224042800f03c21b2c3788b31051a2dac0578b4d16a92cc6106800f004207840428b31169a174430585770dfe02445ad8b4705062d925b5c2010e2d2d8636a81470f292d5e5a881e1163d2d4604280870426083c5a84b5596ae08446284b4d8dda075c3874b4b89b613ea5a0c089010e128a3dfc7bf0dbd2cde1d4855e9663311c5ea8283187d2c7e0428087169a305c1088c189627003c01081e0961702fc00f81208307060c1154b0784020a520c5c40703152c16007802103cd17f62a485fc8f7f051c3df4aff810a0a345b5816917592be621d83f695df007c007811695d700bc0378ddf0d652b063d7847f0f912ade06080b504bd2a7644b8889060e21ea536c2010521265e0e181fa8d7f137c15680a680bf017c0de862a8d6b020c204864c8d4f03b4350c197019d1a4616d825c8697106c1a5468f996a3354344c19704860b4c16144fd89b613f2342c0cf010e0a82340c3cb07922d0233ec251058d062626c84dd132d002e353800a81f3062407c814e8ceb00fc5de46718ae615a232cc36d08ae01bc32c8110820304040b2466b8a12079a331c6210c29198611881bf041e081a132c40d0a2e0d020ccc19901fe0482054c0e30151097613280bb04b9197e426853f108d194e220847108b5192e26c84fa8c8b189c30545fd863e142a278c627065f0a1c2fa4325864a005419744df81ca02a2199c07d01020cca222c4e70acd101625583bb093d0fa6256815b09410d36275802a867713ac274802a866b170c24f41ad854a182a0d0c1ad0342033a199c251042d05be085816e866311d42f542eb85620b2216fc26b05290b66041807d056b10941e9428f80fe01f40b6422189b6159210ec4430935082e04280e1019d082600881e083eb12ac25241ef85da0dec6b441eb809e029a0c5c2e906c605120c1c5d103cd058e276856682a300d41ab814586820496707806e823f047c664836d1981047e1ab83611989046602180a6819715ec1fc40b3831e0a0c08f403b81ae00ec1e78096815f15c40f540ad82c2058c081849e815718e40374071806601ba036c4f10bf9001e1218260800301c4003800101a202bc03680ab160e036c0698cab16d2309c54e80ad1896372c026820904b502b608c81bd194602b41988be2815b0a0c0fa866103dd02ae1a6806d800202b405780d1000e01c40e080cb01b6034c0368a6d18762d540558ba1009637140bd82090306083410e8285040e192c33f8197032a04cc6dd80b3186102ae04280310156090c16981970d6a19c461b863900e60d3c1ab8361186630f41f384cf086502ae618818b050603d43408661023d01b600080cb01a6036c057800700e201b45c98b9501562e1c08cc2d30486061a055c1c1051a082c33f8da103ea0464095814480db000406580af000e01c403680ab0486012c16981971b8a05ec0998671043a086c62b8639026a00cc55b8072815701b40008007015e07046e2820d040e19fc6dd8681024604cc7178cd680db000403881510002032c06d80ab015e001c038812500da2ecc07b80310442335a12dc18104b60a1616f82d90c1508860e0805f051a082c33f8db91b7618c4039863505c60d3c1998515043e3382036c12b015e036c09280ab00da03dc018822115820b6c068828518da02741324285958203441048c6d04b705fc6a8826304ca033405184388443070402f828d041619fc6dc8da11b7618c403981f50c6a0b8c1a783330a2a300410fc413068d01b65db806d173904960e08d03051a082c33f8da103ea30240958cec81970494000807102a2032a104c21f1b4d05460688cac8197367c0038001015e032c32280070382000405780cb02722c7c35f8aee8197059c3298209019604a458940cb8382032c0a84209825604e40a8c1c1163e2be414681f51b8e082a065cb7b0c5a0834103867f19ae032c5f7406d850619f2000c00100da326a093c443092d01d60cb82c280db04ac5f1813d07d10006003807100ea0004036812702a22d520c3c0f104c505460178e0d0c7230b40e082391b7a081c1068243059e19d4338412780da30b40718243059e373460d82430472379c6c6406d80da049c110406d824e01b40a88187048608e433b863905a619c2093c06d0312) (ReplayFast.packedGroup 6 0x34193413780d204dc5e14797869e1aaa09bc1370e121e5c1b0835d179e133c5e647a1819202dc21b479780c62bca09bc34f019202dc03184bf08521e5c09b843b15e104de25f8477026d1e7e1aa8b22826f10a43cb834f019202dc031813708762c5209bc1370f2e018c06480b7069e10a421d8b388f3b139428647978f3a1e7c09b87968f3f1e7c29887a106c217b408d47af847e380208dc11b0e311e8623b8429069e032405b80690f5d1e7e3ce879708520d3c06480b700d21e7c3d08377026e1ebe21d8d228f4311dc03481371a551e7e1b083630f3a1e5c214834f019202dc09b843b1a651e76214834f019202dc034879d08762efa3cec42906c2130a3cbc429069e032405b879708762ed23cbc13508520d3c06480b708ee10ec679479186ae337a3a3c5090e8d1dee64786488d831b0432644ff8af6028c1fd433d85d20eb20a2c1d709fd00263888b108007002400181448237046c19e875f88521c2233dc5e10cf50cf619e848d0df11d56336863a8e230d741b48cdc8e1b15e46b6433f8af2182a19ec791023601a40318b3d1a520d7420e806900c61be41d1839d0a9a152c29882fd0e1a1c440f6c4d909f105461728150823b01a4033806306b20dcc581411b8ebe0a1c3aa80690f2234a40338c9500ca304c698878100b21b04377811d02361dec2f0861f0be21d6c2a5838d19a61c4468b823301b207b419f833d006a1a8a3bdc7550ef51e560c38cd28f2719b418947918e1211c4380478180d201940318b3d15fa11a4596475f8eaa1d7a3bdc06500d2032405b843b1a6230442348d248ebf33e40348ce700ca11a45fa475b818e02dc1314759895a182a3aac46f0ea91d5e03480670e9d1d5626187088e9f13942964747801a006c0f346ab819202dc21d41838c06060a002c00503e102c61a080b103e118f6215863d0d550d1e20d83468e830f8417783c0839307246cd473d854e352232ac05d0322195239ac2f90b991cc6029832c8e5f037c03c4729828e2c1a392c5e50c291c863148d6a8e2b0c2c387c4db09f11bc62d6845a8dc713ec2d585e887af0f5c27f82150b511b4e27286d28dbf139c2b446db89b6157a36bc58109ba157a280c2ad0af6028c11444a7802238820b6c4a70bc20a34253816d0de21c542ee86f304de02342e782a90112021400f80210dae1c3c05785790e2e08ac13c84dd0a02173421f85b68daf1c5426c8e130e051b365808c7106ae31ca253c4a70d991b566338c750aba31fa366c71d166217a22fec57f0b49129e1468531094e17f40b6862f0e3917f625385fd0c5f14e438a45fd8bc21c72253c5e50de602341548085094e14fc387857904561bb42fac1cf1b81129e146853102da1c721d5c5e302db189c2f9408d8de60a340b68629011a178424585f483d3178430c408d82da06bc378808d051a1cf437183ab095e07a45a087c083d31cf40d786e304de051c0f48b070fb507a639e8089010a003c0108087015e15cc3ea8d630ada10bc27687910fb2153c29b874f03d2075c60e43ab810a021c3cf809116a21f040a38b5282db02340b6873d0de209bc14687b7094e18bc36687db040229b415886230da21f642f286170afe158426b84db0faa15dc3e880c3016a0eac2fe843a8da7152428543ab811202141fa83ab063e10a43c846d18bba13742db46cd811215cc2b684d709da16dc2ee87d88d87174c32bc2b10c2d18be0448087087e110c0fa87c0894f030c05a8439051a02340b6873d0fa21e7c3db80890046003c21283ab0fb602bc3ea832d061a337a1d5c201193905f60be828484e713642db416d8352178414686f102da09cc1d586270be609bc253862f0db61eec0a3861905620a4a317c531096e1dec2c2c6150afe10a42d144a7810a2e0405a8c9f042232ec32b8614892b0304204c0211b3509ce04387350d9a1cc40a384b7185d05b6044808709460a3431382730bea11bc0428023001e12ac1d5832702da1e0439a86db0f521e5c182809108822e1c5b382010f910eae3138271891a17d20b6c4ab051a189c13985f508de05b4397872908821164182848d0e4905b62558605051a189c13985f50112021413883ab0b8e15b40b686d70f5e02441008b6284e312ac3c982710ca50eae0438089094d09ce04480870b86129a138c4ab0daa042c3a1416d888211c43298459091a05b408586d5060a1b4a0b6c743060a1d02046cb0b0112021c3908b6b03521254368875b011a1d64047c4a9094502363ab81470886087424c808d0eaa02440b6408d8812051c361808500f6021c25786d90ebe08041d58b4f17a20a54046808f032216cc13982710ac218bc2c28de2892b1c840d484950d961b7c3a3820104de0a540a38b410f411d1e2ec83308dbf1c845b58089036a1f2405787c516f61d1a36cc089015e0214011800f0ae62d5224ac28d0e422dac0d48089158212a4257849504021b7c36c8b890da91b7e137820114da0a541588b6516c112563908b6b051a06a456084af0952181413785d9092a022436b86d90dbe110c5c9449584de021404384950f3a1efc5ad44958bb2030404480850042021c057856d09ae13b40fd80010f2a02442db8b53092a1e843de853f061a13e23cac7930b6e110c3ca4ac18c0a09bc2ec80890db61ea456084ab0f76110c0a38b770f922e4e2b684d70b6d)))) (q (q (ReplayFast.packedGroup 6 0x158c36b857f0e4a1c4a10bc5f9010601f404082950ae215e42bb879b0e4e158c36b85650afe1c4c2d985e50c2e085c15882510ede29b427e42958c5217e403e80810f3215ec2b987390fa6085c128877300fe020c04085630dae15942bf87130b66179430b829505721daa314c6290dca15ec37e4629810201f410cc1d7043113f615c8764848309040ff44d1804a00440f344bd81c22cd20fec1c303f911b627385710a19001606c80038006001221ac6210c310fbe028811687db0c3427e41e58a8207921f2c5410a76150c51743e386ba2d4a1d6c0e904c50d1e49689db02162022194c88103cb150c45941db861a0c2c43c417f8a66150429f89fc82a727e429c89f48233037c08c413785ce0f241d6411d8a420d1a059c7dd0fd6075c3ef409788ea11e43d2405984d216da00dc0590166006c09b806500ce054c1b08be106c630541ab8bff0e8e2f6c0de834f06ba303c04b8beb0466193c08e863882a701940318afb08c62bf208ecd93066e07c208dc44308b102ce0598059827a0162088c1e10a2103e638086c702161ba2059c01b01660d841ae80f908d634c207cc0f9069e006c059836106ae1f6c09b80f500b2133408d832902a60f943148110823702cc00d835706c211ac68b411188d6006c1b1835d026e00c41b080c700ce34d464a8b991a5e1e5403e82e90c9e18e402f874718c903e600d846b0236006c059836106c611b42f340b3803611a400d806308d62cf202cc01b00ca018c02c8af508d601640318b18812f0f943e280c9018e02dc0c384370876097c1f1872080b3006c1ae806500b22fc42358cf480b3006c1b0834f019202dc03280591be62fca02cc34f00360d8406480b71be6006c2358cf880370d3c06480b700d2044404b80b300361c4402c401b816604440348097069e032405b801b19d20dd402ccdf319c5006e0598069012e04441a7800d00362bc467180db00b218e433b866b18a9016604b8111026e01940348bed01ea0d3c0598af119c6036c08e8ce70322100c0bf82b109a2132c55a80b7001a38a402c8cb50d1e0b4c1458b4f0c162cc415382a51856029407c816916f10166034806718e6016411986c082ff01940348bed00ce31cc02c8cd5047e0a0c3628d66823b01a404b834f01662bc43af8ce281670194034809717da33942338ce6812f01a4032875b027a025c6648be708ce332a04bc13d069e02cc3e28137022200c403480b7003a003404b81e502a60474327863b0c6e1d1c3df81bd0f760fb41f7832b09e6076c10680a502fe182c16ec2dd1ab50796034834f019202dc0068b0b0f7a2d0421a86bf1aa1025e0f280d9069e01a40338059012e1ef4194865d06ee322c68f82330c9e18e425e8d2c8cbb0364034806700b2322468e82330c9e18e425e8d288653007400683d9064d025e0f280d900620d3c034865d023a193c31d86470c6e1d1c3df8097171a0dcc5c74097837a00740068097042a0f1c0ed84f30651197606480b7086e0f641e380d90062383431c863b0c8e1d1c3bd82330cba025e034809715e60844624465d80d201645c88b8b097b064435a41e581b200c4034834f00ca003400d8c0506e60ddc6018e0d180e18ec323815316921e841e38097041a08540f28bd682a71f1406480b7001a232c1f386be816704440348137016604f4596411f84a20b2a059c75b00d20d3c06480b715e2047c3cb80b3160610dc2bb857b036a054c39b872b061611cc685415380d21dc42398b07171d02ce3cb84cd00d2054c31480b282a704f43e040b38eb601a41a780c7018a019c0328059027a047c06c87c116aa301464480f50c9e08cc31c865d1c5202cc68086ab1aa22cc46948c39031a01fc32684bd05860a2c0a94b5586da01a40328bfb08ce34325a9cb5306d20dbc6934b539a120dd46874b4f818e02dc00e800d04c215ec2bc832896830d3c03487bd07ca1f62596cb2d06e60db46844b2d9a160da4691475b85b61d6a585c7bd07ce1f6257bc36f15851ebe0c787ae8223018c034806515ee2cb45854037806e05a40884b31818a00640ba829702c12cb60318069027a2c42585cb2d08ce2caa581c0c9016e0fac21b479f86b61e7a579c215012d2bb6272850a83cb14240f2413795da04f409b4aed95da0d3c09b8af1819202dc6f94aed826e2bb409a8bb495db2bc4031813706ba2bb2578c13700d204d45d84aed826a2bb209bc06515e22bcc5818361026e04cc5cf4137826e11ac581caf300d20194581813317352c1e1088ca8960704dc579846700d204cc5e04af395e201a409b806515e633942358bf295e701a409b806506c2119c5f64af1826e01a40318af1165601942358afa95e32bc409b435f86be0dac5904af180d20194031846308ce2bda314c62905ae182a560c37319c51f663ec8d0b06ee343a3ecc36d06de34aa3e0cad106da2b0a3c0c35706c60d8468c4137826e1f043c087d906c204cc67c47db8f8a2b1a3ecc7d9026d18d611c863487cb032405b83e48ee309443b8477b81b201a40338c4316be00cc10a877b0d651f66034813319cd1e563ca8d308f031f043c047d5965e0d4c59347c98bc217c23e2c01d001a174419543e587ca10da3e0c135026d16be2d7827c823b01a40338c89023a321a3dfcc6306e631823dec7bd06e60dd469547bd9a460ddc69347bb803a) (ReplayFast.packedGroup 6 0xf4c6a0890c87a70c244b28d41120d0c266a0890885ff00dc35f8d41121500de088828b02ce00dc17f830907a627ac503847d0907108426443d382ce0f4c3b784430516116c08d8109021a0c1418089790f1e1e2c47389ff1a8e350c25d814f0cce120631881d11ab10f4e22188ed142227544c0847d04d2046c36882fd141e17942728d37172e26ec6ac8d3d039e2cf2184c47f06120f4c6a0847f12de0c1422c85ad0bd50f4e184844308fe0a2c08d8d41061e0c1418087530ea225dc462845b1a86351c08484bb029e199c69f833383a218c2184c47f1a82231c4b5853d12fe179421485431a7a2e5c4b042ff971e25f4240875f0f1a27344f188e10efa1dfc1d482690bb2110c10e827d04f6351c2db80f7021a07440c684e10c6500de5bb84831316285c4f08a250f6223dc3da8a0304d210841d483d107a60c2417f827d04f60744109833301ee196c01b4483977e120c4c18b4f13ad120e464848312da23744ef82690bb20ea413d85e9039e14c439b82fd0a1e139436b8a1a8e6f0ea41e883d50982084c39b8496919335044b688c9084214f44c385e5172e258c1288b54977f25ec5a789c896ef280450f898513b2284c50e85d9075217ac5bb85e8972711f44b24633829e3664319497d9a8225f44b8896513192dde1b58b76944f28245c98a271a8628b25c7ca0913e628b41828b8e975b004c0148326943727742418a1a8d8f12cc2bb809f0d8d2e4e5138443143d1afe35f893308ee253235fcb930d7e120c4934b939256120449e478d930a12044b8411185b22dac259857702220c7418f832315f21e345c94af9810a022405a80c315f11e363b7801b163e1e325c9c2a7174e2eb414d860f17252ea6031806502811dbe3b7847108f22f025c9c02508aa2e4a517cba705351dbe3b7847517991dbe50f847b13b104465b585770c462efc0888ba90aee12cc3b783f100ca018c088879705120a9c6e2817302820a841ca8a2e977f12cc2bb8bbf17852f3623989f2977f02dc5df4bc382222ea65b582a717521714307829a975312cc2bb87971752021404f8b9317592f0623b89e0977f03243b7843b07e12ea615385cb17521152088c029002a13a40884bbd8bc22e5a5dbc90f173624325dac41914552ec65d8827c9767021c14f4bb18b6a09a45cf4bad854e2e9c0158ba982ae0a825c7cb8f144d2e9e13a82770055073627581cc974310a469e4b9f932226044cd8b9d896e351a5cdc3a91a711e5e3cb83f897330fe4072843a972f188c15c8618972b0bbc1e14b938ba209d427585cc971f28245c789f2972312dc2614b8f8752108c1e84b8d8b620a7c5c5c1431a852e263dd850e970f14b42958b81883635a25bbc37107a11d6e2bb875a96d717442bb873c96cf14c42d24b658f7614425b1c10b04fd26260eb89888b4f28ac2bf85a696c30bf46b94b5f88fa046a5adc5d70bd12d562a185a8969f120c6a047bd8c3e1ef40f44b498baa17a25a0c2510b4d2cf6298850e966b085413f4a2b8c3e28aa598c53f0a8627da596c1d7105923ee47d87df13212c660eb88349443172414d48f394422bec4794b0b83ae225a411c1d710452c1e186830b13a513d627a85b696070c3422e4afd8a622bee0eb8b4a814b03840524af58b7216ec29441f9802607e20aec15d058212842e186188bbb09a42ee85b6869b144c286832306992bce1588d7a931335644c44af188f22862576c44108b528be2e4850a893b12742e64a2b8bc21852465c57f0abd14d62ea85348fbf075c6ac42d9895a0a9c16c473585ee1cd23edc419019d1f6602680a68fa709a43dd47c9849a0892378c47f0de11f1e20884d48f8b11d4378c6f10bd51f0e18687c1821609f42da845c8f7f107426a47bd85620b1a3ddc1cf04f51eb6229815f09411e9620883c28a6b14d42f447a188e228aa3cfc2f5082e0f0a327c64f0c311e6e208843a8f3312dc2624797878a10441fd4795804e0f123c0c53f0a8227fa3bdc2a90c891dd630f81e88d73175c35c44318862033a3b7c01d0edd1dce2e786250c151dc60cf80ce8edf03241e2476b8c421c923b2c6230c290cce19985648ebf11fc24089f08eb70c7c36947478b6a116a39dc0ef08751ce629f85ec8b5f16bc2f447378b621592395c54709ca1caa399c4d90a6613e2397c54715d91cb621484c88e57178c2944727802a079a322c5cf0c891c8e13486d08e43176c2db4713861635d237ec10b0ca51b9619083fa8db3064c06746c786460fea22fc10b08bd1b162a087148d8311dc4ed41b9832606e235fc47d08fe24ca35cc4790bd518f606d863c830717fc0c143e3883a0f8a35ac575044900de07b8036807300e457946b386c61e7a355c7810fb11a9e12186a68293035c0a4468f805e1ae209bc3ff026d13fe25984fe8cef09146aa466b8aea1b7a32ec4af0db1192e299864a8c6f034c35944458ae21112314c61f0f91010e021872e89fb187c6bc43338b62126a16cc15b09420a562e582a0843301fc04082de842f1bac10b8219052a0b640da84fc84330a5410b808300fa08642ba862907aa0c343d6421984320a5410b808300fa0ccc31b83d5061a1cb210cc2950eea15d42b8807d01021c8c10c87728c9f171414d46378c521ce42b8873a8c5315e42ba87d289fb01f404087c70aea15c439982190f850a562fc80830102)) (q (ReplayFast.packedGroup 6 0x136c6ff43ed8a9617c2197c62509160cba1eac30b13a90c86186830b13950bee26d8058807b06ac01bc2fb006e0c8401e833114310c8601e803705f62d5c44b403d85f600dc01e88b2838f2d2c2d2820f038d0bee17d803d06420cc401e88ae8687110426d84208643120c50f42fb8642120419082fb08e200f41a1879911f50d0e218894885f70c8401e84c505f6266c3ef890485f700f419084c509b60bec0eb8343119d0bee01e815b095a0c841f68d5913021d8c3b083d50b960bec25244c59222255c2ef844109b616dc13383d4890311fc39c4321807a120419044838a7e2d6a240c4790e710f560ad83d4864323dc4a181d71ab2262a16cc30d0616273201ec2d9007a00dc45442d9807a0b644a589930fbe23f216ccbbd007a136c16c8481064222f447c88cd08861082190c03d0902120c24686c5064224aa241c6290a622bec18d891c890324f447887df130911f60448df485f712b40ad82a7076e0bec5d34465861a11c46b94431896e11c4262442184d237fa1a1c2690bbe384a184c1d70c950bee08a809f03090a560ad829507d100f65de8037007a0bec18488710cb620ba184c309068620942a0842909c6168a1a1c251064210a42a085a88643075c6ac884e86130d0c18442fb85f6247c49688bf0852120217dc2fb084210c419088ba88630c6c210c54110790c2646c830911a50d0e0eb827b0b6609a427d854112bd0c8646088b90e2a22fa18dc2510cfa0ac42fe84fc8613234436288d685f7245c490891f0d8a24620e3c4db0ac100f601e803705f612340e3815b028618a4298877505620c246ed88a486130b246ed88d515f626fa17dc2fb0286056c6ed884285f700f40e3c3090a960f540e380c1018610820e3c61f038e108415f81e8838f09dc13a8bb505f60c6c19081c685f710b406485c90b9612cc1f9809f174e0d0c17d44218b3228aa113c42d086105160348226807b119401e8145006e220444684210d821322232c03d08ca25044c488f488cb00f423e8465060e108438785310c5211bc264447d828a00f4493830915fa2372232c93512f61f7c47442eb87520f4201ec145006e173c30f82a705d600f450589f7060a11f408d8465145100f617585cf0c3e0a9c0b3828b007a2204232847d0906281201ec443007a2e4c446403d925a273c3c2878312e60ea4134827d007a28ac2d588ca85d7173c30f82a705d614f423288a48a7b14f423e85648afb14c43144565861635ca29ec3d7061a1c3c298862908de35ca232c4ad0ea50bae1758b0716be25dc47287df12610bae175844307ae0c341d48d47023613041e843d791b625ac3ef892485d711f4185811a828b2ef42e7861f006e0a9c24686290a62152c2be860b095a051445282eb127623bc57d8a1485d7210c3ab86bf114105163148531028a226c39b82eb11e614f43ab42eb926a22ec232893e828b18a429882eb07ae223c21285a9028a240412889c4828b0c340a284f909b2240a1ebc93712a22304186842507ad0bae221861f0c5214c42b287570ebe0bac0f4475f8d7e259c39189c28eaf209c57d888c8acb20fc41d86bf0aca22fa3a9c57d0c151d461868d728e8f09a42238dfe8e6f26f448c8afb11a51afe186870e8d2f15343144565884a12061288b41058e15fc15884fc83a309444364037806e2ef401b830903a200dc30f8b6b0a9a12044348425099211c423b89b08903074401b861f16d615342a385310902159408684250b52094441446678e8e09f232dc2510f7918ce02781848b5b10945c84565904e094469e85a5085216044e8453d875213742af84e38afe28aa240c8750902109469e8832890323ac5d089d288cb10942c08b4088ab099c3dd444f87521b5a1e9c2510b490cce012802908a9074601b8bbd006e0744184c67b060304f431442ff85621dd20e8c61f16d614c42a68547115a222c0e885a90b4a108c2c089ee83ab09445b341d1905a0944437414f884a1322088c425098d04362128471099104261828d74806f0b6401b810912920cc449d4109806e04244a18111127225342218b9d12ad04260888037021204340a781d108fe35045db41d188fe0c220a7cb9b126904364a0847f1a82243a084c331127900de088803707a6229c2278443021204340a788910752351c26083d108ae2ec20a7c44f021204342218167051628243e787cb11fe351c4ca8d5904d207540e8827d08ca0bfa086c4711459042622784430236116c0828109021a22dc199814f173623b20a7c44305fa138c1538167051614f436885651a860c046a3814300fe12ec1ea814f0b8a199c24085490eae1b4c2fc86050c2a18640c285950b2e0b0410544818fae12022b2ca0f09ca15245c4453d88862e7a271c26704d20f545c589808667110c0b3828b14121f3c3e588ff144e0c046a38143031a0f540a7826704f60ccc333444f943e28945cd8a0287a70f4c2278b571125113e1988a1287a7044401b833107a51136272850e87ab0a9c15043318bae0cc21e9c3d311122e6c44d403d9ab200f4134805909c60bfa1e9c34f02ce13cc14587a70f4623c450e8a010752261413485d904fa09ec0ea81d105fe16c4226844f0aca18ac1098697062e0f5217fcd470b6e350c0c684e101ee18ca01bc111006e1afc17f89391266250c4b2894885ff00dc08886bf05fe) (q (ReplayFast.packedGroup 6 0xbb408e473f8aea08b2132c36304c91c1e07887068e3f18542e085668e2f0e0c5f44707848a370a381c37501b6100c45f46ff870219ca0cec3951be504860ce812089a703b426946fb8492106c2cc46f39b1601ba376c08104761942373cd69017a01e20fcc1f900f11b761ec88f8823b0df408e46cf8d9e2c941ae8d128d9f0d441ab8b388d031a045dd46cb8d962f141e68b448d970f3c1e48b428c5f28ec1f08a3e82f7174470d404b82f6012a2f5c055065916ae0698aea8097012c08b43e1809e17441f0454380a6045a1f0c2ef07c1143e2e7850f112a11d4457450f8b9e11c423c889c892b225c23a88b28813106c4c7432787be1e7a180c5cf05122af2167c04f126909e624585f084c70bdc1e082790b9905f60e784ea81fb20ec411887081830d1c32940bf86ba0d44593401f81d2012403c401786022d1c00f8017018202d44be80bf0efe0984383826d078e00f407e83010a7214c413184e5092a05f2131c7ab0eba21d436e417d87520f1c011800f0bca14ac3a7857f0abe16ac2d985eb04f611bc0e7850d0a1e17e430282fd064e0de435784d50e1503f638f873f04a21b3a05fc017003e25f406080b50de6097c05f82010dcd02fe38383a9011235142ce8c96803f005c180800f004214c42a185390dfe07842bb80fd0f3a0c7c3c44017802e1bec2bc826d0e0e030405a808504c618bc114875b0da60ab417e86ff0e2e0ea41e8800f003e045c04485a10e061b2c376810b175d005e37d85790a6218bc0be86d309ca030c06080bf002e02d41bd84090e8505f62bc8085055208a416786d309ca174406080bf003e003c0108d9b0e860dfc090817c8e871794296417d828205f408b42cf8552021c167828c8d9f022404287490e861b3c1d4809116e51bee4bd86fa92fb09b438b47078e0e2d441808b1f0f5311d423c87a892f7150c180462f8c5e0c024bbc4b1046925b62bd8d4a8e3b14c41b18b5286031c744b68531060125b6298867a8eff0ae44b642c38aee2be418f877e811b030405f808d058525b6043896c92df021c152829e92db0a8c14f491d8bca13b448e434d8aee0d3213cc029004e09e24b3c5770a150ece1d9849e82bf139c01382770d6a02bc6b7841902be0f02136c089015d029e15284eb0456038c053410784da041c13e49578ba2255a4b2ca4712ce2b7a31bcddf0c6d250e4b2894292830d741b4894115a5259e1ae8ad2929f14fc29c894e92cb0c3449c496381b6036455549619c0e14aa0f9c1bd03e5257e59688a892af086c0f149518b6609ea4a6c8290ba22c2a4a5c5d10b9e15624a0cac900aa24d249fc1bd03e308cc0f843e187c20cb206fc3a10746037c1f381ea8f77036c3dd493d9032042c50f49378092365a49ac5d11b2d037e07280df07450a0e63e8bf70506336a46ac58111aa1b5a498c4ed0b1615a23e4c2b30f920b1a490c2b3058d233612688cc8caf15fc32b491f8afe168a48ec58b0a5124662bc850c8a27162c515449d893a0a8207ec5770a2503ee07d80fd0941243e069806e921b188c3c58618860f0c1c27c490b81de1352484c53f0e1d240648088b30a6622d2481c8b316322132480c53f0a7222c2204c409019d000e28d800291fb0de46e848fb85d2101c1a048f988222e5247ac26f052523ce02381e703c215e428540eb81d60e6421d8043086610441fc48ef89ca151c28646df882e0bd44c745898ae21b7a207c40f0b1107d61dd81f491d712a425047c78f8e127a474c249132d23962fc872e91b3171c25048d78ae6191246ac3c90b45234e29383a0919b136c3e584fa919701543af48c985fe0b22463c51d0a3233a2002c233000923160c9808701de368a460c19302c122fe02d8d84917b021411186e68cb300c432c42d585aa0b3430548bb85621862456c0d900dd229627686b4911f170c1f448898bc21c6435c870890eb042c577483384d60a4a413c55b0b311f5e1ab8d148f9f31cc2358c7a8f9b09ac2db40ab96021474588405f8066017c05547cb839e08923dec2a505351ece51086b58aea15a204bc0970f6611c43e6429581460a52275c2a50d6900e606a803883d3187c0f443f58af213aa12dc0e504b50fce1fa860507e51eee1b4803500dd1e9e59a82ca8f47096412b80ce83d3178430a824b03d11e3e2f285970c2d1e3608586868f170af415d80ce859f0b3c14f477f810a02241fc44a5810e022425247578d562c943ab8b3e8efb110c22e44eb89d60774286477382b2044c0c24771841e0b1a02bc11500ad1d7e044875e8ec709142b4476180aa142a104c02504111d7e177802a8d8b1b1446142f785ee0f020fdc24703f51d5e1aa8b2a8ea70a240a04737888e110450b4715806201ba37cc26b14d91b1648a820112ad1b061ad83751621006e00d86f88bfb06140cf81648a7b028c5b844c589621dca241c48d0be112060d38770852b12cc065401d855a0a5427385750ad215b420c84810782007404482ad098a120a240c48109ce15d42b48501048a374a27ec24b0341131604c80ed0451120e2c980cf0582120a240c4fd0a7a139c2ba856d0ad2106424082ad01120f0400e84c48acb111c24d453d8ba215d42598d6c89fb0ab414a44c58b260ae4067848382aa0a7a240c2ad013209641144069801a00740318069065a0e7223ec41908f90f5618683d48863) (ReplayFast.packedGroup 6 0xc84289826313390c8619081530e32054c37a86e9061a1ccc4f389fd088611d422c41db83b6144c43c887b03b62204186874b05f1098e4d08263133d076e0ed83218ab224746a9897e84c70c3439989a283b7054c38c815303b61bd42a78153064a1ba41868c3505f20c342c381470e66098a17cc73313cd098e40584b1086627bc2128d1483b7076c19085e1176a0f0417c85cf04c50c860ed8d53064227544e489cf0a7e179c2ea845d13a10c860ed8d53064211762ac891c8643076c38081530dea0e9c384830d0d5e1ccc4f78621023611bc3df41db92fe124c19089cb1392076c392432192fe187c190870112fe117443d874b861a1c922bec11b08de15f40f64725803211bc08d445d8bc225fc471845d136a13c4197846f0b5a27b2390c2870aa619ea22ec3e506350c862e785750ada182c26b82ad0642272c4ce89c9139e2744492844304d62862190c72113ca275c190844108b91c86392874b133e2774493826b088e1c823a5c443061a1176399892f1016042c22e47259342276c4fa892d088609ac390449392fe054c38c897f064a1c040a9854f09261c222c3c30d0b0e269a38cc9d516922742384c6e913b51c064f289d713ce0c84399449389261bd64f08b4913b91bc61e4891e8ddf0c3439946e982a627e44fa85d50dd1124e1868d1b1a22124c61a46e993f2179e23a85e68bdf11bc30f85e10be2144c2a9458b854e1d6227ac9ed12e21f7c47043d593c20f544fc406d801a01b2148c00d16a22a74331427184a2209207cc58b1149032615f85930c2d031e2c58724818b15d430540b78bca22c430a82b10afe0a442d98560803715dc6af40198aa618a2006c0b7001a0a1c00c800d016e189c00d80c5111209c2062c0b7050e003205bc00d03521c6400681b50e021c2407c86f0812f15fc3b2406989220f02032c2b30ee234ea031c5811095003600d8063001a04f40d588890512003406480c7018a02dc2e786290a9615342f78a2b0eaa16642f4843900d1018e37780f915de1ba2025c4f508b1003638087d7001a1d2c5ab87090033006c2448018801b006c3eb800d00961c245ab8718809704142448ba880330194479400d8dea1f5c00d895f069e019403180190282003402581670356025c58b8b7f0f4e1a3a4afc4890ca61c22479c1ab00191f5e00d848d17bd18ce2c085a280a7014c31940bf817e2cec3eb8d2687c70ac44de40bf87c602fc59748f1863e259a3c4c47908ea23c23c0c95f10890b7e0a382de8dcf2cc43c08a308db3021c36c450386522af206ec50316fa03745b7450381aa035c65c437f8dce004c1bf43298a0614fc194450383ca221a1bfcd9b019a35a2023c1c3008e0dfc3c4439384a21f721bfc1fd06fe07f4023839288a7114c228802a86ff0dfc0e1804703ce13944794393838636521bfc1fd03862bac0e18d9b04920dfc1c985030bca14a257cc83504a221da575c04703cd10ee0c380cd0875169e21285a6953b188421a871f09a928fe1f785430a2128b63d584190d6928a602681e682fb09340be4a27854a361a512c07f1ac900161ae800494430ae450ec2a305351e263c480788ca302041188650887703c421d4a1b8b8a17242954797814615ec3cb4537855a1fba183c53709b20c1a3dfc7bf07a128662ed8272942f11b418f8556942b0e9c0b1c58b02c503ae0e580ea9427039c70c479d8a921e72508c1970ea9088e0428222801b003400c806314211ac602a86b09423045c0a0428181a60a02507c2b30591236615988f4847f182430388d90a2108ee11f823b18cd282e1e585aa92ff13b44bf471f81de1c7a4e6c5e9139902fe1ad80be8f8f12a43e3433d880e0cf237dc5270df507e607481f8876712a41d9490f805e243a1fdc62107f50d162b88344940f03640c546cf8ce637441fb41eb81c207aa2e3c5c70d9e0d841ac83531645171e2e38a0706da0d945944a079a120dcc59045c78b8e342a004c00919c528162578577085e0c7c1f84a01848e07fa2c3c4751ae5093e12785870b49273601b89c58af61cf24e1c5c3172d26fe2798550937b188c30c49978bc61cac3a78e1f0f39264e2a583aa931312bc11a4499828e12624c3c2bf053d26162bd81ac867f174419f49358aae259a38fc4150425171e49a8d22886f242c21b84d482d7042c0b543b7895615dc1db831d07f115be2b786050bf61c7a2b7c49f0b8e15ba4c1c5910ec925fe2c5856e8bd315cc39e45d98bb217a24a8c2b10c391d0e2b88742911b254427d41f58d42171c0fa43fb8bca165430a41db83b60fec4464025804a00a45d6834d06550fee54e81db060a22020edc1db15390fce1fd84ab078a0fca458c5e50c311d565d18618862f13dc0398755062d196607b865880a3014402681848e83142c1a284e90f2d15062b6822b08321d021f2c3e50a6614ec44043e591061504458415387ca054a4bec575054a08aa3edc4250b45019e044806704921f6a0bfc17f16ea2d641078b6c92f710bc6af49358d9e0da459548f98af610da45fc5790a21208e23a87508f5715d42b646a187760ce229ec57b0a79084e12586a082ff05fc64c821318a505fe10a82111899054e0bf81528f1302ec6cd477f9b9208aa3aec51504810516122814483e707cc379c0330de51d26200835119e11d0e2738510833b03bc20a819c823b))))) (q (q (q (ReplayFast.packedGroup 6 0x127a249c3311081120629c8898887f11d421f447f88ea204a22ec7d90451114e5098140887f11e444a443d844a28a411444378366084a148c4a905210d1e31083468863165c2ca804a884f1104202c10b08b50f9615287b287c716342c7804a87af03843ec4347868e185203ac0750c350f5631182d30c310236046829287a317841a38a2a84430ab4110426184c2090c1e0c2450c390eee7128224801b003436c434d801a114a1a3c00d15390d0e006871e804b0034012433b801a3692188c00d11950c3e00687068427003410942f9801a0cea16cc00d12190af60068a2e856b00343d14293801a1e2a131c00d1189094e0068480844f00343af420b801a089a0ebc00d174d06de006834c8343003434240cf801a1a9a060c00d0415023e00681a080970034067402b801a00aa00cc87b00321f9441e810b15de213a00cc2530b9e006430f81ab139a220406083d70ea2075c27a804b0fbe023a060c881018206da0ebc471125506de4278885068620f2060c2530b9e006430f81ab139a22042ba858b01f2154c314846f07ca21e418681d70236278a036c06d0d6902de4c285e90079023e23288da809725ac2328970803321ec00c804b016e098c0478293095606dc42f85e10c3e0ad45ef867b08de14c4060887f05b20af42208653061e042c57d880c85b3260c5b08573077612ac5cc843c857b1fc437e88b88183012c00c80b704c6023c14980c113d90ad6025828704c50a4e0d48262811f2d4404742638526217c13187ff0f1a245a131c04b056a02dc42f804b04c60a4c15e861f0ca60b64085831085b3283c48342bd92561e3440342938096187c05b885f05260af42e7896d11a22dec48b42bd809602dc30f85cf12da0ad63ba82b10cfa2092149c61f0b9e25b44da865b11c5098e0258019016e1784255848b052102de05b887a8407109423884c2816f098c05b804b0bc2217c278846f0ea2080c4b584410bbe16dc13984db13a2144c4e94263816e012c13189cf13da1094515857f050e19ec29885a284c702dc0e3804a83eb02b425141c78bc20cba05bc87b1102006402580b7145615fc3ba82b1038e11bc2f786290a62168c0fa8425059226ba0fac2d90e1e27c20e3c019009602dc0e389af029e26ca0e3c8c9009502de30f848b0525012e42f8019016e098c15e81f5036a25e4137862313c212ac15a82f911ce1dbc22085df04e6012c4fe81c7018e27fa17cc57b1ad90ad625585bd0b72101424f8765056a27fa0fac9b912f212ac13788d9028612840fa843f086227fa15ac57f05690af643d84750e7202da15ac3a70db50a4e254829284c7098c43d4293852210dc2e187c684c702dc131829313aa11944f942938ede1ce2131c0b70526006425489d507aa1ccc4fe85e504c60a42149c53f0bb2208c4b540b7816e276a0dbc57b0ef5023e00684ab0bc21dd40db82bd121a2ed404781af0159075e27187da8033006415a85cf0c3e17840eb829313ae267c4ed8927050e0cbc33d89d9088e12dc2988499100625b417c88dd15f6277a17cc2ab0966235a149c1d7056a0a4c42f82f913ca24a45bd88de85f3178419784f108de0d1c0d4828705f10c3e483826f061d0d1e3cc89ec861f22e40e3884a85f31784197867b0a62110c18782f90a261c82187c3c10fed0be6137861f05f21fc40e3880c8527075c15a861f0b9e00644b6830f05260d1c30f85cf12da15ec154898908860f043fa8807096e125c3fb8421074e135c26d833910190a4e2f089e5125a2024135814707c60a4a1e0c2f9093212dc4b8430f8b9e187c4b687fb12262d34134895883af21ec15a801903ae217c187887d0a6218a4237811b09ee370441e430f8b9e187c187896d136a238c4b98321856619f20ebc2b50032217c19083c107a2234448b81d711190f4618d8824878326d418d88e28643173c30f896d06420d1e494878d10090be60a382f88643187c18881470eea0ac441982c9122d0c462e7896d0fc90c3e1a3892d15de25ca17cc2ff11e90ad643d82538652094c44341c789b6071c53685b70afe1b0a115c04f097908862bd80a30455081646685a4816f0ca44fc80b70bd9080e1358924829b15fc36d414b87521b6a05bc47513f1006643c887d016e088400c83a909c61b6a00cc019110902de00c822110be276c4fb89e50752110c3c287830c3e350c6a381470296053436b8809145627d42bf80b70782157c102820313da138435784b9056a169c18780d50d45088611089d506622722129c5d70bcd088600c82f913ae267c3bc89df0eee276c4f083a90dae27742f282211362025c36d42218a7e0ea448482210db60c0c1888205040615fc2c182530642350c2da895105250c860a5814d0d45094e21382530b510be600c82f90642117418683d113d624244f443d180320be4190845d061a11fc37383a90db6166c1e8447f861a1c3c442445d93ee27e44f284431a86051c40483c113da11fc0a743c1801a1e1c2f2876b07f613f421a4321934a26844d3853f0d7d0be617c830d0e6627ec48489fc85f327944fb844f13e9076e26e8b36803321e443d83210a26006418681db05f1098e237875083b70c84289872100320c3413181db0642144c0a183c10afa26da1e0c30d0e6623644ba401983b60c84289814313ca0064237811b043a28ac1f286f084c7) (ReplayFast.packedGroup 6 0x64c01184e70ba22ccc00e86a10bfa040408185cd0c1a19aa011c1a9014612cc1568579033e008c36384ff16e21bd418e80ab030a08840ee81df02ae05940668dd30a0102ae2bc802309fe0c7425986f50226082a011c6cb004606ac05184b3055a04cc0558131030a12cc16180a30af2088407581cb03be056423c4133835612cc16181a901460ab409981850442077c0ac85d7063e10ec28040ab804602ac0d584b30586028c15681b7022606140ac80ff0bae050418f848e815706ac25982c30046088405184b3055a14240ef87730bad008e0d3819f035606a405184b302ce15e4106802309260c7427483b7052a22fc6b884110cd210cc25c834f0eb614047038e11051215f445a853901561a3c5bc851d16b914e658e868f17090ace2be89c713360acc4d644b98a9a1cec29c82208417077c110416582ca0edc2c1409f8af6082c04f84b889f3240427c447d8d02126a1fac83d109e21ec43a87e487af189426a84af0c521aec258877517be04e416882b103d212a4304860517be1b9c0d9813307ea171c00c833d08fa0f5c28884d7107a21f43a3884e87eb18a45ef867705fa07ac1928509045a1b3c16483f487af0f5c16489af122e26c42ea87fe8dd3148c474469f8dd21fe22eac10b0ba9140e2ac850288f711ec4a9469b89de230a332c1e312062a022f9c2ab0ba2188c33244818bc617ca053c57909ce00743a184810d42029a2f4c4e50a8e178c5c38d81019a09246b4872a89c7073c298846c8817138c43841df83be07740154393872617a2001ccd9161a33546598c6f19b6102c0014649879e0d44324869b0d3e0b943a483150a2a26fa37ac08501120fda378c2a50c460ae43274335866a0a42102c5810409107e2d1841f0abd1ba6085898a8d7714841a5465181aa1942001c0d90466000a1ffc3ff07921aea199c6a5026d071619981c48dcf065c3ba46e5918223aa36cc0cd1bf50cae008832a8d9f219c08f88248be7151c2f944e384a220ba17cc2f914550fd66ba886a836f0fd401581df036d1176271845c8d97173c30f896c809b013405244998a761262332c4b30cc9089e11383f68d87042c44e44ef91ee042c3f944a588b216c427c443389de10ca20fc41d074e107a1dcc3b9052911ee299895487f30c9405f43e58ce61b3c1fc43b588ea11ea1d9c4af094a0ecc025409f8966027c37243399bbe243a0b2c79502c90af6521868f14ad066e01487268143195c1f2409b8ae60a944be80a101360ce404281d7057a066c0d08657076a15aa35fc267039e1afa360c4d90bb91afe3de84eb95e613aa2b7c3bd0add00162008004862f0dbc18b416182c21e92359c55915791aae29f882e869b089c1a64057813a015a353c4410f9911ee23d887a8c6f068c0d8833c89030a9424042818c6e0a02053c0a7009e25f20e8c1d110551a8e1c8848e8d0b0e9c2bf844482ff005c042817e86bf148c469421f8742087a0bfc17f11790cf61368656843f00641af821f06d60062048c7ef1122024441a400b85d2002c19e46578b2616440254561840229b432b85608153013405442bb8c460aec3c74681874e02ba32dc7a1144518b650b874283db0c340f6443f887e22bc238889c8bdf12a4310813d09a917a640c8471102909be13782728bcf287c1868a088baf12cc3cb458d8e6a0fe21b8c7b70b1a2bb2003c0070c350be60f48598847f0dc400c40878c0e08fc288808705f116f624483468b2f106430a419b8536066c15044ef8f360fe2102c53304090ce627783388b1b1ea43db84710fa10ce61dc833886e3153c261436b8b7a165c1bb836b06e22c8a1afc7570d560d7c2c645d58d961a045dc45bd8b2e16f41b68365167516f659383731a290cae013832a8b6f10a4211888a8b2f165c2db836706d22cfa2dbcb3906de34ca2dac41b0ec9146e2da8b008a3316dc28c851b19d516de639851718fd16d6639835d18ed165e68c8d1306ea2c92270c325001102fe27080be8b1b1aac3ea44c38986165a004c0090b1a1e4458a45a78b4e2c541ac8b108b4f0d845604597963633dc1ae8ce88b1f0d2c51543ab8a8e0eaa2c6c71106a22c3a2c3cceb18fe146c67d4161804e05822c1c159005515f610d8b5a8a8315dc244875b063e2814217897b0dbe18b41ce453d888e177229cc50909fd12e627f82270a7912662148632811b0ae404640b7896602da012c021004911361a7844c836f06dc249c4e9093112062a08568862f00cc18b42798c4a09e223fc547132d000e1b1800288f315dc3a0402580260092226c3751281029e2ba80a6857b2ecc15e439388f211fa0d0c2c1057e0682198ca110869086e10d833110a1086e2c381ab072502a610d80a88727124c1c984810a721fb443a88588727160c272857d0a6212e46ac81cf089a246417e81b50b1a1f043f1839305951636414811f10d512e62c185310fc212e442845838a7e225c3f5887510ad15f658f85830afa161e21f8d408afb1f842be885089732d8c25c87c08b0711e4422457d82161f12289ce0f11f507262e585c50392286a27ec47515e113d62218d4689e31e7c36e83a088bb117411244e381c208a2270c71d0d662c841b38b2889871b0458a836319c512f62e88577131112e60e782fd089912ae156833e8813102430a4499863a259a24bc4e50e9e0bb45c3434d869a)) (q (ReplayFast.packedGroup 6 0x4062a38100826f12bc4c240ad82c202b2099c021001e2bfc0f041238ec2143208ec69f1221040e443884d113a169c22f40ff9206316207bc94f08f5038606c866100660bca06bc5790e5e23bc23f80551bd5030605980e101821b8c05240b3814a03dc3c080fd01ae09440608829103e16bc08581ab016503de07e80d704a2029425f8789163d0386144840b03c6097462780d7859603f2060c0a50a7e21c420582ca814b097457c81e312060a246274095811e0186331824b086901761358728807f03844638586806302ec1228960801b31ec0068c71018201741bc80950289003602e834f02462e940708b010062003431d8072801b048c5d2809518f2115c0708b01001a31d417380c100ba00c41a7815918ee0e0c63e8317188201843368d8906260f1c1e68b5d0fb2059c0b9803f0ce9025602e8123174a038458080310182003463a808300c20e041c3837b18ee31f463887bb0396005c31c86a5026e166c63f841b042631ec63784bb01fd017602e80f718ee040c06b8c7101c22c04030836d1be631e202ec0f718ee03040818d69002a048c5d280e116020184543805d0e2a243c06c8b5d18d6025412d895b014901760068c7500ba035c63882e702462e940708b01006218ec336831509e6006202ec0f718ee0304030805c81ef003463a80d718e2038407b8b008207035c63880e1160203040068c75082631dc07bcc7b0f76072c31c84b70665035e0708b0101820bb447e8d69170231dc06683fd18fe31ec07b8c7906e6130406b859f0352374c63540f781820bb46b48b811afa04b40608c7b11fa31dc1fe851517ba038458080db18fe003463a808318ce1b5411e86550d32103a070c13b0319035e0068c7502462e9401880db039601bc63886430d2a10ac1e383cb03d62d72060c0c1025a0652060c7cf17b902a610d88b2812b0fac47c84de80bb104c705403f81ee3082006c0a900c200fc5ae800d08220f7c105400d820631c4044806118ee0174580805b01b61eec31c809518e6105c060804b001a065c63d8c2118de100c11d8a2481a312441e240c1815231dc02e809518e619cc1c3812d17ba040c6388b010f7636e463b8b0101b6016c0688c6f031e03043768c6681a331f463b824b01c1025606880a880bb04ec054403f820602a409d803f069e19cc366403f824602a40818ba500ba30840b4813b160231c401f8095078e052202ec0a9025a2f7463d805d023a1bfc054405d815204b45ee8c7b0322048c5d2805d00fa040c638803f00c231dc06b846b080631cc20b8673001a0d3c1c4822f1b3a06da081c2110153063463d816516ba31e41d38133033e31dc0548102833f2c0406d813282cb0e9c0c6816518f5063663c812903190656639819f18f1059658080d3026502a663c8123174a0f7c193867306f20e0c1c28c7118fa0d14580845701b231ac0548c4109ee225a099cc7918ea02240918ba5160200c4030813318ee0dcc260840300de18e432186ad0d2a119c2158bdd078e06e40d38c7108c631cc3cf81650dbe156c1d285150a42065463f804b045e103a0dccc75082e040a0d3cc79026605143398102828b31e463b846717ba06540818145034d04ce63c8b0100c210440ee843902462e940188061150e0f1c1ef83db07b20f745ae8c7106da02540b38169184206e4142813318d5077620e8c7902462e945808031097e07741e3842f07be0f645ae8c7106da115c03785ab0c7618fc0da866d0d0626c418c848504a214fc2d441dd882231e4044806108ce2f742318c730f3e354c17a86df09da06640ee81a507c508461088c7301a331ec23580d084230dec339414982462e9461081691602034c0308c710292196463b8c790822082e267843883bb23ac4c787170b8614aa0a2c01700c216842cd8c6b028a31fa0e5c7bb1bda0ffa04ac90f01a602520c6c18d17b906de0398b00834f0df463e4123826a31ec63c812308ce2f720cfc46318f506362338c7a82cb1eec321869507fe19cc63a41598f760f2417387930c7504762358c728207118c63940ff84761c0a070c59b18fd03460968bdc8183100c63d406180c203bc63b8425017202ec05e80c116ba03b46358103017202ec05e80c116ba039c58081590b5502d61c8855280c331ec05a8c7301c22d74073806102ca31d2030c0e7160200bc0778c770806056431e80ed18d6039c58080ef18ee100c0ac80bd078e0f3c6388c6705de0f0c2ad806101a219fa030c2110462018410386610376310418880d10ca206340c88c2101fe2f72068cdb9121d02d605a80d101da31aa068c23118cd02d605a80e116b902d60778c7718f6100c0ac80d1017a01f405a8bdd00ba064432686a908560f3c638846703de31e205ac0ef18ee31ec2018159017a02ec05a80e709a62c04635802f0c7a0f3c638859f0b4231fc08e8c7c82cb2c0401780ef18ee100c0ac83cb0c7905660778c77017a0d3c0ac8c7906ca0d646388bcb18e505660778c77017a05640b28c7d06ce067a0b2c159069e1aec0ac80bd18fe05940cfc1ef18e105960778c7706d22c04074859f18d5056607780e70a3504ce2d581038422319a080c5e30be103ae257841e80170184041800a81570a9429b893313c21e344d34023867a166200ec023003a044c055826d041502ae18e83b8803b0ab425980a3030a) (q (ReplayFast.packedGroup 6 0x15f4013816d02ba06c448080ff041a009c0b6815d0362240404182b90d1228040f0857d116a188c1628abd028a2244459864b039e1cfc0c08119060e05fa041c1e10c460b8404183d483c315f415480ff83c603fa0d8c16d004e15420aec2d10c46186c16b82d1034606c40ae865682db17845cb86e7145605b40d88656804f06c431b81b503d611141368623004e186c14983bd03c107ae0da862303d615bc046861a83d715c42e886230c360b540f0c1a909690776178858c83af096416c41d18bb61a9a0cfc61f033d01ee143867a80bf01ec02f41cd80f618aa0dcc07b0c61051e0a3847c82cb07f40b241b7884a2d042bf8588834f1f4c03f4195890217e4477403f834e22840e3861f032a0d3c24581010b1e06e40e888a3066e06dc01f41b990a6210c30f80870fce21d444941b788e6224a0d3c8930e2606520d0c26b0ac1067e2f08482832b06540ccc57d114d065e152864e832b232400d886d032312340b0417f801a32f41198cbd1636036412a8da91b1d04ce099817e831f376c0a1829d10c906362f0885d109a1fbc43a889c82f3178421f40dd81ba21120bac6c31099047608e8174810706d404141778afa2172041c5e1010605be42e884d113a21d40d487ee81071ae442a88450d722254577810b03521fa2040c2fd0ef901fe212874308da0bf429886af0d0a168a03ecb4d0d7e2d8a03dc57d051e1b2438d816f00f6063c382407b80f60a9c2e7818c80f701ec03e8bb50eea28ac5d5821280fb01fc0418081184e01f430f85cf02ee05e40c8407d810601f40408b68831b187c0c641939ade09dc14f82c100d9064610b860a82df05bc0e3871a82df05bc0c8871b03261d145de82190ed1064e0418d38832305bc03f80830aca1ee20c7c44700fe020c24d416f831e1d340b782190ed905be4e1816f07d21b820b7c74d00fe01f40b787b4831f1bac0c786c900fe01f45de821902de1d9a0c7c5cf0c460aac0c6c2170eb105060a0884482930524422418983ae35ba0bac27d04d621920b9caf9058e21da0b8ca610c1500ee324803a82d7070c5144165848208920b0c28717bd05765d9828c82b310a400d40cf819e18620a0c68710c504c629f88b4821f06843de40098012006a081c54d0cf503ee2c7800881bb370443140d78afa233a05fc8bb058d02b62f183ec81570ab40624095858e370412687ca810f12c42554075890e1a5a00dc01907ea0254055887f10f611c41fa801b096612b443c85ad10f9006e16280870c3e01d442f83f50956006c490884e815701d442f83f5010e189425885e1003212ac412832f109e0c8443340958352219a03ac84f003220f404380751106025444284dd0bbe09a4709887a812b021c2e783f50c3e02dc43c8019054e15c42c584c510fa21fc43d84b70405021e443821b076a17b203ac5470bc601d447785f90be211bc2bb887904f2053c43f40758a8e17a424980d71a99019e13a843c80c30814425403f84ba3322013c5d10e19006e13888668007000c1fd862111622d4421b876a8023291c003cad306ae2b22001cb510c4212a4001800702e223ac25185c30b2e0252003c4a9000603ec0da8621000e0cc42e186e4800f000c00384a901f604c45a8862102ba00442e185c1093e23ac36f801b09aa242c13182bf0c36195c32786dd0c0e1af451f8551043d006e09a80028023000c09a8290800f12a45a8848b07a1000e00181b516a2188425480070eea10d430d85c30afe127c47583a70332064c0d9865700ce0044480857d116a006c2a882828037216c0c4855e80231dd414440078366000c5a886210952001c10983430c26106c26a85bd091617bc09d823e800f065c0018007019a091c15f86630b8623ac0cc84a9093e1b7c2e08a2b000606d431081ab1182009c00881390276135406086b50afa0f0c45a842f0a9e00fa008c011099e1d4a008c62109aa122400c854f065602fa003c4a90cc6170c24f86df14562d44310804b07660cec3e38489027600642a783f8800706d431084a9000603b4003833f054a1a2430d824501da06d431084a903560694008841900c1001e15b80068023128c24f81f50b8618641308297067d000e0da86210952000c19a84a3093e133c0a181930b8611443aa840902b615f42458489027a04ec05582fd02061fba001c1b516a2188425480031456198c30d86df0b8617040cb88eb033216242be81b30022006c03a804b04c60a5c3e385ef067e122404340ab80122784499816b101d021e45a8af903fe155c28c8cbc803706ac2be8621019a0afc4608027078612f415782890036133c0a040118356065c310813b09aa098c36e82bf118202b4008810f12cd000e20c800300c31664026c1b3034a0cf2001c419036a188425481e900c2164c12585c30b8a17042be86df11d60664001833f09561ef4460802707860a2400d84cf0dba10bc22988be80371354244813b0156155c2614003883201842e188eb033207a42c9857d0b821714124824b0c42000c1e18b95004e0054026801b0c9d01360d588c08037353404340038dbe06d425484bd0aee05d415787ad0a82006c00186dd1269000e31084a909aa17bc09d8002803701341158510800706d45a884a900360c8c1a681cd0a122be40018c6b17ca2c2406e87ae82932bbc4ca406d8cae01b20a2c2a90189) (ReplayFast.packedGroup 6 0x1c2e886030bfe078c0cd832d07ce08a2007c1cf000e17442e78aa3147200d40078abd0ab215441c1834f0a2a2ad400f800d115a18e46c986351531007e0038aa301b21ba455f8015881a0542007c5cf0ba2197c2e7821b0169001e02480210ba2173c2ac8021001e001c0fc8a46801f001c01085bb0b72003c0528b87148e00546ab400f803e001c00780210ba216e42e7834b0aaa2b4c52380430cde009418784151baa075c6f7401f800e008400d85d10b9e01ac2aa8153148e03a400f8079159200541a48ad306a62b8c09f8abc80d7029400380210ba216ec2dc85cf0a562bd40358329148d01ae0748079002a0dfa003c007004201ac4a585cf003623f407180d5017b133c247406b8042001c33986010bfe01ac05e83e480d7029401080070ce601ac00d85d10b9e0c941b5848f097e0ca456d8adf03962b2204dc55915bd001e010894b00d6026c010801b0ba2001c19283c7019a25941f3828114b103362e88021064a0f1c04d801b06ea0d8c56783e705022942003c06b019a001a071c37706da2b2206acac706de2b8a067c035006629d2008c011019b033457b8a3c819b0d541b18a3a817b0b3c1f8409b81360296010894a8137083402480858afa0352024c021006317442e78328804b006c30085d10bfe2b7c523835115920c9419580250092089a010c031001f003c010808503062ada025c4fd0cb500c62dc85f70062374c06680ce80630b6c018805f009628e202fc12907160e6c5338ab508d22aea025c1a905a60b6c1a786010ba216fc30185f70bfe012c539895703c6134450e83ef149e083446081710d1e05a4535404b836a0b6c018834f0c02180c2fb85cf0bfe143c55d86a3070e0e5409a812d15662ad455c817114ce0b9420080db01ea017c0a8875d001900c61a780310afa012c07480f101c60e8c1cf846f014a17442dd85b90c06173c2ff830101361dfc05cc52d1201029617e80e301e203a405e80b90ba2173c12c80e7120603545198a4b14ee29ec44e8901121e100428a86390d3a0d042248458809703ac2dc83d4806316ec2ff80310ec602946ea86d901da012a052c5ff006217442e780a512622402052c2db157900c62be80a5006216e42da4031814a03b401882570346012a07bc5cf0fdd00c62e885bb0b72173c6f78e0304be03540188900814b0d3c2e885cf0bfe1b6407580e901e2038c0d980f70f3e0bd41e383f305fa07bc05280fb041a291c2d58a5881f7173c2e880a50cbe227410687c1087e0af207bc6010bfe0fdc2e785d1014a083407b865f113a03ec0818a4115ae29541e687c10d1d040e2e78425115d03ee2e7889081ef291c56f8adb14162962075c6d91baa16e42fb804b0486091430b40e78ba22c1415a81e28137173c14485d103c6026a06ac5d10b9e199204ec5cf1201026e53980998afa240a03fc5f500fd01ee06a821504a901b60c8801b0bc2189c03d85310b0a2252031c275054101661538085013202740c9815702aa01b2026c845178e218a00cc57d0bc221342be801900b2018c026858880c7178442e81030032000c2f087370bca22d402c85d30b82018c32e81a5036603ea031c26900c61bbc5a681ab1035018e0848a0c80b300640da805880bb15f442640598afa017400c80030bc21cdc2f288b50c42174c2dc80591222254c4a4884b1246018c07b83d31186039c257857b035a026a073c14b127101662be88b501ce03ac02c899881d715f445a80e701d60426134827281d714cc001857d10b626444b4858107a6113c39988cf13020bf4075405d8bc201740848119109a006425e85e100061cdc2f288b50c421c8c4678087054a047208cc5e1116d042602e80190bc2040c310810910b6212c4828269010e2d3440e41098bc2006400187370bca22d42e9884d09ba01640018991089e260202ec5e1109a006400185e10bca22d42e0810910b626442c0844f130212f402e896907a614c429d88f112f101762f085f305461fe402e895c821309a42f085e5116a006400187370da222da081c5e101ff15f444e40ab896202aa07dc6570ce100662be8018810717042e2808281cf136426e8a30813709bc48a40198bc2006442640838f7a184c35a40198bc222bc04180190bc2179445a81790136039c22084050fde03fc43281d109ba03ea07fc5e1111e0a9c45384b701fe0a2457c825d197503fe14585e10b8a0ae40c740e7803215e404d80830bc2179445a81790b8203fc2ad844101cd03fe2f080fb90ba22dc0d3889081cf116417e85110a16073c2988d59133623544c0409b803217842f2809b0c5a073c05acd5910b9026e04180190bc2179445a81790136110420287ef006e17cc0b982b309ba177442e409b803200740c640838bc2227200cc0190bc222ca00cc5e110ba09a42f085e5116a13642e988af113a119422088910612192c3e686d1106a073c432809b116d0026004857d02dd00262f08b97010602d400481910eea0b4433d8161027628ac0ce80fb003100265158083004e0be420d877505a2040c05a867b02c204ec00440b58eea0b4433d816101060b342378391016a141432284cb00361cb44458109112902362db801a8013067400440838dce188c15d8a2b0eea1654166868905a2020c33d89930902039c077852109c20062041c04b15fe0232013c623018e)))) (q (q (ReplayFast.packedGroup 6 0x190434e868b11f601ec56b83e114a900462e88031004a078c010801f0a2a003c01a852300220054567403592ca0e7c00d4011802214542e885bb0b72173c2948559069e167c56a8041159500c6010801f001e14942938adf0b3e2ba2012c021003e003c012802d948e2904291859f14910096010801f001e00945678ad30a46167c56a40258042007c28a800f000e180c2ff80310a462b7c4b2801b073e00941168a8107c200cc456802d15b500c60108515001e17442dd85b90b9e14a42ac834f0062005401d8acb006a01063a486930c8622b201dc59f00410056003896315c200545624031800e180c2ff8025045a0f840188a7b15ae00cc28988ac8063167c5418add006622b4016ce0f1bed0086003800f003e2abc2928aa7155600b4526802114e2001c51b8033001e2aac553835d0036036c28a803107222a9409287488063003c0038aab146e2a9c1ae801b073a0f8455482e900e500b60038aaf1556008453885d10c06173c2ff808b01cd008600385d10b9e00940bd816b03c62a940168a4d041a00ea00fc007003e28dc0078aab06ea006c298859b1562149c1d1813d000e2a8c00fc5310a2a003c00f859d0b422b842938acf06c6006c1cf8021004b01540bd4021800e258c2e886030b9e17fc53d803303162b5c1f08a55045a08543558902803f003c2d08a40801f003c00f80bd0042009452180cd0061009605e801f0042003c0038025155a29c4552803989ee00c62e885cf0929009600f80310042003c008834f0ba2173c06c806f0c72364c01280391202145421f842f0afa22cc44e8891061a29d449f8a88807300c41a7800f0042004406c801f00de190434680bd016214541af859d15062b2c27b857d0a8900be2998130804b003c05e8a7d003e008456384f70ba2173c054402180620d3c05e801f001e0de4052806b004a290c010802f15b100860038aad14fa174430185ff05de0f841ec86dd00421cc41168a570afa0352017c031017a00945218007155a003c53e803306f22b4400f8a070a2a02c2012c025003e14c40188379017a037c0d5850e804b00e40278025001e007c01883790082012c0478a77149600bc024408f8bfe001c301822d0ba2129c1a785cf006622b431d86470092294410a8e2702ce150c2be869b14c501262e885cf0092281a025c00f003e001c2e885cf154e29c40198049031500e60278025001e007c0188379014a01ac1a780070ba2173c1e3842f085a0f9c0208039154e29c4019818b0a66012a01cc0b3006622b431c863b0d4a191c01c8a51140e101c17485150a2e0ebc4138a5a809f0094018834f001e001c02783c707b20f9c53c8aa9013a294a027c025001e007c0188379014a01ac1a780bd002e14c400385d10122039406f83e1009e2b3453c8aa9065a00cc45682e30c721a741328add082a023a048c025001e007c0188379014a01ac1a780d3001e15f42ff80070c0608b42e885cf0122240c52540918afa173c04840d58ab6173c07082150d36297a069c041000e059c0108a791552294c0388ddf1c4d008630086030042098c029406b8a6216ec2dc82490a5201aa047c08f087100960188379017a0092018c031003d02f600f85d10b9e02f419440cd946613dc51d40bd817a007c00b85b90bee0d0c30c40bd8702007c29885d10b7616e42e78529120102c6035801e814b007c29885d10b7616e42e780b8803f02f400f8381072a2b4c573846b14d204bc55e401f817a003c2e885cf003e2b8c53e838301aa154202dc57d11fd007e00780bd014a034c00f80eb019a0e34008834f000e180c2ff822500b618e405880998ba2173c04c405b800e180c2ff8225071a02cc02d8a9b08c62a7a059c0e314ed016e02d8007037e02cc5538aa505ca073423480f302422992059c34f0ba2173c06c8231041e01bc320868b04aa0b1405940cd869e001c5578a8107422b4c06c803300de18e434e88fb15b6033436e40eb803e034c05e834f001e001c1c18379155e2a0400880d900de18e431d8d930c8e24fc5498aa101c2156c37d80eb15d2157456d40eb800e0e0c55784f1064e0f1c01c8a5881d32a0400385d10c06173c2ff80e7845a026200fc01f000e18042dc86030a1e04cc1a3401f8a2a007a069c0bd148e0e0c012c0251479033e1128098817b003c2e885cf017a15645238a8115c6033c06940bd8b9e02f2071c46314fd02c600388ad14e101ce019834f0a2a001c03986390d3a364c1a080b1081a2a142918ab080e70d3c03940d5869e14540038ae314862ab4568838d00660364563806f05ca18e434e8d93068210345728523152202c60de80b081a7006c00385d106da0d845618aa7064a0f9c1e38a51042a0a02067c41300362f2c07140cd9542156c07040a58bee16e430c409d867200e2020c00701b2034c526401f8ba2173c2a84011819e28ec0208a32801f007c008800f039e17442e7865f051206a410d889d16c603da035c5d10139012628a890080230044024800f07060e04571812b14d2119c5734049801e0124035812b14d101e621e81e280d72b4c2358ae6809317442e785510ba2078c582800f000e180c2ff8049038610f2024c0ef0b7616e42e7852f0512068c21840259486118c52240118036252c00885d10826066c6b440218ba20bbc1ec832c801f003c559801f80aa) (ReplayFast.packedGroup 6 0x3ec357400f801e188c01f8008801f02d4153829b0b8a003c30c85f900cd003e153829b0b8a0f046e9400d816a08341538167008615d407c800f00b224040b28551144e1bc46ea8289001a32845c182390382324c58d8039075a01dc15f80a08267001c08e8188821f046409082a70542172c00340bb8752157c2d885b31a8609ec0a181cf053e37641dd40b5802202d4153857901761b6411240bb854e15e405a83bb054e02ec15f8225021e09142e2861c816b073c05a805c8257048408c812a8047008c5764131835e071c097c01f0189006e23b801a825b124425a40078942001a095c4a3000d04a61de8006824b0efc003412182b6001a08ec451000d04662568006822f12a4003410f854a043a050c96f014103a607780f501d21cca079c0f301ee2112084caef01a9040e0d08078808315ec0204101859221aa033c2a500cd03ee18680fe81ef15f449e40f58afa22ca05ac57d016903ce2be814881e315f434f40ef8afa22d2076c57d0d8903ae2be84ee81d315f44a140e78afa179a072c57d06e1038e2be8af881c315f429b40df8afa1f4206dc57d138103662be8a0281ab15f44c040d38afa23b2067c57d127103362be89ba818b15f43f740bd8afa204205cc57d103102de2be87f2816715f449140b18afa2452056c57d122102ae2be8968815315f44c540a58afa22ba04ec57d11ed026e2be89a8813315f44ae40938afa26aa048c57d1001023e2be87fc811715f443240858afa224203dc57d118501e62be883480eb15f443b40738afa1fe2038c57d102901ae2be87b0808715f445b4039808619bc1144015802a28b43d582f7054a00e43d5404f855612cc0274055860a006a011c4730035003e02c897c8007122c00782ff000618a40d58625015a153402a81610cfa008a02ac81f10421f7443a88288063136429e402381fa21c43258872801f01c400786290a622f7c0b080030d22133451583d10afe22f41e986f6801f18a45ef800303c614240078055027201ea007c0030c52078c283803100062c4c30483d0800728ac2458003082a01cc31286e7099a03bc0f483d1160a040401140038006122c039862900aa066c0078a2a80ab189408080750b1d000e245807900f601cc02a848b0c5214240f380030bc201aa03dc5c7073a006a03cc48b02722f7a039c0730bc2024c21a407380e61814304822480e7122c11183d080e30f5c515406f8006001a002c00503b901b600280aa80d700140e2405f800a0312027c0051665012e0028976809300140e44047800a02da020c005131100fe00289c48077001411a4039800a127201ac00512d900ce002873c806300146a84015800a1732003c01510da06a4003402d8a76006a012c4230035001e2be88a7007e001a010c30b0035001e44f87e7000e005448d86fd10d5005646481988027001409b4007800e0662008c019172d001e0b0848b0322006c1438007002224ec38989450756251c24c884b0c6e28aa008c06d02c211bc21387e6800f211440b898d10ea2252002c00702720012003c0050ba2004455c80070036004c1b3835b156624dc55a4013800e17442e786b2800f0014003805f1579001e0038aa30022168455c4011800a17442dd85b90b9e00441cc8385157a02e4002801107322af41c78ab3072e2aec023803914e500462e885cf0a05003e20d8bc8800b004400780070ba2173c00a8515000a28dc54b8a8512c618d46c986391b1e0d3c0f28559155d00162e780150a2a004400780070ba2180c2ff800503c610f40dd802512c6004c54781f11b2618e46c7834f03ca026a009c00712c600b400d85a10bfe001c30185d103c610f40dd80130452066c26885151b1e18e46c981f1004100b62e885cf069e156422640258bfe001c30185d1000a078c21e81bb0452173c00a85150022003c5208a350b42167c0f88a47149219e42ac85210d260d3c0124021869e2a4c28a802115121eec31c869d0e922a2c290859f152900862e886b107c217ac5458a8d014637dc08b869314ba190c38a401f8afa05d2002c5cf0022005428a800f000e174430185ff000a00845208a350b42167c49f8a47149219e42ac801f0a421a4c1a7822d004b28f447d87490c5d008600a85cf0022001428a800f000e174430185ff12c6008454785a10b3e2a4c54a8559003e14841a7822d151601c431c869d1bee1d2454683e11511008600a85cf000a00cc28a800f0ba224fc6c98639115a0d3c0f280350ab22b7c07487bb059e2b22002c5150022003c5198a6f14f600142d0859f14ee2a042908a82803f005428a85d10b9e15641a7801f0a6200440078007004228dc5388a8512c607cc2ec8902804314542cf8099146629bc54180050a4229da00fc011001e001c5208a8f155629ec4b186f3127d00562e785d11202154400a81cf0afa22d432588b2802b001c2e886030b9e17fc0678a808023001c2e886030b9e17fc00885511202005400f8a81044a240c4188535105d007e00385d10c0617fc0e18078802b174410681e3000e2abc540820f15410046010801f001e00b400f8031006a0094010800f002a004201ac00f0ba2173c1a7855912c9005600a85230109005600d85cf0ba2030416281e30a2a16ec2dc8529072200542cf8a8315ca240c23a894d108100565708acf14f608dc01988ad0c72)) (q (ReplayFast.packedGroup 6 0x3c44d82fb0b021b6c28f844b08c2053c005400f80020024152861f0bc215d406483ba801b000c44a801b02b21322001c00300010026000828700120004006819102b10026000867b0a6200042f08008801b0004001801110c600340d488950f1a1fa2006c00d0002000c143867b0a6221142f08159001100360c880008013025c2d1400790d611c443740058002178c2a38481092e2392000c05d01fe00142208001014a11c420280c4800b001c0988aef02ed000600380050032188c2f9804f006a03d402184db02060014000808a800f017400980070b660022003c0ff0882004c003842101e1001e009845b08de00143298023000e003431084af085e1352003c0130046194c0798005001e15040604001800e0002009c02900ea022c5078176801f1884009400d81ee0502004c12f04f900160028085021a03fa002c00d00120294021800501ea0214017806e800b18840028087001e033c0268686801f01bc0028043001e03bc02e84e50af217d4288879d05fa0094175400f889e01ba006c009001a02940028015001e1a1c0d580ea801f005403786210086001410086f90562003c6a2811f01990056059806f0086033c1d48005051603b403d86210ac619f4158800f8afe160401f86168013029431080c700ba0024006800f01c20014077806f04d6176c2238273028e03d2007c621041a005c02f400d800a017400680a48013009c004400d82621a1a004c005001201ec0598251124202b2004c0a500ea030403c80051b82073c236804b03a90016002808b010a002400780150002003401b85f9008601bc1d48075058e0ac436b88b101dd005602e803302ed003e00480e2800b00540458009000a0174007803b000a01bc0798039003e00141c9814e807301743298aef0151003e02e80050086003c01c83a9007500e6002805d025a0a9401c80f5067e00ec01e857f0c222e342af403d800a03cc0208019054a187415882bf020208740a1803d008a076c07782a10a920122022c03d008a0bf417584c1023501162bc86d30b0203ba020c11101e500e600c84f30db615fc4a88038801f001402e8043001e15e407a803b005f0ea4017403b809a0422017c14d0081003e15280430076003c02e82a5008215fc05d400f801e035200ac20d0aea011402e82a50de2005425f8017007500562ba800100ba03e400a80f5010a03bc26c80f3005e10940294045813602c402880190126110c02a88630c4201b40238045160603d202ac0930162026c2ba805501ea069c04c4055861a1bbc3578a1501dd014e27d817d0b51014603785750116043c15286f10d6e117201bc00d000a00da026c0d9021602f2025c57f0083188400c8614807f1794077400d801a15c4000400f80ba003c019c12f15dd005e019801701ea003c01f80bd01b2034c3c6807d013500fe007804b007e010432580ee809702dc3e1809c8083074c0ec81cf001e156c2fd803f01de00bc39981ed049e0c0c073807100d6045c08381b90cfe081c16f809309d6065a01fc5fb018d00ce066800f0122005c07a87c310d5005e03a805d0066005c00c80d70bf6094405f4033801e00fc00b80330bf6006430a857f0082094443a809c808316942718d58806702e40d380bc802f00fc007804104d600cc5a68016808300fc273826d001e04b4020815f014e1eac09281de8083003c01f808f01261bf443140158106005201fc07500ba00fc00c81170082003c0228015008f023c0858092802b139c00a8455014d0116273827d04fe099c0e780150e860204049404180ba00642fd8619056219f400780b7013a21d406b403f80ba003c3048605007e02446e08041016e019403940419b82073c3e48072807f045c2238146806702e403f80bc802f225403f80d8801f12c40078033098e0292007c4b1023200cc01f8041024e0e9c27a8043079218140b180450afe005c2c9800e808b18142b3844509ae13e407a4041884a225201fc4b3010900f602a803e806717ec00c8619056212c408c86050002182401984b701b6218c04a8844806712dc06d804d01ba1dc402d4017802e1f6c06f4029800200140068571007900360d48028800f00142b9803c80030014153804b006e0004090812b0252001c0448252800f0a9c4c34001854e012c0008007000a00dc1d385c90ad9001e00083a7000a111c00380ef054e012c01b80af0ada15ac510829b01ea135c30882b1008e00340744001800a111c00382a70096006401b855b172e126c0a18063053e0a8415881fb04ce172400085690b2218440198069008201ec42280b3019e06dc074404181de010407a84d9001b1b0400680aa80830bbc5b24029800a0302007c59104a50036077867d02ee177403d4007800a0a9c0258931006d0016006855b001e0ae415f80070af6028c25980350c1e00a409082990a02001436c8187008900a601482a7000e12cc0518185020a003c02082bf01ca094a022c0d116e100a600382a70966028c0c2800f0572010416082bf0562030c0898115031204cc01483b1013e032c3b782fd0a02093408d82c710d5001e0d5800f05720ac400680b5054e00e40908119000e04ac08e808903120144022805300ad00e607a8039010900fe238811a80730ea401c80db10d60c34357403987521b6c01c80e7058e167438740398752) (q (ReplayFast.packedGroup 4 0x841868019107e21242bd8a0f10720a940078060800f000c422884108e2210429884a48003001400480010025001601c800300120014012800d003a001c00b85310fb5001e008810b000e199a006c003002e002c0048531001a00ca00ec57f0061002e00580391ab2004a000c5310001004600f80350045002e41b80090a62000c42a800b001b00540ac891f0061002e4468856800b0b740024009800a04f40174005801a00a400880090016009c42288550e1600fc00288a90fbe00dc416400589ca006c01d8577003a124c0168005024608240fb802a805b00ec6c08004802300b40084009801200b6014800c8013009c01f802700160044455802d006e0022005c00d0052002c013800d08de1104008803d108900460ac8010804f009c006403f811a004201ec4050fd10026001882d0002005a003c009000d000618d80008077065400040399192000201bc6cb000100ce00480fc806328ac000402f8c520002014c48d0001009e2458000804b00244354023801221a200fc0090fc5006e2a380008033152c0004017801221ba00ac54d0001004e004883a802300042f0861f0cf61854298891e801b2f7c000400b90a221040008003001a22540cf85310a9a152c44b80090bbe21ac44c84d90612192c50780311052073c0e981d910c2) (ReplayFast.packedGroup 1 0x16073c0048531000a2104000881f000621140038847002a006c23888491ae6000c422815905fa1d0c319884a800f20dc4208013000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20461 : (runProg 6 (evenMask 217) (s20461,get4 s20461 0) p20461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h85 h90 h91 h106 h107 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5710 u106 106),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z7272,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5132 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,Z6394,Z1355,Z1355⟩,⟨Z2256,Z7599,Z2256,Z2256⟩,Z3522⟩,⟨⟨(R u65 Z430 65),Z5299,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1717,(R Z6808 u28 28),Z1717,Z1717⟩,⟨Z2590,Z7778,Z2590,Z2590⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R u80 Z693 80),(R Z5462 u91 91),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1849,(R (R Z6998 u28 28) u111 111),Z1849,Z1849⟩,(R u56 Z2826 56),Z4488⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5774 u106 106),Z1119,Z1119⟩,⟨Z2041,(R Z7322 u28 28),Z2041,Z2041⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z292,(R (R Z5166 u20 20) u84 84),Z292,Z292⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z6486 u85 85),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R (R Z7650 u28 28) u85 85),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3649⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5348 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1751,Z6856,Z1751,Z1751⟩,⟨Z2645,Z7822,Z2645,Z2645⟩,(R Z4196 u91 91)⟩,⟨⟨(R u80 Z788 80),Z5526,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1868,Z7062,Z1868,Z1868⟩,(R u56 Z2897 56),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),Z6010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7491 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R Z5204 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u127 Z1595 127),Z6578,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2459,Z7705,Z2459,Z2459⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u76 Z596 76),(R (R Z5378 u90 90) u106 106),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1788,Z6893,Z1788,Z1788⟩,(R u56 Z2678 56),(R Z4268 u90 90)⟩,⟨⟨(R u1 Z823 1),Z5636,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z7154,Z1919,Z1919⟩,(R u121 Z2955 121),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1232 u120 120),(R Z6130 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u43 Z2191 43),Z7547,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3427⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5251,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1654,Z6686,Z1654,Z1654⟩,⟨(R u57 Z2524 57),(R Z7748 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4115⟩,⟨⟨Z646,(R Z5432 u91 91),Z646,Z646⟩,⟨Z1827,Z6965,Z1827,Z1827⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4362 u91 91)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5670 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z7223,Z1957,Z1957⟩,(R u127 (R u121 Z3045 121) 127),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4996,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1047,Z5736,Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z7278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6418,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u76 Z2286 76),Z7614,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3547⟩,⟨⟨Z450,(R (R Z5316 u90 90) u91 91),Z450,Z450⟩,⟨Z1725,(R Z6829 u28 28),Z1725,Z1725⟩,⟨Z2602,Z7798,Z2602,Z2602⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5469 u91 91) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1853,Z7010,Z1853,Z1853⟩,(R Z2851 u63 63),Z4496⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u85 85),Z5824,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u56 Z2047 56),Z7347,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3306 126)⟩,⟨⟨Z296,(R (R Z5172 u20 20) u84 84),Z296,Z296⟩,⟨(R u126 Z1541 126),Z6510,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R Z7669 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3689⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5355 u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1761,Z6864,Z1761,Z1761⟩,⟨Z2660,(R Z7827 u111 111),Z2660,Z2660⟩,Z4212⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5540,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1879,(R Z7109 u85 85),Z1879,Z1879⟩,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z6026,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7505 u85 85),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R (R Z5212 u91 91) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6622,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z7714,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z611,(R Z5395 u90 90),Z611,Z611⟩,⟨(R Z1815 u107 107),Z6910,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2695,(R Z4300 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5653 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z7160 u111 111),Z1925,Z1925⟩,(R u121 Z2962 121),Z4660⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5116 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z6226,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2198 43),(R Z7572 u85 85),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),(R Z5258 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),Z6710,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z7752 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨Z657,(R Z5441 u91 91),Z657,Z657⟩,⟨Z1831,(R Z6976 u85 85),Z1831,Z1831⟩,(R (R Z2767 u85 85) u125 125),Z4391⟩,⟨⟨(R Z915 u90 90),Z5683,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1965,Z7242,Z1965,Z1965⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5748,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z7284 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3246 127)⟩,⟨⟨Z267,(R (R Z5146 u20 20) u84 84),Z267,Z267⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6434,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2295,(R Z7620 u111 111),Z2295,Z2295⟩,Z3610⟩,⟨⟨(R Z462 u12 12),(R (R Z5325 u90 90) u91 91),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1731,(R Z6841 u28 28),Z1731,Z1731⟩,⟨Z2611,Z7806,Z2611,Z2611⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5486 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1858,(R Z7019 u111 111),Z1858,Z1858⟩,(R u127 Z2865 127),Z4508⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5068 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z5858,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z7364,Z2069,Z2069⟩,Z3321⟩,⟨⟨(R u7 Z316 7),(R (R Z5178 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,Z6530,Z1553,Z1553⟩,⟨(R u126 Z2390 126),(R Z7677 u85 85),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5359 u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1766,Z6869,Z1766,Z1766⟩,⟨Z2666,(R Z7843 u111 111),Z2666,Z2666⟩,Z4224⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5588 u106 106),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1898,(R Z7130 u28 28),Z1898,Z1898⟩,(R u57 Z2945 57),(R Z4581 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1197 56),Z6074,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z7513,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨Z334,Z5235,Z334,Z334⟩,⟨(R u80 Z1638 80),Z6638,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2499 80),(R Z7720 u111 111),(R u80 Z2499 80),(R u80 Z2499 80)⟩,(R Z4064 u91 91)⟩,⟨⟨Z621,(R Z5404 u90 90),Z621,Z621⟩,⟨Z1819,Z6921,Z1819,Z1819⟩,(R (R Z2714 u84 84) u120 120),(R Z4321 u91 91)⟩,⟨⟨Z869,Z5658,Z869,Z869⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7176 u85 85),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2996 121) 126),Z4668⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5121 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1253 57),Z6358,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2243 43),(R Z7589 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3500⟩,⟨⟨(R u71 Z370 71),(R Z5270 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1694 65),Z6743,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R (R Z7756 u28 28) u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩,⟨⟨(R u80 Z679 80),(R Z5447 u91 91),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1835,Z6983,Z1835,Z1835⟩,(R u126 Z2803 126),(R Z4430 u106 106)⟩,⟨⟨(R Z940 u20 20),Z5689,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1971,(R Z7252 u28 28),Z1971,Z1971⟩,Z3118,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5768 u106 106),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z7309,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z287,(R (R (R Z5152 u20 20) u84 84) u106 106),Z287,Z287⟩,⟨Z1485,(R (R Z6454 u28 28) u85 85),Z1485,Z1485⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7641 u85 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z493,(R (R Z5342 u90 90) u106 106),Z493,Z493⟩,⟨Z1738,(R (R Z6845 u28 28) u111 111),Z1738,Z1738⟩,⟨Z2620,Z7813,Z2620,Z2620⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5497 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1863,(R Z7031 u111 111),Z1863,Z1863⟩,(R Z2874 u120 120),Z4531⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5990 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z7379,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R Z5196 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u127 Z1583 127),(R Z6550 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2403,(R Z7692 u28 28),Z2403,Z2403⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5371 u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u43 Z1776 43),Z6874,(R u43 Z1776 43),(R u43 Z1776 43)⟩,(R u56 Z2671 56),Z4231⟩,⟨⟨(R u80 Z808 80),Z5596,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1903,Z7146,Z1903,Z1903⟩,(R u121 Z2949 121),Z4623⟩⟩,⟨⟨⟨Z88,(R (R (R Z5097 u20 20) u84 84) u91 91),Z88,Z88⟩,⟨Z1222,Z6094,Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7529 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨(R u7 Z340 7),Z5243,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u80 Z1646 80),Z6658,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),(R (R Z7738 u28 28) u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4092⟩,⟨⟨Z632,(R Z5419 u91 91),Z632,Z632⟩,⟨Z1823,Z6957,Z1823,Z1823⟩,(R (R Z2718 u84 84) u120 120),(R Z4340 u91 91)⟩,⟨⟨Z884,(R Z5665 u106 106),Z884,Z884⟩,⟨Z1951,Z7209,Z1951,Z1951⟩,(R u57 Z3022 57),Z4704⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5127 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6378,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2248 43),(R Z7593 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),Z5285,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),Z6758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7763 u28 28) u111 111),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z687,(R Z5452 u91 91),Z687,Z687⟩,⟨Z1845,(R Z6994 u28 28),Z1845,Z1845⟩,(R u126 Z2816 126),(R Z4475 u106 106)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5696,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1975,Z7259,Z1975,Z1975⟩,(R u126 Z3201 126),(R Z4964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4992 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5715 u106 106),Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z7273,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5133 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z6398,Z1358,Z1358⟩,⟨Z2259,Z7606,Z2259,Z2259⟩,Z3524⟩,⟨⟨(R u65 Z431 65),Z5303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1718,Z6811,Z1718,Z1718⟩,⟨Z2596,Z7782,Z2596,Z2596⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨Z696,(R (R Z5465 u91 91) u106 106),Z696,Z696⟩,⟨Z1850,(R Z6999 u28 28),Z1850,Z1850⟩,(R u56 Z2828 56),Z4489⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5060 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1123 u85 85),(R Z5777 u106 106),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u56 Z2042 56),Z7326,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z293,(R (R Z5167 u20 20) u84 84),Z293,Z293⟩,⟨(R u126 Z1530 126),(R Z6494 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7654 u85 85),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3651⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5350 u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1757,Z6858,Z1757,Z1757⟩,⟨Z2646,Z7823,Z2646,Z2646⟩,Z4203⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5527,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1869,Z7089,Z1869,Z1869⟩,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R Z4561 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z6014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z7494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨(R u71 Z326 71),(R Z5206 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u91 91),Z6602,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7706,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z3914 u91 91)⟩,⟨⟨Z599,(R (R Z5380 u90 90) u106 106),Z599,Z599⟩,⟨Z1792,Z6895,Z1792,Z1792⟩,(R u56 Z2683 56),(R Z4272 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5638,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,(R Z7155 u111 111),Z1920,Z1920⟩,(R u121 Z2956 121),Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5108 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6142,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u43 Z2194 43),Z7548,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3428⟩,⟨⟨(R u71 Z363 71),Z5252,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1659,Z6694,Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z7749 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4116⟩,⟨⟨Z649,(R (R Z5433 u91 91) u106 106),Z649,Z649⟩,⟨Z1828,(R (R Z6972 u28 28) u85 85),Z1828,Z1828⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4364 u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5680,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1961,(R Z7232 u85 85),Z1961,Z1961⟩,(R u121 Z3046 121),(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4997,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,Z5739,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7279,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z247,(R (R Z5141 u20 20) u84 84),Z247,Z247⟩,⟨Z1447,Z6422,Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z7616,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3550⟩,⟨⟨Z459,(R (R (R Z5317 u90 90) u91 91) u106 106),Z459,Z459⟩,⟨Z1726,Z6833,Z1726,Z1726⟩,⟨Z2607,Z7799,Z2607,Z2607⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5471 u91 91) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1854,Z7016,Z1854,Z1854⟩,(R u127 Z2862 127),Z4505⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5065 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u85 85),Z5841,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2052,(R Z7355 u28 28),Z2052,Z2052⟩,Z3317⟩,⟨⟨(R u7 Z302 7),(R (R Z5173 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u126 Z1542 126),Z6514,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2382 126),(R Z7673 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5356 u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1762 u106 106),Z6865,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z7828,Z2661,Z2661⟩,(R Z4214 u106 106)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5549 u106 106),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1888,(R Z7112 u85 85),Z1888,Z1888⟩,(R u57 Z2939 57),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z6046,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7506 u85 85),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3378⟩,⟨⟨(R u71 Z330 71),(R Z5214 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6626,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2493 80),(R Z7715 u111 111),(R u80 Z2493 80),(R u80 Z2493 80)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨Z615,(R Z5399 u90 90),Z615,Z615⟩,⟨(R Z1816 u107 107),Z6911,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2700,(R Z4306 u90 90)⟩,⟨⟨(R u65 Z853 65),Z5655,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z7162,Z1928,Z1928⟩,(R u121 Z2963 121),Z4665⟩⟩,⟨⟨⟨Z141,(R (R (R Z5117 u20 20) u84 84) u106 106),Z141,Z141⟩,⟨(R u57 Z1242 57),(R Z6254 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2207 43),(R Z7578 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3447⟩,⟨⟨(R u71 Z367 71),Z5264,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1680 u161 161),Z6725,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2542 121),(R Z7753 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5443 u91 91),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1832,(R Z6978 u85 85),Z1832,Z1832⟩,(R (R Z2769 u85 85) u125 125),Z4399⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5685,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1966,Z7244,Z1966,Z1966⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5014 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5761 u106 106),Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z7287 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3255 127)⟩,⟨⟨Z268,(R (R (R Z5149 u20 20) u84 84) u106 106),Z268,Z268⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6442,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z7621,Z2310,Z2310⟩,Z3611⟩,⟨⟨(R u76 Z467 76),(R Z5328 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1734,(R Z6842 u28 28),Z1734,Z1734⟩,⟨Z2612,Z7808,Z2612,Z2612⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5490 u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1860,Z7022,Z1860,Z1860⟩,(R u127 Z2866 127),(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5069 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5974,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z7371,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3323⟩,⟨⟨(R u7 Z317 7),(R (R Z5181 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1554,(R Z6538 u28 28),Z1554,Z1554⟩,⟨(R u126 Z2394 126),(R Z7688 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5361 u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1768,Z6870,Z1768,Z1768⟩,⟨(R u56 Z2667 56),Z7844,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z4227⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5591,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1899,(R Z7131 u28 28),Z1899,Z1899⟩,(R u57 Z2946 57),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1202 56),Z6078,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2128 121),Z7520,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u7 Z335 7),(R Z5237 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u80 Z1640 80),Z6646,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2500 80),(R Z7727 u111 111),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z4076⟩,⟨⟨Z625,(R Z5406 u90 90),Z625,Z625⟩,⟨Z1820,(R Z6922 u28 28),Z1820,Z1820⟩,(R (R Z2715 u84 84) u120 120),(R Z4323 u91 91)⟩,⟨⟨Z873,Z5659,Z873,Z873⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7182,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3018,Z4679⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5122 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u57 Z1254 57),(R Z6362 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2244 43),(R Z7590 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3501⟩,⟨⟨Z387,(R Z5272 u106 106),Z387,Z387⟩,⟨(R u65 Z1695 65),(R Z6745 u111 111),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z7759 u28 28),Z2560,Z2560⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u80 Z680 80),(R Z5448 u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1836,Z6986,Z1836,Z1836⟩,(R u126 Z2806 126),Z4447⟩,⟨⟨(R Z941 u20 20),Z5691,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1972,(R Z7253 u28 28),Z1972,Z1972⟩,Z3119,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5045,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,(R Z5769 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z7314,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z289,(R (R (R Z5153 u20 20) u84 84) u106 106),Z289,Z289⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z6466 u85 85),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7646 u28 28) u85 85),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨(R u43 Z509 43),(R Z5344 u90 90),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1739,(R Z6846 u28 28),Z1739,Z1739⟩,⟨Z2623,(R Z7815 u111 111),Z2623,Z2623⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5504 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1864,Z7046,Z1864,Z1864⟩,(R u56 Z2884 56),Z4539⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),Z5998,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z7383,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R (R Z5198 u90 90) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u127 Z1588 127),(R Z6554 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2405,(R (R Z7694 u28 28) u111 111),Z2405,Z2405⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5374 u90 90) u106 106),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1777,Z6876,Z1777,Z1777⟩,(R u56 Z2672 56),Z4239⟩,⟨⟨Z811,Z5606,Z811,Z811⟩,⟨Z1905,Z7147,Z1905,Z1905⟩,(R u121 Z2951 121),Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1229 u84 84),Z6098,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7533,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨(R u7 Z341 7),Z5247,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u80 Z1649 80),Z6666,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2512 57),(R Z7739 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4096⟩,⟨⟨Z635,(R Z5427 u91 91),Z635,Z635⟩,⟨Z1824,(R Z6959 u85 85),Z1824,Z1824⟩,Z2719,(R Z4344 u91 91)⟩,⟨⟨(R Z887 u20 20),(R Z5666 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1952,Z7211,Z1952,Z1952⟩,(R u57 (R u43 Z3032 43) 57),Z4716⟩⟩,⟨⟨⟨Z194,(R (R (R Z5128 u20 20) u84 84) u106 106),Z194,Z194⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6382,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2250 43),(R (R Z7594 u28 28) u111 111),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3517⟩,⟨⟨(R u65 Z418 65),Z5290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,Z6760,Z1706,Z1706⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7768 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R (R Z5454 u91 91) u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1846,(R Z6995 u28 28),Z1846,Z1846⟩,(R u126 Z2818 126),Z4484⟩,⟨⟨(R Z966 u84 84),Z5698,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1976,Z7265,Z1976,Z1976⟩,(R u126 Z3202 126),Z4967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4994,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,Z5726,Z1041,Z1041⟩,⟨(R u7 Z1987 7),Z7274,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5134 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6406,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2268 u12 12),Z7612,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3525⟩,⟨⟨Z440,Z5308,Z440,Z440⟩,⟨Z1723,Z6812,Z1723,Z1723⟩,⟨Z2598,(R Z7784 u111 111),Z2598,Z2598⟩,(R (R Z4159 u20 20) u84 84)⟩,⟨⟨Z703,(R (R Z5466 u91 91) u106 106),Z703,Z703⟩,⟨Z1851,(R Z7000 u28 28),Z1851,Z1851⟩,(R u56 Z2829 56),Z4491⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5061 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u85 85),(R Z5784 u106 106),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u56 Z2044 56),(R Z7334 u85 85),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z294,(R (R Z5168 u20 20) u84 84),Z294,Z294⟩,⟨(R u126 Z1535 126),Z6502,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),(R Z7661 u85 85),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3661⟩,⟨⟨(R u76 Z574 76),(R Z5352 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1759 u106 106),Z6859,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2649,(R Z7824 u111 111),Z2649,Z2649⟩,Z4208⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5528,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1870,(R Z7097 u28 28),Z1870,Z1870⟩,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),(R Z6018 u111 111),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z7495,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R Z5210 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1606,Z6610,Z1606,Z1606⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7708,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,(R Z3915 u91 91)⟩,⟨⟨Z602,(R Z5391 u90 90),Z602,Z602⟩,⟨(R Z1813 u107 107),Z6896,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2690 u20 20),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5639,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z7158,Z1923,Z1923⟩,(R u121 Z2957 121),Z4652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5113 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6190,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u43 Z2195 43),(R Z7561 u111 111),(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3441⟩,⟨⟨(R u71 Z364 71),Z5254,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1663 1),Z6698,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z7750 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z651,(R Z5435 u91 91),Z651,Z651⟩,⟨Z1829,(R Z6973 u85 85),Z1829,Z1829⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4379⟩,⟨⟨(R Z913 u84 84),Z5681,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1962,(R Z7238 u28 28),Z1962,Z1962⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z5741,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z7280 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3242 127)⟩,⟨⟨Z261,(R (R Z5142 u20 20) u84 84),Z261,Z261⟩,⟨Z1461,Z6426,Z1461,Z1461⟩,⟨(R u76 Z2288 76),Z7618,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3608⟩,⟨⟨Z460,(R (R Z5319 u90 90) u91 91),Z460,Z460⟩,⟨Z1729,(R Z6839 u28 28),Z1729,Z1729⟩,⟨Z2608,(R Z7800 u111 111),Z2608,Z2608⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z5481 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1856,Z7017,Z1856,Z1856⟩,Z2863,Z4506⟩⟩,⟨⟨⟨Z35,(R (R Z5066 u20 20) u84 84),Z35,Z35⟩,⟨Z1128,Z5848,Z1128,Z1128⟩,⟨Z2057,(R Z7356 u28 28),Z2057,Z2057⟩,Z3318⟩,⟨⟨(R u7 Z304 7),(R (R Z5174 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1546 126),Z6518,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),(R Z7674 u85 85),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3696⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5357 u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1763 u106 106),(R Z6866 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z7830 u111 111),Z2663,Z2663⟩,(R Z4215 u106 106)⟩,⟨⟨(R u80 Z799 80),Z5582,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1893,(R Z7114 u85 85),Z1893,Z1893⟩,(R u57 Z2940 57),(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z6058,Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z7510 u85 85),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382⟩,⟨⟨(R u71 Z332 71),(R Z5215 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u80 Z1635 80),Z6630,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2495 80),Z7718,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z4056⟩,⟨⟨Z618,(R Z5401 u90 90),Z618,Z618⟩,⟨(R Z1817 u107 107),Z6918,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2706,(R Z4307 u90 90)⟩,⟨⟨(R Z859 u85 85),Z5656,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1931,(R Z7164 u111 111),Z1931,Z1931⟩,(R (R u121 Z2964 121) u125 125),Z4666⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5119 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1245 57),Z6270,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2209 43),Z7582,(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5266,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z7754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5444 u91 91) u106 106),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1833,(R Z6980 u85 85),Z1833,Z1833⟩,(R (R Z2770 u85 85) u125 125),Z4415⟩,⟨⟨Z932,Z5687,Z932,Z932⟩,⟨Z1968,(R Z7250 u28 28),Z1968,Z1968⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5019 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5762 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z7288,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z269,(R (R (R Z5150 u20 20) u84 84) u106 106),Z269,Z269⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6446,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2313,(R Z7627 u111 111),Z2313,Z2313⟩,Z3613⟩,⟨⟨(R u76 Z477 76),(R Z5338 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1735,(R Z6843 u28 28),Z1735,Z1735⟩,⟨Z2613,Z7810,Z2613,Z2613⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5492 u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1861,Z7023,Z1861,Z1861⟩,(R u127 Z2868 127),Z4524⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5071 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5978,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,Z7375,Z2078,Z2078⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R (R Z5185 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1574,(R Z6542 u28 28),Z1574,Z1574⟩,⟨(R Z2396 u106 106),(R Z7690 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3818⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5363 u90 90) u106 106),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1771,(R Z6871 u111 111),Z1771,Z1771⟩,⟨Z2668,(R Z7849 u111 111),Z2668,Z2668⟩,Z4228⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5592,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1900,(R Z7132 u28 28),Z1900,Z1900⟩,(R u57 Z2947 57),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),Z6082,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7524 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3388⟩,⟨⟨(R u7 Z337 7),Z5239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1642 80),Z6650,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2501 u111 111),(R Z7734 u28 28),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z4080⟩,⟨⟨Z628,(R Z5410 u90 90),Z628,Z628⟩,⟨Z1821,Z6926,Z1821,Z1821⟩,(R Z2716 u84 84),(R Z4328 u91 91)⟩,⟨⟨Z881,Z5661,Z881,Z881⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7203 u85 85),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57),Z4688⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5123 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u121 Z1279 121),Z6370,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2245 43),(R Z7591 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R Z5273 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1698 65),(R Z6754 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2563,(R (R Z7760 u28 28) u111 111),Z2563,Z2563⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u80 Z681 80),(R Z5449 u91 91),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1837,Z6990,Z1837,Z1837⟩,(R u126 Z2807 126),Z4455⟩,⟨⟨Z943,Z5693,Z943,Z943⟩,⟨Z1973,(R (R Z7254 u28 28) u111 111),Z1973,Z1973⟩,Z3120,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1116,(R Z5770 u106 106),Z1116,Z1116⟩,⟨Z2030,Z7318,Z2030,Z2030⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z290,(R (R (R Z5155 u20 20) u84 84) u106 106),Z290,Z290⟩,⟨(R Z1496 u125 125),(R Z6470 u85 85),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,(R (R Z7647 u28 28) u85 85),Z2339,Z2339⟩,Z3642⟩,⟨⟨(R u43 Z512 43),(R Z5345 u90 90),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1744,(R Z6847 u28 28),Z1744,Z1744⟩,⟨Z2632,Z7819,Z2632,Z2632⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5521,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1866,Z7047,Z1866,Z1866⟩,(R u56 Z2885 56),Z4540⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),Z6002,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),Z7384,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R Z5201 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u127 Z1589 127),(R Z6562 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u43 Z2412 43),(R Z7695 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5375 u90 90) u106 106),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u43 Z1779 43),(R Z6878 u111 111),(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2674,Z4248⟩,⟨⟨(R u1 Z814 1),(R Z5611 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,Z7152,Z1911,Z1911⟩,(R u121 Z2952 121),Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6118,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7540,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u7 Z344 7),(R Z5248 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1651 80),Z6670,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2518 57),(R Z7741 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4104⟩,⟨⟨Z641,(R Z5429 u91 91),Z641,Z641⟩,⟨Z1825,(R Z6961 u28 28),Z1825,Z1825⟩,Z2735,(R Z4352 u91 91)⟩,⟨⟨Z897,(R Z5667 u106 106),Z897,Z897⟩,⟨Z1953,(R Z7217 u28 28),Z1953,Z1953⟩,(R u57 Z3033 57),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5130 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6386,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z7595 u28 28),Z2253,Z2253⟩,Z3519⟩,⟨⟨(R u65 Z422 65),Z5294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R Z6761 u111 111),Z1712,Z1712⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7770,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u80 Z691 80),(R Z5457 u91 91),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1847,(R Z6996 u28 28),Z1847,Z1847⟩,(R Z2821 u120 120),Z4485⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5700,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1977,Z7266,Z1977,Z1977⟩,(R u126 Z3203 126),Z4977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4995,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5730,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7276,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5136 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u76 Z1439 76),(R Z6410 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2285,Z7613,Z2285,Z2285⟩,Z3545⟩,⟨⟨Z446,(R (R Z5315 u90 90) u91 91),Z446,Z446⟩,⟨Z1724,(R Z6823 u85 85),Z1724,Z1724⟩,⟨Z2599,Z7785,Z2599,Z2599⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z705,(R (R Z5468 u91 91) u106 106),Z705,Z705⟩,⟨Z1852,Z7003,Z1852,Z1852⟩,(R u56 Z2832 56),Z4492⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5062 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1125 u85 85),Z5821,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u56 Z2046 56),(R Z7337 u85 85),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u126 Z3303 126)⟩,⟨⟨Z295,(R (R Z5170 u20 20) u84 84),Z295,Z295⟩,⟨(R u126 Z1536 126),Z6506,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7667 u85 85),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3670⟩,⟨⟨(R u76 Z575 76),(R (R Z5353 u90 90) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1760 u106 106),Z6861,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z7825,Z2658,Z2658⟩,Z4211⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5530,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1871,Z7101,Z1871,Z1871⟩,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1172 71),Z6022,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7503 u85 85),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R Z5211 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6614,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z7712,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z609,(R Z5392 u90 90),Z609,Z609⟩,⟨Z1814,(R Z6905 u85 85),Z1814,Z1814⟩,Z2694,(R Z4288 u90 90)⟩,⟨⟨(R u65 Z847 65),Z5648,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7159,Z1924,Z1924⟩,(R u121 Z2961 121),Z4659⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5115 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z6194 u28 28),Z1235,Z1235⟩,⟨(R u43 Z2196 43),(R (R Z7568 u28 28) u85 85),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3445⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5256,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u1 Z1666 1),(R Z6702 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R (R Z7751 u28 28) u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z652,(R Z5437 u91 91),Z652,Z652⟩,⟨Z1830,(R Z6974 u85 85),Z1830,Z1830⟩,(R Z2766 u125 125),(R Z4383 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5682,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,Z7241,Z1963,Z1963⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5745,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z7283,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3244 127)⟩,⟨⟨Z264,(R (R Z5144 u20 20) u84 84),Z264,Z264⟩,⟨Z1464,Z6430,Z1464,Z1464⟩,⟨(R (R Z2289 u106 106) u107 107),Z7619,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3609⟩,⟨⟨(R Z461 u12 12),(R (R Z5323 u90 90) u91 91),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1730,(R Z6840 u28 28),Z1730,Z1730⟩,⟨Z2610,Z7801,Z2610,Z2610⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5484 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1857,Z7018,Z1857,Z1857⟩,Z2864,Z4507⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5067 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5855,Z1129,Z1129⟩,⟨Z2067,(R (R Z7359 u28 28) u111 111),Z2067,Z2067⟩,Z3319⟩,⟨⟨(R u7 Z305 7),(R (R Z5176 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1547 u90 90),Z6526,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2388 126),(R (R Z7675 u85 85) u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3729⟩,⟨⟨(R u76 Z582 76),(R Z5358 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1764 u106 106),Z6867,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R Z7837 u111 111),Z2665,Z2665⟩,(R Z4216 u106 106)⟩,⟨⟨(R u80 Z800 80),Z5587,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1894,Z7122,Z1894,Z1894⟩,(R u57 Z2941 57),(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u56 Z1191 56),(R Z6062 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2102 57),(R Z7512 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3384⟩,⟨⟨(R u71 Z333 71),(R Z5220 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1637,Z6634,Z1637,Z1637⟩,⟨(R u80 Z2498 80),Z7719,(R u80 Z2498 80),(R u80 Z2498 80)⟩,(R Z4060 u90 90)⟩,⟨⟨Z620,(R Z5403 u90 90),Z620,Z620⟩,⟨Z1818,(R Z6920 u85 85),Z1818,Z1818⟩,(R Z2713 u120 120),(R Z4308 u90 90)⟩,⟨⟨Z864,Z5657,Z864,Z864⟩,⟨Z1937,(R Z7167 u111 111),Z1937,Z1937⟩,(R u126 (R u121 Z2992 121) 126),Z4667⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5120 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1248 57),Z6350,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7588 u28 28),Z2242,Z2242⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5269 u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u65 Z1692 65),Z6742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7755 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5446 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1834,(R Z6982 u28 28),Z1834,Z1834⟩,(R (R Z2771 u85 85) u125 125),Z4427⟩,⟨⟨(R Z938 u20 20),Z5688,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1969,(R Z7251 u28 28),Z1969,Z1969⟩,Z3115,(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5029,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5766 u106 106),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z7308 u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z270,(R (R (R Z5151 u20 20) u84 84) u106 106),Z270,Z270⟩,⟨Z1476,(R Z6450 u85 85),Z1476,Z1476⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7637 u85 85),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5340 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1736,(R Z6844 u28 28),Z1736,Z1736⟩,⟨Z2619,(R Z7812 u111 111),Z2619,Z2619⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5495 u91 91),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1862,Z7026,Z1862,Z1862⟩,(R u127 Z2869 127),Z4528⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),Z5986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z7377,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3327⟩,⟨⟨(R u71 Z319 71),(R (R Z5188 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1579 u63 63),(R Z6546 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u43 Z2402 43),(R Z7691 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3823⟩,⟨⟨(R u76 Z588 76),(R Z5369 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u43 Z1773 43),Z6873,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2669,Z4230⟩,⟨⟨(R u80 Z804 80),Z5593,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1902,Z7139,Z1902,Z1902⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4584 u106 106)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5096 u20 20) u84 84) u91 91),Z87,Z87⟩,⟨Z1210,Z6086,Z1210,Z1210⟩,⟨Z2151,(R Z7525 u28 28),Z2151,Z2151⟩,Z3412⟩,⟨⟨(R u7 Z338 7),Z5241,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1644 80),Z6654,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2507,(R Z7735 u28 28),Z2507,Z2507⟩,(R Z4084 u106 106)⟩,⟨⟨Z631,(R Z5413 u90 90),Z631,Z631⟩,⟨Z1822,Z6950,Z1822,Z1822⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨Z882,(R Z5664 u106 106),Z882,Z882⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7208,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 (R u43 Z3021 43) 57),Z4701⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5125 u20 20) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 Z1280 121),Z6374,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2247 43),(R Z7592 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3505⟩,⟨⟨(R u1 Z392 1),(R Z5275 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z7761 u28 28),Z2576,Z2576⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z686,(R Z5450 u91 91),Z686,Z686⟩,⟨Z1838,(R Z6993 u28 28),Z1838,Z1838⟩,(R u126 Z2815 126),(R Z4473 u106 106)⟩,⟨⟨Z956,Z5694,Z956,Z956⟩,⟨Z1974,(R Z7255 u28 28),Z1974,Z1974⟩,(R u126 Z3200 126),(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z5772 u106 106),Z1118,Z1118⟩,⟨(R u56 Z2036 56),(R Z7320 u85 85),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z291,(R (R Z5165 u20 20) u84 84),Z291,Z291⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z6482 u85 85) u111 111),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨(R (R Z2342 u111 111) u125 125),(R (R (R Z7649 u28 28) u85 85) u111 111),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3645⟩,⟨⟨(R Z514 u12 12),(R Z5346 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1750,Z6850,Z1750,Z1750⟩,⟨(R Z2634 u179 179),Z7821,(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5522 u106 106),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1867,Z7049,Z1867,Z1867⟩,(R u56 Z2888 56),Z4548⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),Z6006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z7489 u85 85),Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u71 Z324 71),(R Z5202 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u127 Z1594 127),(R Z6566 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2454,Z7699,Z2454,Z2454⟩,Z3868⟩,⟨⟨(R u76 Z592 76),(R (R Z5377 u90 90) u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u43 Z1782 43),Z6879,(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u56 Z2677 56),(R Z4264 u90 90)⟩,⟨⟨(R u1 Z817 1),Z5626,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,Z7153,Z1914,Z1914⟩,(R u121 Z2953 121),Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5103 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6122 u85 85),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7546,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u71 Z361 71),Z5250,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u80 Z1652 80),Z6682,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2521 57),(R Z7743 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4108⟩,⟨⟨Z644,(R Z5431 u91 91),Z644,Z644⟩,⟨Z1826,Z6964,Z1826,Z1826⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4356 u91 91)⟩,⟨⟨Z909,(R Z5668 u106 106),Z909,Z909⟩,⟨Z1954,Z7221,Z1954,Z1954⟩,(R u57 (R u43 Z3034 43) 57),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5131 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6390 u111 111),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z7596 u28 28),Z2254,Z2254⟩,Z3521⟩,⟨⟨(R u65 Z424 65),Z5296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1713,Z6773,Z1713,Z1713⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7776,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨(R u80 Z692 80),(R Z5459 u91 91),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1848,(R Z6997 u28 28),Z1848,Z1848⟩,Z2825,Z4487⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5703,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),Z7268,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3204 126),Z4979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20461 ok20461)
