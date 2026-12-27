import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38262 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126454307012636) (lf 8191327237512327004198) (lf 90117)) (node (lf 10847144912193109417990) (lf 9372062976718496792620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 1144034160575987784) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 16845832296) (lf 974931) (lf 974931))) (node (node (lf 80999653353768227677749252) (lf 125357211287616) (lf 999910174930747466) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 1026919678201331764) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 9371954912317672259668) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 8781397851398063046664) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801122309) (lf 774704904928591900) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098979476296319140) (lf 1117012562409111606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664121374) (lf 1117024657037197418) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227973) (lf 855785093665898508) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 1008900880973873196) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 981890277923422272) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 1130494776001740822) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 136348502523958) (lf 999881587628425238) (lf 136348502523958) (lf 136348502523958)))) (node (node (node (lf 1597575) (lf 11543593004) (lf 7969876242132420296752) (lf 1597575)) (node (lf 12416589961) (lf 7822284277342989189172) (lf 12416589961) (lf 12416589961)) (node (lf 13758980237) (lf 131948912394312) (lf 13758980237) (lf 13758980237)) (node (lf 2056403) (lf 134703462809670) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 116561923440716) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 981886979388424246) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109380) (lf 8412724223781565628506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 8191210127429340741640) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 1116978477548355612) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261812) (lf 131948912394294) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332622901280) (lf 1103486371437723656) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342697) (lf 6272631656766815633428) (lf 3342697) (lf 3342697))) (node (node (lf 123708011454621) (lf 918828887084433452) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 8265123235300205346880) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 138001058627616) (lf 61030076604459) (lf 61030076604459)) (node (lf 126452897726536) (lf 7969876233336327274528) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 999917876880851032) (lf 10000343173)) (node (lf 102816082649251) (lf 1116991671688036404) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695947) (lf 981896876067078220) (lf 1695947) (lf 1695947)) (node (lf 1040503) (lf 828743704423596040) (lf 1040503) (lf 1040503))) (node (node (lf 1695903) (lf 125358956118106) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 1116998268757737526) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 1117012562409242714) (lf 6510288969) (lf 6510288969)) (node (lf 3178773) (lf 8781623031379431981064) (lf 3178773) (lf 3178773))) (node (node (lf 102265185861778) (lf 9150503880653881835548) (lf 102265185861778) (lf 102265185861778)) (node (lf 69823216705591) (lf 981886979388538938) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1130493675819008012) (lf 15504007331) (lf 15504007331)) (node (lf 14228185172) (lf 7969885233938512265236) (lf 14228185172) (lf 14228185172))) (node (node (lf 11476983971) (lf 9371864818334892130348) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 8855473088855513284672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 1130496976098770982) (lf 62129856929839) (lf 62129856929839)) (node (lf 1144030862645379156) (lf 7305703376888051138596) (lf 1144030862645379156) (lf 1144030862645379156)))) (node (node (node (lf 1368199) (lf 12482838586) (lf 8781623061066245931070) (lf 1368199)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079569) (lf 1117004865827848268) (lf 16175079569) (lf 16175079569)) (node (lf 136905708437720) (lf 7305631303900850290696) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187977) (lf 139653278580836) (lf 1187977) (lf 1187977)) (node (lf 12550840499) (lf 112157300195382) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083914) (lf 9372063005305799114848) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227943) (lf 666609717644263436) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1008908578226700346) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1103473178103300116) (lf 1892455) (lf 1892455)) (node (lf 918828887084204043) (lf 891813891356016662) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 125905692565667) (lf 9150593961442522431532) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1117004865827602504) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317645164718) (lf 138000118644778) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1144039658134208523) (lf 855785095410728998) (lf 1144039658134208523) (lf 1144039658134208523))))) (node (node (node (node (lf 286727) (lf 139648446742556) (lf 792726999885283370) (lf 286727)) (node (lf 15503581351) (lf 981883680853508148) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532354) (lf 1080987063388209224) (lf 113263389532354) (lf 113263389532354)) (node (lf 679987) (lf 1130522266477199422) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1035926877456089140) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 9150611997831264501844) (lf 48933972369429) (lf 48933972369429)) (node (lf 1148555360443678910) (lf 765686710423339016) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117108525670547) (lf 810733698457960476) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 1080987063388209206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 140202833862815) (lf 1130480481410842632) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227975) (lf 7305766414088694906892) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 1116987273641377836) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1080969471201968192) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 1130507970141470742) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026922976333217803) (lf 7305658338692754096160) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 873787397950718084) (lf 12080037940) (lf 104465953521726) (lf 873787397950718084)) (node (lf 101166211170440) (lf 8486367063997741006900) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906480325) (lf 1144046255204073544) (lf 15906480325) (lf 15906480325)) (node (lf 1728691) (lf 138002266128458) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 126457528238156) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 102261695397942) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070629994644) (lf 9150593986731289870426) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 8412580074508629049372) (lf 86871553228934) (lf 86871553228934)) (node (lf 4161232938) (lf 1144046255204073526) (lf 4161232938) (lf 4161232938)) (node (lf 123710025179297) (lf 1130512367248523272) (lf 123710025179297) (lf 123710025179297)) (node (lf 3252619) (lf 6494019607249497178132) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079196) (lf 1026915279751938092) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 9150566950839874437184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 58830449360938) (lf 1130514567882424352) (lf 58830449360938) (lf 58830449360938)) (node (lf 954875280248963148) (lf 891800694129475616) (lf 954875280248963148) (lf 954875280248963148)))) (node (node (node (lf 11074117765) (lf 589878) (lf 1071978769453793374) (lf 11074117765)) (node (lf 102266125508770) (lf 8265060178308352278580) (lf 102266125508770) (lf 102266125508770)) (node (lf 13893198023) (lf 1008918473831350348) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 8191020976244990836744) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 136354072559706) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 123151745351734) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 9372063002007264231514) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 5903624713299868942348) (lf 3227927) (lf 3227927))) (node (node (lf 119859250970770) (lf 954848890023739420) (lf 119859250970770) (lf 119859250970770)) (node (lf 140200686117051) (lf 1116994970222919738) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731139018789) (lf 1130500272888872972) (lf 57731139018789) (lf 57731139018789)) (node (lf 15436144742) (lf 972858890352525332) (lf 15436144742) (lf 15436144742))) (node (node (lf 15235113123) (lf 8486457131592242069548) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1116998268758081600) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 1130507971215212582) (lf 69826438324303) (lf 69826438324303)) (node (lf 1117012562409111563) (lf 972878685588357156) (lf 1117012562409111563) (lf 1117012562409111563)))) (node (node (node (lf 9740205138888510980100) (lf 123157785346106) (lf 8191246189211708604484) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 8486484157588052852788) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069697327248) (lf 8265123246295321624660) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 136905573990584) (lf 8781370829800298774536) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 981901273039798326) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083914) (lf 9371981942711529554020) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162411) (lf 7305631306099873546252) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 7527082324569524437036) (lf 4228112407) (lf 4228112407)) (node (lf 4362469408) (lf 9150611983537613340730) (lf 4362469408) (lf 4362469408)) (node (lf 61029808365607) (lf 134702523645972) (lf 61029808365607) (lf 61029808365607)) (node (lf 94565113888779) (lf 1071957876451164182) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 15369347237) (lf 8855464070661142249516) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1026937269984591944) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 1130511270421233712) (lf 1974385) (lf 1974385)) (node (lf 136348502524010) (lf 972878685722574886) (lf 136348502524010) (lf 136348502524010))))) (node (node (node (node (lf 548899) (lf 105564659515436) (lf 7969849217236121141290) (lf 548899)) (node (lf 12416508069) (lf 98963160481844) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 125351439925320) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1103490773510832196) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 14630469704) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1116991671688314932) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 9150621005030519259220) (lf 48384216547348) (lf 48384216547348)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 8264952078723155656732) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 125351439925302) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 1130485978969063432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 891789699013197836) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919820304) (lf 9150422824656682041388) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 8043699256020504772672) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1130514567211335702) (lf 66528037642341) (lf 66528037642341)) (node (lf 1026926274868150283) (lf 792721502327144480) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 2483101701) (lf 112162266251316) (lf 999906881764573252) (lf 2483101701)) (node (lf 32438747504683) (lf 918833285130944564) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 8412670172889455689804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 918839882200645686) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376022039) (lf 8855464095949909688410) (lf 6376022039) (lf 6376022039)) (node (lf 3260685) (lf 7453376393276635529224) (lf 3260685) (lf 3260685))) (node (node (lf 12550660253) (lf 954848888547246108) (lf 12550660253) (lf 12550660253)) (node (lf 12550824107) (lf 8043645209526441345082) (lf 12550824107) (lf 12550824107)) (node (lf 1859683) (lf 1130525561388253192) (lf 1859683) (lf 1859683)) (node (lf 10469212167) (lf 8781442893991406600212) (lf 10469212167) (lf 10469212167))) (node (node (lf 1335331) (lf 1116987273641525292) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8855446067257749012544) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 1130496975964553252) (lf 15906676941) (lf 15906676941)) (node (lf 1080976068271767563) (lf 972865487422292000) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 13221798021) (lf 15033172022) (lf 882809987549134910) (lf 13221798021)) (node (lf 26941055131661) (lf 9150503893848021368884) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8486529206778466173004) (lf 16040714439) (lf 16040714439)) (node (lf 139654621749478) (lf 7453160220494521352200) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 3288473609) (lf 15033253984) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 131948912115766) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930389) (lf 1035951066711900256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 6493920523659648335884) (lf 3211553) (lf 3211553))) (node (node (lf 2147721228) (lf 1008892085552283676) (lf 2147721228) (lf 2147721228)) (node (lf 140200551866527) (lf 954865382698156090) (lf 140200551866527) (lf 140200551866527)) (node (lf 57181383196708) (lf 1103490769752735756) (lf 57181383196708) (lf 57181383196708)) (node (lf 16643981323) (lf 828753600967917590) (lf 16643981323) (lf 16643981323))) (node (node (lf 55528894341157) (lf 8265123224305089069100) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 9372062987713613070400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192058063) (lf 137999850209318) (lf 132507192058063) (lf 132507192058063)) (node (lf 123154362876000) (lf 8191237164420267802660) (lf 123154362876000) (lf 123154362876000)))) (node (node (node (lf 79174032212100) (lf 131953878499386) (lf 1071964470836527172) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 9371927873127721943092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 8855419056655101018196) (lf 696403) (lf 696403)) (node (lf 2056429) (lf 8191093033839028895752) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (node (lf 3557179428) (lf 116555346772022) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967331868874) (lf 9150666049822886068324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178801) (lf 738667311682322444) (lf 3178801) (lf 3178801))) (node (node (lf 10805829783) (lf 8412526040109193527340) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 9150620990736868098106) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 1103489670777962516) (lf 127008828350631) (lf 127008828350631)) (node (lf 954862086109429812) (lf 855766399552307222) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 99517413499013) (lf 8855473077860397006892) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 1117009263874179144) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584202800) (lf 138000521297968) (lf 7584202800) (lf 7584202800)) (node (lf 98966515908636) (lf 7305766428382346068006) (lf 98966515908636) (lf 98966515908636))))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 891806191687614506) (lf 1335429)) (node (lf 12416508041) (lf 8043618184630142189620) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 126450951569480) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 1130534361507938372) (lf 2023651) (lf 2023651))) (node (node (lf 918828891648401540) (lf 868424) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226795) (lf 864793387331960886) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 1144030862041235540) (lf 119311307530437) (lf 119311307530437)) (node (lf 3285391) (lf 972878683709308936) (lf 3285391) (lf 3285391))) (node (node (lf 954862087519248530) (lf 918820090991263772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 126450951569462) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530023070) (lf 1130494775062216712) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162463) (lf 675621314945531924) (lf 3162463) (lf 3162463))) (node (node (lf 123705863954589) (lf 8043645201829859950636) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181763) (lf 8486457142587358347328) (lf 42336097181763) (lf 42336097181763)) (node (lf 13282196226605860044900) (lf 1130493677161185312) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 112159246352456) (lf 101165808025632) (lf 112159246352456) (lf 112159246352456)))) (node (node (node (lf 4630618117) (lf 125356405981236) (lf 108864000032838) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1026919677798449204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7305541231908302716936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 131955623329876) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 1026926274868150326) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 8855473103149164445786) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 8781541966586139164680) (lf 3244303) (lf 3244303))) (node (node (lf 14698373277) (lf 1116978477548503068) (lf 14698373277) (lf 14698373277)) (node (lf 69823350956091) (lf 9150449853951027707962) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 1130484879725854732) (lf 15504023779) (lf 15504023779)) (node (lf 12482723851) (lf 7305766418486741418004) (lf 12482723851) (lf 12482723851))) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 8855464081656258527296) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999)) (node (lf 1008922873824018516) (lf 828755800930730020) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 319495) (lf 16107044918) (lf 8781541996272953114686) (lf 319495)) (node (lf 26391299309580) (lf 8412670159695316156468) (lf 26391299309580) (lf 26391299309580)) (node (lf 16175079631) (lf 9371972922318135263308) (lf 16175079631) (lf 16175079631)) (node (lf 8121139304) (lf 6051252706886319079432) (lf 8121139304) (lf 8121139304))) (node (node (lf 11879456909) (lf 126459138850916) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 981896874993221686) (lf 3691421747) (lf 3691421747)) (node (lf 16644776148) (lf 1117015860944126048) (lf 16644776148) (lf 16644776148)) (node (lf 3195173) (lf 7305577262904345001996) (lf 3195173) (lf 3195173))) (node (node (lf 10805813389) (lf 9150611967044938924060) (lf 10805813389) (lf 10805813389)) (node (lf 9371810785588751483038) (lf 8486484160886587736122) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 137998105378828) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1026906486007955484) (lf 7969786155846221561878) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 10773348927598900822020) (lf 9150566939844758159404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 1026932871938015304) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452495) (lf 1130507971483648042) (lf 140203773452495) (lf 140203773452495)) (node (lf 125351439925259) (lf 999889284209819684) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 1155085) (lf 112163071557696) (lf 999907975907491910) (lf 1155085)) (node (lf 1433647) (lf 8855446060660679245876) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 8486511196778003169364) (lf 745555) (lf 745555)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1466515) (lf 7527046286976412385308) (lf 1466515) (lf 1466515)) (node (lf 101716973740197) (lf 1008926169741606966) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523620447) (lf 1117019159479009382) (lf 8523620447) (lf 8523620447)) (node (lf 3309873) (lf 765688909446594572) (lf 3309873) (lf 3309873))) (node (node (lf 1564831) (lf 94562832269356) (lf 1564831) (lf 1564831)) (node (lf 106115221553312) (lf 9150666026733141884986) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720846534) (lf 1103512760522489876) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 105557411676171) (lf 8191246163922941165590) (lf 105557411676171) (lf 105557411676171))) (node (node (lf 8412526040113556504708) (lf 1116987273641803820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 1035947767908483144) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 138001998348358) (lf 16175194289) (lf 16175194289)) (node (lf 112160655638556) (lf 7453376409769309945894) (lf 112160655638556) (lf 112160655638556)))))) (node (node (node (node (node (lf 155653) (lf 10469851164) (lf 999890383721447462) (lf 155653)) (node (lf 88859811120685952352403462) (lf 98960878780468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1026943867054456904) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899))) (node (node (lf 81000833945388945089052676) (lf 126456722931776) (lf 999917871512141912) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 8855464075059188760628) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 6494019600652427411464) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10182836931262867980292) (lf 8855211860285916020764) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319124) (lf 1144034160575987766) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195727) (lf 1144046255204073578) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 891813890684928012) (lf 3342661) (lf 3342661))) (node (node (lf 1318945) (lf 1026915279751790636) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1008911876090298432) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1130496975025029142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 139646432886795) (lf 7305649331493499338784) (lf 139646432886795) (lf 139646432886795)))) (node (node (node (lf 1335443) (lf 131952938975276) (lf 891809490222497840) (lf 1335443)) (node (lf 828759099600830600) (lf 8043645206227906461748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871749) (lf 136347495776328) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056371) (lf 138001997692998) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 119860458373196) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 1008908577555300406) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 8486511200076538052698) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 855758702970912776) (lf 3227913) (lf 3227913))) (node (node (lf 3691241495) (lf 8412553052910864777244) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 136347495776310) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 1130507969201946632) (lf 53332622901280) (lf 53332622901280)) (node (lf 3285391) (lf 6493992585651732906004) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454609) (lf 954857684640268332) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 8486484164185122619456) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320979018) (lf 1130507970812559392) (lf 60480320979018) (lf 60480320979018)) (node (lf 9060565064) (lf 8191237162221244547104) (lf 9060565064) (lf 9060565064)))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 118759604682840) (lf 11074084997)) (node (lf 837765199746654370) (lf 1144013269854912564) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695943) (lf 8855419052257054507084) (lf 1695943) (lf 1695943)) (node (lf 8523800631) (lf 7010429355525432049672) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 112155286896694) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 1144034160576118874) (lf 8120967257) (lf 8120967257)) (node (lf 3195157) (lf 999873891047030792) (lf 3195157) (lf 3195157))) (node (node (lf 119857371906194) (lf 9371864809538799108124) (lf 119857371906194) (lf 119857371906194)) (node (lf 96114251527134608856825886) (lf 1008908577555415098) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 1103473177566429196) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 14630838362) (lf 8191246162823429537812) (lf 14630838362) (lf 14630838362))) (node (node (lf 12013854883) (lf 8043735273822407524396) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 9150620994035402981440) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574823) (lf 1130500274633703462) (lf 69826572574823) (lf 69826572574823)) (node (lf 1080983766396960858) (lf 7969786163542802956324) (lf 1080983766396960858) (lf 1080983766396960858)))) (node (node (node (lf 1630343) (lf 112162668904506) (lf 999903577860980798) (lf 1630343)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429406412) (lf 1144026463994724428) (lf 131956429406412) (lf 131956429406412)) (node (lf 136905708437688) (lf 7453205256490795139080) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879587985) (lf 15435907174) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1080976068271767606) (lf 12148170915) (lf 12148170915)) (node (lf 6308978770) (lf 1035953265735155812) (lf 6308978770) (lf 6308978770)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 1144000075715657756) (lf 2214846487) (lf 2214846487)) (node (lf 4362584112) (lf 8486529196882861523002) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 1130494775867523092) (lf 61029942616135) (lf 61029942616135)) (node (lf 981879282806915079) (lf 972878684648833046) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 125906229436579) (lf 9371954890327439704108) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1144026463994478664) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788145326) (lf 1130534359763107882) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 126452897759334) (lf 882806693175001126) (lf 126452897759334) (lf 126452897759334))))) (node (node (node (node (lf 286731) (lf 98967589650476) (lf 972878685991010346) (lf 286731)) (node (lf 127005338427555) (lf 1008905279020384308) (lf 127005338427555) (lf 127005338427555)) (node (lf 119860593524939) (lf 1117015860944044104) (lf 119860593524939) (lf 119860593524939)) (node (lf 64877763379250) (lf 1130525565012131902) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112711552868493) (lf 139650862661696) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8855473082258443518004) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 9371972926716181774420) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148555360443547838) (lf 7305703361494888349704) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 117110136283283) (lf 810733699665920028) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 1117015860944044086) (lf 34638307680295) (lf 34638307680295)) (node (lf 140202699612367) (lf 1103463281693196296) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293511) (lf 8191210129628363997196) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293649) (lf 1144008871808253996) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 1116998268757803072) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1130511268676403222) (lf 66528037642343) (lf 66528037642343)) (node (lf 105562176553024) (lf 7305676353091263610912) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 1089541) (lf 102266661453876) (lf 1071961177267748926) (lf 1089541)) (node (lf 101166882275464) (lf 864790091615698996) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758931085) (lf 1144050653250650184) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 1130534361910591562) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 136353133035596) (lf 647199) (lf 647199)) (node (lf 62126769446929) (lf 1116994970222805046) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376071239) (lf 9371954915616207143002) (lf 6376071239) (lf 6376071239)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))) (node (node (lf 10134634630) (lf 864776897476165660) (lf 10134634630) (lf 10134634630)) (node (lf 3959832618) (lf 1144050653250650166) (lf 3959832618) (lf 3959832618)) (node (lf 15101321377) (lf 1130514566271811592) (lf 15101321377) (lf 15101321377)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 8265006124671624773776) (lf 1035922479140896812) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289283) (lf 9371927879724791709760) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 1130525562998865952) (lf 16175177957) (lf 16175177957)) (node (lf 1026932874287022156) (lf 8781541979780278698016) (lf 1026932874287022156) (lf 1026932874287022156)))) (node (node (node (lf 13221601413) (lf 13690830902) (lf 130854232637544) (lf 13221601413)) (node (lf 102266259726498) (lf 8412634130898297126964) (lf 102266259726498) (lf 102266259726498)) (node (lf 14966972619) (lf 8855446073854818779212) (lf 14966972619) (lf 14966972619)) (node (lf 17114800375) (lf 666607518621007880) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 139652607492186) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 125351037042742) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 8486529217773582450784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 6051198665889813790732) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 1144016568389795898) (lf 140200686117039) (lf 140200686117039)) (node (lf 57181383442500) (lf 138001058463756) (lf 57181383442500) (lf 57181383442500)) (node (lf 15435874315) (lf 999880488116797460) (lf 15435874315) (lf 15435874315))) (node (node (lf 8338730055520019054755) (lf 954857686116761644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912811079) (lf 1144019866924957760) (lf 6912811079) (lf 6912811079)) (node (lf 69826438324271) (lf 1130512369261789222) (lf 69826438324271) (lf 69826438324271)) (node (lf 1144034161180262490) (lf 101166076461092) (lf 1144034161180262490) (lf 1144034161180262490)))) (node (node (node (lf 9740205138888510980100) (lf 125356808634426) (lf 891820485338775620) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 981883681927544884) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429406352) (lf 8412697198885266473044) (lf 131956429406352) (lf 131956429406352)) (node (lf 2089211) (lf 6272631650169745866760) (lf 2089211) (lf 2089211))) (node (node (lf 1543675923) (lf 16107044970) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 1008922871206674486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14967070931) (lf 1080989262411546724) (lf 14967070931) (lf 14967070931)) (node (lf 3195179) (lf 720652913172807692) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 7822230229749414133804) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 9371972912422530613306) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 138001058529300) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116987274648551468) (lf 7305766419586253045782) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 12148056197) (lf 9150611975841031946284) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 1035944469373550664) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 1130512369932877872) (lf 62129856913457) (lf 62129856913457)) (node (lf 139647037456490) (lf 999900283486847014) (lf 139647037456490) (lf 139647037456490))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543314476) (lf 8191210146121038413866) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 1116991671687888948) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 1080989262411497544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 15033172040) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1144013269855191092) (lf 12819243183) (lf 12819243183)) (node (lf 396363501956268052) (lf 9371981933915436531796) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 8412526031313100505116) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161687) (lf 1080989262411497526) (lf 65425170161687) (lf 65425170161687)) (node (lf 1144037465621479582) (lf 1130491476527284232) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244363) (lf 999876090070286348) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516225552) (lf 9371783753541599313964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 9371864829330008408128) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 1130525562327777302) (lf 62129454227529) (lf 62129454227529)) (node (lf 105560230330375) (lf 855785095008075808) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 4630585349) (lf 116560312827956) (lf 107764488405060) (lf 4630585349)) (node (lf 58827026571307) (lf 954862082686779444) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 8486457149184428113996) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 6051162634893771505672) (lf 2007221) (lf 2007221))) (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 954868679756480566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375923735) (lf 9150612001129799385178) (lf 6375923735) (lf 6375923735)) (node (lf 3293453) (lf 7969885227341442498568) (lf 3293453) (lf 3293453))) (node (node (lf 14698143901) (lf 981870486714122268) (lf 14698143901) (lf 14698143901)) (node (lf 1126004372998078634) (lf 8412580091001303466042) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 137997836943368) (lf 6913040483) (lf 6913040483)) (node (lf 10470088732) (lf 882806691967041556) (lf 10470088732) (lf 10470088732))) (node (node (lf 2617548835) (lf 1144008871808401452) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 9150593972437638709312) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 1130500274499485732) (lf 15906676909) (lf 15906676909)) (node (lf 1117004866834595916) (lf 999887085186564128) (lf 1117004866834595916) (lf 1117004866834595916)))) (node (node (node (lf 1105927) (lf 15301640246) (lf 7969885257028256448574) (lf 1105927)) (node (lf 24741897609229) (lf 9371864822732938641460) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1026932872340865100) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 131956428636256) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 136347495497782) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007636) (lf 8855473106447699329120) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244321) (lf 828743704692031500) (lf 3244321) (lf 3244321))) (node (node (lf 1946320908) (lf 9150593952646429409308) (lf 1946320908) (lf 1946320908)) (node (lf 864796144299262110) (lf 8855392020763685584954) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 1130512367516958732) (lf 125909316706469) (lf 125909316706469)) (node (lf 17046757502) (lf 7305676347593705472022) (lf 17046757502) (lf 17046757502))) (node (node (lf 55528357404677) (lf 8486484153190006341676) (lf 55528357404677) (lf 55528357404677)) (node (lf 126457193447558) (lf 954875276826345544) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192058031) (lf 1130534359494672422) (lf 132507192058031) (lf 132507192058031)) (node (lf 1117015861950873696) (lf 8191246171619522560036) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 106507) (lf 136351925076026) (lf 8781560015069509140550) (lf 106507)) (node (lf 1062946280693907596) (lf 8412724202890844700724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 9150566961834990714964) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 738665112659066888) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 139654083887216) (lf 14161191059) (lf 14161191059)) (node (lf 3557179412) (lf 1080980466318344246) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 9372026978707803340900) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 8486313016404165951532) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272048) (lf 9371981919621785370682) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941351) (lf 1103490770289606676) (lf 135805726941351) (lf 135805726941351)) (node (lf 1026919680147488820) (lf 7305793441184017317910) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 125906229502117) (lf 9150620983040286703660) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1144030862041055304) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584153648) (lf 1130534360165761072) (lf 7584153648) (lf 7584153648)) (node (lf 10469425180) (lf 7969849215037097885734) (lf 10469425180) (lf 10469425180))))) (node (node (node (node (lf 1597573) (lf 123156845821996) (lf 972878686393663536) (lf 1597573)) (node (lf 12416589989) (lf 8412553066105004310580) (lf 12416589989) (lf 12416589989)) (node (lf 5167939596) (lf 1080990361923141704) (lf 5167939596) (lf 5167939596)) (node (lf 2023635) (lf 1130514570432561222) (lf 2023635) (lf 2023635))) (node (node (lf 918828892453732493) (lf 16107044936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452267) (lf 102259413696566) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 9150666041026793046100) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293443) (lf 101164197412872) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 954848888547098652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 1080990361923141686) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 1130496974085505032) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454623) (lf 864785693569187884) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 954868681233039424) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282160193960349040712) (lf 1130494776672829472) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 116553870278663) (lf 7305766425083811184672) (lf 116553870278663) (lf 116553870278663)))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 1071965575314260038) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1035926877187407924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 9371900864724097204300) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 7453115184498247565320) (lf 991351) (lf 991351))) (node (node (lf 1433735) (lf 136353669906516) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 1035933474257109046) (lf 12953460911) (lf 12953460911)) (node (lf 6510288981) (lf 9150621008329054142554) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 7969903241739952013320) (lf 3260687) (lf 3260687))) (node (node (lf 12550660243) (lf 8412634117704157593628) (lf 12550660243) (lf 12550660243)) (node (lf 35738356211759) (lf 9371810782835944980538) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 1103464381473275916) (lf 15369789635) (lf 15369789635)) (node (lf 1105992) (lf 855765300040679444) (lf 1105992) (lf 1105992))) (node (node (lf 11476967587) (lf 8486421102795223040044) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 9150611986836148224064) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 1130514568150859812) (lf 62129856929895) (lf 62129856929895)) (node (lf 1026937272333533268) (lf 7305676355290286866468) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 581639) (lf 16643981366) (lf 7969903271426765963326) (lf 581639)) (node (lf 24741830492172) (lf 8486457135990288580660) (lf 24741830492172) (lf 24741830492172)) (node (lf 16175079629) (lf 9150621000632472748108) (lf 16175079629) (lf 16175079629)) (node (lf 8121139288) (lf 6272613635771236352008) (lf 8121139288) (lf 8121139288))) (node (node (lf 1187981) (lf 15301689444) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 1008918473160097846) (lf 3959857203) (lf 3959857203)) (node (lf 16644833497) (lf 1144037459111002208) (lf 16644833497) (lf 16644833497)) (node (lf 3227941) (lf 7453151215494289850380) (lf 3227941) (lf 3227941))) (node (node (lf 10537312397) (lf 9371972895929856196636) (lf 10537312397) (lf 10537312397)) (node (lf 1144019871287591070) (lf 981886980462428218) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1099004218327990436) (lf 1130534357749841932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 85770967531548) (lf 792716004769005590) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 11611185315) (lf 9371927868729675431980) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1035940071326974024) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 1130512369530224682) (lf 140203773452463) (lf 140203773452463)) (node (lf 1080989263955099748) (lf 828755801064947750) (lf 1080989263955099748) (lf 1080989263955099748)))) (node (node (node (lf 42334217707533) (lf 116561118134336) (lf 8781650087062056714310) (lf 42334217707533)) (node (lf 3288719403) (lf 9150593965840568942644) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1008922871877861460) (lf 14698586323) (lf 14698586323)) (node (lf 69826908110942) (lf 7305658325498614562824) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1728659) (lf 7822194192156302082076) (lf 1728659) (lf 1728659)) (node (lf 101716973740181) (lf 1035947767908483126) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701855) (lf 9150666050922397696102) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162431) (lf 7305703363693911605260) (lf 3162431) (lf 3162431))) (node (node (lf 1826975) (lf 918828887084285996) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 9372062984415078187066) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 1130534358286712852) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9060286518) (lf 891795196571336726) (lf 9060286518) (lf 9060286518))) (node (node (lf 1368103) (lf 1144008871808679980) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 119853881704520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177905) (lf 138002266783818) (lf 16175177905) (lf 16175177905)) (node (lf 116558702215196) (lf 8191246172719034187814) (lf 116558702215196) (lf 116558702215196)))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 7305703380186586021930) (lf 286725)) (node (lf 11745419427) (lf 918833285130797108) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 1035951066443415624) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 1130512370872401982) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 12885770304) (lf 8781650096957661364312) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 9150611980239078457396) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 1026937270387376212) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203773386943) (lf 7305676339897124077576) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182981046450943836164) (lf 9150359765465805717532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002839869819446395028) (lf 1035951066443415606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862875) (lf 1144050653250650218) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162439) (lf 972878683977744396) (lf 3162439) (lf 3162439))) (node (node (lf 35736342732817) (lf 1035922479140749356) (lf 35736342732817) (lf 35736342732817)) (node (lf 13624713411) (lf 1026926274868215872) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 1130500273559961622) (lf 62129454243941) (lf 62129454243941)) (node (lf 864793387331960843) (lf 738678306798600224) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 1597587) (lf 136350985551916) (lf 891817192172601406) (lf 1597587)) (node (lf 101166882275492) (lf 8265006135112823734324) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 139646433312840) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130534361642156102) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 123158993305676) (lf 385035) (lf 385035)) (node (lf 62125695688749) (lf 1026922976333217846) (lf 62125695688749) (lf 62125695688749)) (node (lf 9002984002601856041108) (lf 1008926170412744794) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 8781505937789120135176) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 837755299711893532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820293674) (lf 139646433312822) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510280736) (lf 1130511267736879112) (lf 6510280736) (lf 6510280736)) (node (lf 3309935) (lf 7453223277486374420500) (lf 3309935) (lf 3309935))) (node (node (lf 864779649745649808) (lf 981879282807144492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 981890278997311552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320978986) (lf 1103490771094913056) (lf 60480320978986) (lf 60480320978986)) (node (lf 131950455947336) (lf 882793494874718240) (lf 131950455947336) (lf 131950455947336)))) (node (node (node (lf 13221568645) (lf 12482723894) (lf 1071975470918910040) (lf 13221568645)) (node (lf 95669055742114) (lf 7822338320538517733428) (lf 95669055742114) (lf 95669055742114)) (node (lf 1827023) (lf 9150566957436944203852) (lf 1827023) (lf 1827023)) (node (lf 974951) (lf 7305577260705321746440) (lf 974951) (lf 974951))) (node (node (lf 927837191354318982) (lf 14630600794) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686381) (lf 116553870278710) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 9150666044325327929434) (lf 8120901705) (lf 8120901705)) (node (lf 3227925) (lf 1071931485487693832) (lf 3227925) (lf 3227925))) (node (node (lf 119859250970780) (lf 8412670146501176623132) (lf 119859250970780) (lf 119859250970780)) (node (lf 106115691405487) (lf 1026922976333332538) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 15033491552) (lf 891794097059708948) (lf 15033491552) (lf 15033491552))) (node (node (lf 15235080355) (lf 8265096202707324796972) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 9371981922920320254016) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 134702523793446) (lf 69826438324327) (lf 69826438324327)) (node (lf 1080983764853276683) (lf 792723701350400036) (lf 1080983764853276683) (lf 1080983764853276683)))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1071961172301643838) (lf 1122313)) (node (lf 130303739125925) (lf 8265123228703135580212) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159128408208) (lf 9372026965513663807564) (lf 123159128408208) (lf 123159128408208)) (node (lf 1121531563521802424) (lf 8191075019440519381000) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1319057) (lf 131956831289446) (lf 1319057) (lf 1319057)) (node (lf 12148170899) (lf 1117004865827602486) (lf 12148170899) (lf 12148170899)) (node (lf 6308978762) (lf 8855473108646722584676) (lf 6308978762) (lf 6308978762)) (node (lf 3309863) (lf 6124994649384040972300) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 4362584096) (lf 1026922976736215098) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 1130496974890811412) (lf 61029942616103) (lf 61029942616103)) (node (lf 981879285827190828) (lf 999900282413105174) (lf 981879285827190828) (lf 981879285827190828))) (node (node (lf 12148121765) (lf 8486529189186280128556) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 981901273039798344) (lf 57730333745221) (lf 57730333745221)) (node (lf 9372026984762097385646) (lf 138001058758704) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 1117019160485757030) (lf 891813892429758502) (lf 1117019160485757030) (lf 1117019160485757030))))) (node (node (node (node (lf 548875) (lf 11543167020) (lf 101166479114282) (lf 548875)) (node (lf 1035923583015338118) (lf 1026919677798301748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860459299010) (lf 1144037459110920264) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023669) (lf 138001460822078) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 13690830920) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 9150620987438333214772) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1035944469642133588) (lf 48933972254741) (lf 48933972254741)) (node (lf 1148555359906676926) (lf 7969786148149640167432) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99516339626117) (lf 7527082315773431414812) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680279) (lf 1144037459110920246) (lf 34638307680279) (lf 34638307680279)) (node (lf 140202699612319) (lf 1130484879457419272) (lf 140202699612319) (lf 140202699612319)) (node (lf 3342663) (lf 7305793435686459179020) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808796176) (lf 8043618180232095678508) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 1144019866924679232) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 1103490770423824406) (lf 62129454243913) (lf 62129454243913)) (node (lf 918839882200645643) (lf 765699904562872352) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 872488965) (lf 105565196386356) (lf 891820490707484740) (lf 872488965)) (node (lf 101166882259080) (lf 8855301945472603127860) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480269) (lf 8043735291414593568844) (lf 15906480269) (lf 15906480269)) (node (lf 2040053) (lf 138003608305758) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 139651667968076) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 1144016568389681206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376071191) (lf 8486529214475047567450) (lf 6376071191) (lf 6376071191)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 10604437638) (lf 9150449837458353291292) (lf 10604437638) (lf 10604437638)) (node (lf 12819325107) (lf 864793387868880954) (lf 12819325107) (lf 12819325107)) (node (lf 15101272225) (lf 1103500665089097736) (lf 15101272225) (lf 15101272225)) (node (lf 3219847) (lf 7453277320681902964756) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453079184) (lf 94565114118188) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 8412724209487914467392) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 137999447556128) (lf 16175177933) (lf 16175177933)) (node (lf 1026932871938015243) (lf 909815092638990368) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 11074183301) (lf 14227767350) (lf 7969876249829001691198) (lf 11074183301)) (node (lf 1417261) (lf 8486421107193269551156) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 125359358771296) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 126450682888246) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 1026943867457142880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 6124985642184786214924) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 9371900838335818137628) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 8265096210403906191418) (lf 140200686117023) (lf 140200686117023)) (node (lf 57181383442468) (lf 1103486371706159116) (lf 57181383442468) (lf 57181383442468)) (node (lf 16107233392) (lf 7305631311597431685142) (lf 16107233392) (lf 16107233392))) (node (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9150666030031676768320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 1130514568285077542) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026943869403299936) (lf 1071957877390688292) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 1188989884648439812) (lf 126456320278586) (lf 972885278631592004) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 8855419039062914973748) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429389968) (lf 8486484175180238897236) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056411) (lf 6493992579054663139336) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 16643981418) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1026937269984591926) (lf 1482805) (lf 1482805)) (node (lf 14967070923) (lf 1117018059967381604) (lf 14967070923) (lf 14967070923)) (node (lf 3244331) (lf 7305649320498383061004) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 8043591158634331406380) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1035930175990972474) (lf 106115691389089) (lf 106115691389089)) (node (lf 4353927054535982596166) (lf 1103486372243030036) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 1144008871808172039) (lf 7969849206241004863510) (lf 1144008871808172039) (lf 1144008871808172039))) (node (node (lf 15369412773) (lf 9371972904725949218860) (lf 15369412773) (lf 15369412773)) (node (lf 396356904081195016) (lf 116555346772040) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 7584202856) (lf 1130514568956166192) (lf 7584202856) (lf 7584202856)) (node (lf 1117024658043895920) (lf 101166210678822) (lf 1117024658043895920) (lf 1117024658043895920))))) (node (node (node (node (lf 1106053) (lf 112161729380396) (lf 8781505956480817807402) (lf 1106053)) (node (lf 12416589991) (lf 1144013269854765108) (lf 12416589991) (lf 12416589991)) (node (lf 5167988804) (lf 1117018059967332424) (lf 5167988804) (lf 5167988804)) (node (lf 2007219) (lf 1103500669115629636) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523460) (lf 15301640264) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040468655) (lf 9150666023434607001652) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 1080980466318524500) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227907) (lf 891813890416492552) (lf 3227907) (lf 3227907))) (node (node (lf 810733704834072708) (lf 810733701947621404) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 531458844581576742) (lf 1117018059967332406) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 9371954918371161129118) (lf 1130493675550572552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342667) (lf 7305586274501646270484) (lf 3342667) (lf 3342667))) (node (node (lf 10625756967207516209168) (lf 864785691287486508) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 8338874188302428700867) (lf 8043735284817523802176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 137998776467478) (lf 66527500738633) (lf 66527500738633)) (node (lf 1116998269764829248) (lf 891813892027105312) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1409392645) (lf 119858847760436) (lf 972886383511928902) (lf 1409392645)) (node (lf 58827831877675) (lf 981883680853655604) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 954875278302806092) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 981890277923356726) (lf 11879702701) (lf 11879702701)) (node (lf 7986536471) (lf 9371972930014716657754) (lf 7986536471) (lf 7986536471)) (node (lf 3162383) (lf 8191246156226359771144) (lf 3162383) (lf 3162383))) (node (node (lf 12550643859) (lf 1026906483658915868) (lf 12550643859) (lf 12550643859)) (node (lf 1564735) (lf 8486367067296275890234) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130534357481406472) (lf 7181475939) (lf 7181475939)) (node (lf 12080021515) (lf 891813891221798932) (lf 12080021515) (lf 12080021515))) (node (node (lf 2885984291) (lf 7822338316140471222316) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 9371954901322555981888) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 138001058660388) (lf 15906480301) (lf 15906480301)) (node (lf 1144026464598868044) (lf 1071944679627227168) (lf 1144026464598868044) (lf 1144026464598868044)))) (node (node (node (lf 73735) (lf 15435874358) (lf 8191246185913173721150) (lf 73735)) (node (lf 26941055082509) (lf 8043735278220454035508) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190349) (lf 8855464088253328293964) (lf 15101190349) (lf 15101190349)) (node (lf 66528440295513) (lf 8191029983444245594120) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9731940489) (lf 136354475212896) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 139646433034294) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15034163412) (lf 9371981940512506298464) (lf 15034163412) (lf 15034163412)) (node (lf 3277089) (lf 7010429357724455305228) (lf 3277089) (lf 3277089))) (node (node (lf 17594132365324) (lf 8486529180390187106332) (lf 17594132365324) (lf 17594132365324)) (node (lf 1144019871287689390) (lf 9150539925943575281722) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 130307497435301) (lf 1130514566540247052) (lf 130307497435301) (lf 130307497435301)) (node (lf 85770967105564) (lf 7969759134248457289750) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 10773132750418740527108) (lf 981879283881033772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663250566) (lf 981896874993221704) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203907735759) (lf 1130500274902138922) (lf 140203907735759) (lf 140203907735759)) (node (lf 1144037459110920199) (lf 891802893152731172) (lf 1144037459110920199) (lf 1144037459110920199)))) (node (node (node (lf 352267) (lf 139650460008506) (lf 8191327255104513048646) (lf 352267)) (node (lf 1062944631225090188) (lf 8486511179185817124916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 9371927890719907987540) (lf 5704933443) (lf 5704933443)) (node (lf 16779215084) (lf 8781388844198808289288) (lf 16779215084) (lf 16779215084))) (node (node (lf 1237139) (lf 139654620758136) (lf 1237139) (lf 1237139)) (node (lf 29140413874196) (lf 1117009263874179126) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338139) (lf 9372063007504822370404) (lf 6510338139) (lf 6510338139)) (node (lf 3244337) (lf 7305676342096147333132) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 810742498040643628) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272032) (lf 1116994970223198266) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 1130514567077117972) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965107064884) (lf 882787997316579350) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 125905692565637) (lf 9371981911925203976236) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174300739) (lf 1008926169741606984) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194349) (lf 138001461477438) (lf 16175194349) (lf 16175194349)) (node (lf 105563585773596) (lf 855775195645329446) (lf 105563585773596) (lf 105563585773596))))) (node (node (node (node (lf 1204359) (lf 125355869110316) (lf 7969849220534656024624) (lf 1204359)) (node (lf 11879620745) (lf 837768493851426868) (lf 11879620745) (lf 11879620745)) (node (lf 13758980293) (lf 1117019159478976584) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 1103500669249847366) (lf 2023603) (lf 2023603))) (node (node (lf 918828892453707908) (lf 16643981384) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819226791) (lf 918836583665713206) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 9372026969911710318676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 1026906483658768412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 1117019159478976566) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 1130500272620437512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3228009) (lf 7969714097152671875092) (lf 3228009) (lf 3228009))) (node (node (lf 106113677893777) (lf 8855301941074556616748) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 1130496975696117792) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 116557292929096) (lf 855771897110446112) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 4630683653) (lf 12080463924) (lf 972888582535184458) (lf 4630683653)) (node (lf 102816082665643) (lf 98963160629300) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731143) (lf 8265123241897275113548) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 630578721601978376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 139652204838996) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 105560230330422) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 9371981937213971415130) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455))) (node (node (lf 14698373279) (lf 8486421093999130017820) (lf 14698373279) (lf 14698373279)) (node (lf 35738356211743) (lf 918836583665827898) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 1130485979237498892) (lf 15369789603) (lf 15369789603)) (node (lf 13690830855) (lf 7305793440084505690132) (lf 13690830855) (lf 13690830855))) (node (node (lf 12013838499) (lf 918828889097732140) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 9371972915721065496640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574827) (lf 1130525563267301412) (lf 69826572574827) (lf 69826572574827)) (node (lf 116557293109332) (lf 7969759141945038684196) (lf 116557293109332) (lf 116557293109332)))) (node (node (node (lf 1122439) (lf 17046683702) (lf 8191327250706466537534) (lf 1122439)) (node (lf 26391299260428) (lf 954862084163272756) (lf 26391299260428) (lf 26391299260428)) (node (lf 15101173905) (lf 9371981929517390020684) (lf 15101173905) (lf 15101173905)) (node (lf 8121024600) (lf 6493974564656153624584) (lf 8121024600) (lf 8121024600))) (node (node (lf 10805715081) (lf 131956697071716) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 1026932871938015286) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 9150666047623862812768) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 1035913683316555804) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019321196232862) (lf 8855419042361449857082) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074083391570215076) (lf 1130485979774369812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116978478555529244) (lf 855785094336987158) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12148056227) (lf 1008900881645305900) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 112157300195400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788341966) (lf 1130514568553513002) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 1080989262411497483) (lf 828759099599880230) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 42333143932933) (lf 119859653066816) (lf 1071965570348154950) (lf 42333143932933)) (node (lf 3288719399) (lf 9371954894725486215220) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8855446078252865290324) (lf 14295916739) (lf 14295916739)) (node (lf 69826908110910) (lf 8191102041038283653128) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 119853881704502) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523604059) (lf 9372026979807314968678) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 954857684640120876) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 918839882200711232) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 1130491477466808342) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 119855827861558) (lf 909809595080851478) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 10846928735012479320070) (lf 9150666019036560490540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1080983764853276744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 138003206307928) (lf 132507124990128) (lf 132507124990128)) (node (lf 119857237147676) (lf 891803992664358950) (lf 119857237147676) (lf 119857237147676)))))) (node (node (node (node (node (lf 548869) (lf 136349911810076) (lf 7969786166841337839658) (lf 548869)) (node (lf 15503515811) (lf 954862082686631988) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300482) (lf 123152416637000) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 131954281152576) (lf 1071978764487688286) (lf 95118293082253)) (node (lf 7449468971) (lf 9371972909123995729972) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 1148555360443678942) (lf 7969759126551875895304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516339626131) (lf 9371720694350722990108) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 123152416636982) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862863) (lf 9372063014101892137072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211591) (lf 101164465848332) (lf 3211591) (lf 3211591))) (node (node (lf 53328528777233) (lf 94565113970732) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 105560230395968) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 138001058545686) (lf 66527500755045) (lf 66527500755045)) (node (lf 918836583665713163) (lf 828753601639006240) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 1597603) (lf 139649520484396) (lf 972881985465417790) (lf 1597603)) (node (lf 96768164659336) (lf 8412580087702768582708) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871693) (lf 1117024657037197384) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 1130525565817438282) (lf 1859763) (lf 1859763))) (node (node (lf 647179) (lf 125358016593996) (lf 647179) (lf 647179)) (node (lf 62126769446957) (lf 1035930175722176566) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 8855446081551400173658) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 7822284264148849655836) (lf 86871553228934) (lf 86871553228934)) (node (lf 4161232946) (lf 1117024657037197366) (lf 4161232946) (lf 4161232946)) (node (lf 15101321433) (lf 1103490769484300296) (lf 15101321433) (lf 15101321433)) (node (lf 3342703) (lf 828753600833699860) (lf 3342703) (lf 3342703))) (node (node (lf 1008894837821505680) (lf 1008900880974020652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 8855419045659984740416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 60480320782378) (lf 1130512368859136032) (lf 60480320782378) (lf 60480320782378)) (node (lf 136348502523976) (lf 7453376406470775062560) (lf 136348502523976) (lf 136348502523976)))) (node (node (node (lf 10000375941) (lf 12885426230) (lf 122058139566174) (lf 10000375941)) (node (lf 102266259734699) (lf 8043699249423435006004) (lf 102266259734699) (lf 102266259734699)) (node (lf 1958095) (lf 9371927886321861476428) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 7969660047360073564168) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 119852807815222) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 9372026973210245202010) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 5534689831825006821388) (lf 3162391) (lf 3162391))) (node (node (lf 119859250954386) (lf 8486457122796149047324) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115691405471) (lf 1035930175722291258) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264581) (lf 1130496974353940492) (lf 57731139264581) (lf 57731139264581)) (node (lf 15301927012) (lf 7969903248337021779988) (lf 15301927012) (lf 15301927012))) (node (node (lf 12013887651) (lf 8412670155297269645356) (lf 12013887651) (lf 12013887651)) (node (lf 4899528771) (lf 1080969471202246720) (lf 4899528771) (lf 4899528771)) (node (lf 61030076833839) (lf 138001058676774) (lf 61030076833839) (lf 61030076833839)) (node (lf 1117012562409111559) (lf 909828290805055524) (lf 1117012562409111559) (lf 1117012562409111559)))) (node (node (node (lf 1188959098322862084) (lf 119859250413626) (lf 7969885260326791331908) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 8412697181293080428596) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955221430416) (lf 9372062994310682837068) (lf 131955221430416) (lf 131955221430416)) (node (lf 1121531563521802424) (lf 720650714149552136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1450129) (lf 136354877866086) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 1144026463994478646) (lf 12550824099) (lf 12550824099)) (node (lf 6107578442) (lf 9150621013826612281444) (lf 6107578442) (lf 6107578442)) (node (lf 3326247) (lf 7305586270103599759372) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 810742495758942252) (lf 6375612447) (lf 6375612447)) (node (lf 35738289045536) (lf 8855464078357723643962) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273252903) (lf 1130500273425743892) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026915279751708683) (lf 101165136936982) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 11611185285) (lf 1026915280154820652) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1008922871206674504) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 1130507971886301232) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 131950455947370) (lf 909828290939273254) (lf 131950455947370) (lf 131950455947370))))) (node (node (node (node (lf 286739) (lf 102266124582956) (lf 7231979454286396899370) (lf 286739)) (node (lf 11879637157) (lf 1035926877187260468) (lf 11879637157) (lf 11879637157)) (node (lf 119860593516738) (lf 1035953265466703944) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056437) (lf 1130534361105285182) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 14227767368) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1080962874132480052) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547396) (lf 8855473099850629562452) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162371) (lf 792708308187611144) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 7822230220953321111580) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 1035953265466703926) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144037465621479630) (lf 1103464381204840456) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162443) (lf 882782499758440460) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 837764095804915756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 7822338327135587500096) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 1130512368188047382) (lf 66527500755017) (lf 66527500755017)) (node (lf 981890280943468608) (lf 7305703374689027883040) (lf 981890280943468608) (lf 981890280943468608)))) (node (node (node (lf 1409359877) (lf 12080185396) (lf 972885284000301124) (lf 1409359877)) (node (lf 1400875) (lf 9150449850652492824628) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 1130534363252768862) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 119860995244116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124826914795126800) (lf 105557948629046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973270551) (lf 1026940568922259546) (lf 5973270551) (lf 5973270551)) (node (lf 3244301) (lf 882780300735184904) (lf 3244301) (lf 3244301))) (node (node (lf 10671595667) (lf 918820090991411228) (lf 10671595667) (lf 10671595667)) (node (lf 12819325099) (lf 7822284280641524072506) (lf 12819325099) (lf 12819325099)) (node (lf 123709958062240) (lf 1130522262853320712) (lf 123709958062240) (lf 123709958062240)) (node (lf 1105931) (lf 792714905257377812) (lf 1105931) (lf 1105931))) (node (node (lf 1008911880453062800) (lf 1080958476085690412) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 1008911876761583680) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 1130534359092019232) (lf 16175177901) (lf 16175177901)) (node (lf 112157300195339) (lf 8191327234213792120864) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 13221666949) (lf 14630469686) (lf 8191237178713918963774) (lf 13221666949)) (node (lf 26941055131685) (lf 918833287144243252) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 9371954907919625748556) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 7305586267904576503816) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 7114129462) (lf 16174817457) (lf 16174817457)) (node (lf 12691900407449987481672) (lf 9150612004428334268512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178785) (lf 6272559594774731063308) (lf 3178785) (lf 3178785))) (node (node (lf 2147721236) (lf 8412724189696705167388) (lf 2147721236) (lf 2147721236)) (node (lf 140200551866543) (lf 8412670162993851039802) (lf 140200551866543) (lf 140200551866543)) (node (lf 55531914428452) (lf 1130507969470382092) (lf 55531914428452) (lf 55531914428452)) (node (lf 16644104312) (lf 720658410730946582) (lf 16644104312) (lf 16644104312))) (node (node (lf 29140078338083) (lf 9371900847131911159852) (lf 29140078338083) (lf 29140078338083)) (node (lf 113263053914246) (lf 9372026958916594040896) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203907735783) (lf 1130525563401519142) (lf 140203907735783) (lf 140203907735783)) (node (lf 1035951068658057312) (lf 7305793448880598712356) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 1188989885118226438) (lf 12483117114) (lf 999906876395864132) (lf 1188989885118226438)) (node (lf 792728653582860428) (lf 9150566944242804670516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 981901274113589332) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 7305649318299359805448) (lf 2056379) (lf 2056379))) (node (node (lf 1220755) (lf 17046683754) (lf 1220755) (lf 1220755)) (node (lf 29140480991253) (lf 1035944469373550646) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569931) (lf 1144039658134257764) (lf 14698569931) (lf 14698569931)) (node (lf 3309867) (lf 7969732107153134878732) (lf 3309867) (lf 3309867))) (node (node (lf 1319071) (lf 8264952087519248678956) (lf 1319071) (lf 1319071)) (node (lf 106115691323553) (lf 8855473085556978401338) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567)) (node (lf 98965106786356) (lf 8191210135125922136086) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 15369281669) (lf 1035922479409578028) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 1080980466318344264) (lf 1663051) (lf 1663051)) (node (lf 62129789796400) (lf 1130525564072607792) (lf 62129789796400) (lf 62129789796400)) (node (lf 94568469331996) (lf 1071957877524906022) (lf 94568469331996) (lf 94568469331996))))) (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 7969876238833885413418) (lf 1204357)) (node (lf 11879637129) (lf 837768491569725492) (lf 11879637129) (lf 11879637129)) (node (lf 5167988748) (lf 1144039658134208584) (lf 5167988748) (lf 5167988748)) (node (lf 2056439) (lf 1130525565414785092) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555379332) (lf 15435874376) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745452199) (lf 9372062981116543303732) (lf 11745452199) (lf 11745452199)) (node (lf 48384216432660) (lf 1117009263874359380) (lf 48384216432660) (lf 48384216432660)) (node (lf 3252619) (lf 909828288926007304) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 85766739247132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531458844581576726) (lf 1144039658134208566) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1144037465621381278) (lf 1103473177297993736) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227993) (lf 8191029990041315360788) (lf 3227993) (lf 3227993))) (node (node (lf 106113677910173) (lf 7822284272944942678060) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1130534358420930582) (lf 66528037642313) (lf 66528037642313)) (node (lf 1144019866924613643) (lf 972878685319921696) (lf 1144019866924613643) (lf 1144019866924613643)))) (node (node (node (lf 2483134469) (lf 123157382692916) (lf 999907981276201030) (lf 2483134469)) (node (lf 58827831894059) (lf 1008905279020531764) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 8855392030659290234956) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 6493884492663606050824) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 14227947604) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 1008911876090232886) (lf 106114751783085) (lf 106114751783085)) (node (lf 531476438982475846) (lf 1035947768177016922) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3211535) (lf 891787499989942280) (lf 3211535) (lf 3211535))) (node (node (lf 14698127507) (lf 85769021095964) (lf 14698127507) (lf 14698127507)) (node (lf 35738356244535) (lf 864793390150582330) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 1105974) (lf 101165002719252) (lf 1105974) (lf 1105974))) (node (node (lf 2886000675) (lf 8043699245025388494892) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1026926275271098432) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 1130507971080994852) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1144026463994478603) (lf 828753601907441700) (lf 1144026463994478603) (lf 1144026463994478603)))) (node (node (node (lf 188423) (lf 868406) (lf 891817186803892286) (lf 188423)) (node (lf 26391299309604) (lf 8265096207105371308084) (lf 26391299309604) (lf 26391299309604)) (node (lf 16174932173) (lf 9150611993433217990732) (lf 16174932173) (lf 16174932173)) (node (lf 66528373178456) (lf 675614717875765256) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 1080987063388291168) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293473) (lf 7231790286609372577804) (lf 3293473) (lf 3293473))) (node (node (lf 10805813397) (lf 1026906484061798428) (lf 10805813397) (lf 10805813397)) (node (lf 1144019871287689374) (lf 9371900854828492554298) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1099008066820260036) (lf 1130525561656688652) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 954848891969896476) (lf 7305703369191469744150) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 10773348923200854310916) (lf 8855419034664868462636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 1008918473160097864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735727) (lf 138001058709546) (lf 140203907735727) (lf 140203907735727)) (node (lf 125353386131556) (lf 8191327236412815376420) (lf 125353386131556) (lf 125353386131556)))) (node (node (node (lf 614411) (lf 12885491776) (lf 972886378143219782) (lf 614411)) (node (lf 1062946280693858444) (lf 1008905279691817012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933395) (lf 8412724220483030745172) (lf 5704933395) (lf 5704933395)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 6641602571436743295004) (lf 14161207443) (lf 14161207443)) (node (lf 3557064724) (lf 1144030862041055286) (lf 3557064724) (lf 3557064724)) (node (lf 69825498701915) (lf 1080990361923174502) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 7969759128750899150860) (lf 3260721) (lf 3260721))) (node (node (lf 1302679) (lf 9150395803058917769260) (lf 1302679) (lf 1302679)) (node (lf 106115624206496) (lf 1144016568390074426) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 1103503964429336596) (lf 135805189808295) (lf 135805189808295)) (node (lf 1116991672695062580) (lf 7969885235038023893014) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 125906229436549) (lf 1080958476085968940) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1026940568519524424) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 138001864130628) (lf 132507192107185) (lf 132507192107185)) (node (lf 10469572636) (lf 882796793409601574) (lf 10469572636) (lf 10469572636))))) (node (node (node (node (lf 1335431) (lf 126455380754476) (lf 7305793455477668479024) (lf 1335431)) (node (lf 12416491657) (lf 864790089333997620) (lf 12416491657) (lf 12416491657)) (node (lf 15906480331) (lf 1144040757645852744) (lf 15906480331) (lf 15906480331)) (node (lf 2056419) (lf 1130525565549002822) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 17046683720) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 954865381221548086) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 9372062998708729348180) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7969849198544423469064) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248516) (lf 85769020948508) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711688377) (lf 1144040757645852726) (lf 16711688377) (lf 16711688377)) (node (lf 6510329944) (lf 138001058430984) (lf 6510329944) (lf 6510329944)) (node (lf 3309929) (lf 720657311219318804) (lf 3309929) (lf 3309929))) (node (node (lf 123705863938193) (lf 9150449846254446313516) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 9371900858127027437632) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860028488) (lf 1130500274231050272) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 125353386082376) (lf 7305793446681575456800) (lf 125353386082376) (lf 125353386082376)))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 111063023288394) (lf 9463472261)) (node (lf 102815948431523) (lf 1080962874132201524) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8486484170782192386124) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 123159932829786) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 1080969471201902646) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901717) (lf 1080983764853407834) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 972852293282758664) (lf 3326223) (lf 3326223))) (node (node (lf 14698373267) (lf 918820093004709916) (lf 14698373267) (lf 14698373267)) (node (lf 69823350956087) (lf 954865381221662778) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 13691314252) (lf 882786897804951572) (lf 13691314252) (lf 13691314252))) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1035933474525855808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929871) (lf 1130534359360454692) (lf 62129856929871) (lf 62129856929871)) (node (lf 1117009264881107028) (lf 765702103586127908) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 1237127) (lf 105565599039546) (lf 972881980096708670) (lf 1237127)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 1080976068272013388) (lf 16174915729) (lf 16174915729)) (node (lf 136905775325369) (lf 7231844327605877866504) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456905) (lf 136354743648356) (lf 11879456905) (lf 11879456905)) (node (lf 3959840787) (lf 1035940071326974006) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 8191020978444014092300) (lf 3211559) (lf 3211559))) (node (node (lf 87971467526284) (lf 1080949679992946716) (lf 87971467526284) (lf 87971467526284)) (node (lf 1581121) (lf 9371927876426256826426) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 1130491477332590612) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 94567060275244) (lf 882806692101259286) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 15369281699) (lf 8855446056262632734764) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 1080976068271767624) (lf 57730333745223) (lf 57730333745223)) (node (lf 1144046262788341934) (lf 1130525563669954602) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 1144039658738401380) (lf 8781442903887011250214) (lf 1144039658738401380) (lf 1144039658738401380)))) (node (node (node (lf 42334217805837) (lf 123158187999296) (lf 8191327257303536304202) (lf 42334217805837)) (node (lf 4228259887) (lf 8486529193584326639668) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9150593983432754987092) (lf 14295916691) (lf 14295916691)) (node (lf 69826907979838) (lf 747672311913824264) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 46732801187861) (lf 8486276978811053899804) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1080983764853276726) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523604047) (lf 9372063008604333998182) (lf 8523604047) (lf 8523604047)) (node (lf 3195205) (lf 792710507210866700) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 981879282806997036) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 954868679756546112) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 1130493676490096662) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 126452897726518) (lf 8191327228716233981974) (lf 126452897726518) (lf 126452897726518))) (node (node (lf 10847144907794593103878) (lf 9372026947921477763116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 1117012562409111624) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 138003608961118) (lf 974947) (lf 974947)) (node (lf 125354795368476) (lf 8781559997477323096102) (lf 125354795368476) (lf 125354795368476)))))))
set_option maxRecDepth 524288 in
private def p38262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ee337866b22f5464e0bc918d22de370c1e4919d232a464a8cdc66f2335467633780751baa466e8878299232f008c1255193a3160a2c02c866f0cd602bc35c86970dc20d7414c8dd5036e464a8c7c66f0cd6463c1aa5195a32e46468958d9ea31b0f248c5916f1b860a2c02c866f0cda19ac8ae8d49225e01cc6ea8355232246548c680af06ba030c8cb8d9f224636140b5914d1bde46660d08514a32f058c8918d84a32b06dc14580590d721a5c370919383fe15946f851918cde19ac1aa8d490196367c8c7c36d1bc94636039816102e602bc0658d9ea31719b421c843d1bda43846f551898cda19ac28c49ff8cd627c44ff89f6a30f05cc1ae49ff8b8a27fa8c2c07504a203340045183a1c2387a8c0c6c9024945fe033800302490ac615880ae8de71cb4379517d888203128bdc37906a945e68ba80aea2ef1ca43644bcf8cd62f3c5e385c5178145d636491738e521ae2158c6bd05621be634e86f8a2e3001c1e64009850219b415691210de2002402b805b0d22360c6c786e921c208ec2d08d90a2df0a748a0516d82f20d728b4d1691b6945ae0ae911aa2d3093c6eb51678e561b1a8b2c0570062033c8a2c067223b02bc88e869ea1b719bc0e0824a8d33436c15643c9879237cc337866b228a0d521e4c3c90d3219c433782a304e2457e14c915ea2c309f402c866f0cd644fc89043c9879205848b0869904c6378c03a82671be609ec0c08e2f223205f46cb805702e636bc06980af0d6a1a44378824d055a19bc335913f86be0d521e4c3c9029645324c6c98d0db944ae0ac914c879344ac1e491651a690f268b0869904c6378c89f829d1ba606dc1338df304f601d4337866b06aa0d7c1e45165843e380a8b1c72b0db945860bc869922ba0a4c337866b228a0d628afc24b004644a28aec6710cde09cc13b829922b1456e13b91598376092a8abc72b0e0945560b9866f0cd60a4c1b783588d331a6470151538d9e063a8a8c18d015e453e88e86cea29b19bc3368144a2970d741498378a2931a4434f8066a28f19bc335817306da0d6234cc699228305e489f512982f2443a34cc699225e378c03a866f0cd602d413c829d0526374c6f981b7049e09446df8d5b009202540a5835506be0db46d783c9043e34d270cc0ed024d0f26069912900b2063436786d30d221a5c35a86dd0d4602bc0ff806f00ce15841e480331c4a0f4470c513583fa44b636587230dc5264e09280670d8e2636395869e8edb1b443b1c72d0d851a66337866b02f20d54337866b06ba0d7c8978de30cda19bc3b6898d13aa08dc3b1912d00ea1a623b6d12d225e378c03a866f0cd644d43b6899313f608dc0bc913106be450434cc0c3052637cc34c8daf06da380a8a0d135228245161b58e02a2830d7c8978de30cde19ac4c989fb046e1db489680751be644fc0c081731c5e36bc88c80d3224144be337912ea26b450489a9122a28710842055141a26a19bc336866b09fa38bc8a08359018614628a0c4fd1c5e365c02b9135225a19b4335835f2282030c13c8293053237cc6f180750d3242cc6d75141a26a44fe337913d8cd60d7289dc6cd036e07f489cc69d0dc944de29a85a2a26b060427e8e2ea2671b94057869d0d7944c6337866b06a9448e337866d224544be14c8246a25b44a4895cdaf1c0619bc335836d06a944a60b0866f0cda058c8918d96a24f06dc0fe51258a3238ba891c0f502914486156911f815e1bc488ec72b0d691a66337866d0cd6034c15686f10dee1a4434c86b50daa02bc88c8e2f0a2a146c0c8814b0289446e0238094a23319b421d84371c4a438471551178cde19ac05c80bb06b9445631f867ca2271314409511183da437a887c66f0cda0522886c44f0a310d5e31b865886ab0d5c05f8354a21719bc33582a10bce03041ac51098b9e1a220e2c1c3038a18aa883c64b0cc718b418f8662a20b18e42c78656a20718dc33f51018c8a0f2c25b50ff8c5a198a87ec1bd005143ee321867ea1f306241b250f78cd6192c34446618c5a198287ac2d3057e03122a1c023004a150a879c1c905360912878c61f0c2219d2877c297048911b630c861109a21982231c463016e11b2876c643067e0c52875c4bd21d311c424750e7802e00941dd50e58376438e14c8244a16b0e2c85a50e188920e2c20750df8c660c6418050dd855e436e36e90d98e561bc286bc0b3016e144237dc72b0df543563358674a1a702dc06081a6879f018c1e750d18e461b2a867c2e1060106fe05e8028837b06f40df862aa19b018c22483cea197112c20750c98c96143a863c0630cc219341eb50c588a60312861c0f30909430622290bf82ea1442333c64d0ccd42f606e871980ba01c20d7c72b0e3106a60d780b3035119a63168668a17718b43258664a173111423550b78cd619bc5bb50b58892101a856c63303da157a289c38521590f46221806307060f42287c5130182143a859c1750a56111428a50b180ba110c1e850af80ba038403850ad883a110420350ab88860f3a854c1f703c600a2853c3f309c1429614d8246a14716d433a50a187e6139a84fc5752121427607d8142a13718f432d509988fa11fc01450978cb6180c17845bf8b7e17040575095854e17ca849c2dd066e0c92848c1c1052e0832847c4f508f21382846c4c3098a2e0a845cbb309822e2a844c2a704ad) (ReplayFast.packedGroup 6 0x92c10881e901860a6c2bd85150bfa0ca45ad866d06822bf45918b0716222c648e384f70b0e421a5adc66d0cde42dc5ad8b7516c22d945b684f70b0e38b255ec35f0cde2af48ea90b697971ba486c82ac966f19bc59b498f8cd619bc5e5898e966f2af459b460f820645048e6866b0c1e2af41608bcb93f60d044c34abd8cd62af419b834117952af63358b2506722af2307d1d9054638341b1861f0c1e086c338855923b6085430b866b13362edc16282b5178e16148eb8bbea3b70b0418f82cf13ee279c2c889f8a3b3473433591d9058227ec8ed8986a3b3473433591d9157a2f2c8edc3411be947668e6866b1bea0ce419b8b24a3af15ec2bf84510bc5475619f8aa8a3a706841bb410382064736337886ea3971904361c4f90cfd1b063378249048e008c05f910e82071b04081406b87d200cc03546c190ae0d04194c66b11dd0b7e0b7912a8463161c32c4103864e0ca416f82dd05b608c43619141049a348c8e58d4f2246362406a91ab02b2368c0b191c11ade015c09286c70d961cac39186c10dc6040c893803b1b92084c6db51cb84a609446db821d1bcd1b0e8a091cb1b4605bc8958d4f01921b0a8e5c0cf0d85448e0bb91228d87470c02a824d00ce1a7c350872b0e5a1b7436191271b92040c6a7825304a236dc1078de6820719b433791c11ade040c0a58145028e02cc00b8094a38319b433791c0a38719b4337802d005e353c6b791c181de056c0a35141a28246fe1508293001145ae16e8341064d035e06b916aa373187c30b866b0afe179a8dbc447018945be13d827d1b81378602b8de104f6447c8b78e1f1a6246dc7164de180ae346c6f08ddb236f0f8c037516f887610dc694916f1c351a4621d84370d2146d606a91aaa33303bc8945187a30a0a848a0412780be05f40935185854600228bdc2db05e138a639586e89a8338a46a08d46a2df36b40168066a2c319b46ee90e11bb5457e0168082a27f1ca43705131824a360a897c0d1019a3422714c25504a236c26f4c6d31ba31ca43514dcb8cda34ac8708d2893eb01648e246919b9a43846e5430f8cda19ac18740098cde19ac0048354861f12cc28c8dce801327d48b786911b9a0f246f4918f1c5244bc6e080750cda43846e5843d0c2e187c2c191b91b020c3c338866f06be0db46cd8163001217f46e882350bd6158c5b74e298cda43846e5843d1b0219bc335917b06aa05cc8c3835f01860a648e18dc1230a46da4fac30f0d220f246f4916f0ce2187c30b85fd0af627d48ea8e2893eb19b487091b5226227d46f8915ca26319b487091b5225e23942f591a9046a3782897c66f0cda19ac898469781ca14b40d6430f8cde19ac1aa8691231e19bc336866b061e1a5c6c891311b051a5e187869122de0f24337866d0cd6187c30b869721c2160c8978dc122630a641258027081e03041ae512f8cda438489782991bb615ac471512f8cda4384337866b06ba03040c0840f004e092c6ed8d598966377a34bc66f22be3772187c691061e37ec187917b230e030c336840f004a44a2187c0750d22463c6f4916f079219c4336861f0c2e0db42fe857b1ab247348e5869702c638a4069830f21c210f47114dad8cda438420584211aa535663368dcd1ba243842f58dcb0ac633da5e7c0d301a2344a348cde922de0f248e09199225e168434880d322620db434b4691879244bc2d091d32332470421c80771bd20a048b7830f02c2058c34882510d2e0db4338861f0c2e17f42bd8bcf054e33dc2b2912b1ab12f3e3358bbf179e170c5e54691836e19bc335823b0dd21a44378913f05591a5e338861f0c2e17f42bd91cb1b590c3e02c82810cde19ac8b080af049e1ad435c86910d2e1bc43709193224e0c3c1aa835f06320acc2e182f1152544be1e48de9238246fc897916f0ce2187c30b85fd0af637848eac5eb0aca23928dfd1d32332470402c83c9087201dc6f482810ce209348ae91bf04e2087c6f08d1b0bd6034488f816102c644ac6ce51d3a3820f248c78de922de19bc8e9915f1b05474e2d091cca3a31bac8e7c6f3055d4736338861f0c2e17f42bd8d95239717ac2b28cf6a333463c6c3917b230e030c0b9866f0cd60d548e5816b0cda19ac8cc8dfea397463c8bd9187053219bc335835506be05cc1e484391bd2375c8c2912b1a9535061278d40a393010485e51c78cd62c9459085c3163147160178066a38719b4335816b1b9e46668cc914ca3830f248b78de9237e37042d086710bfa37442f588eaa37f19bc8af51878cde19ac8c351bd9b9a15ac70d51bb8e5a1ab288fd11f055d46e606691b79be235128dac56b0aca388a8d9c07500b206dc8c9823b0dbe46c639686eaa2e745cc37051af83420de24ffc059232527d633589ef13ea16f44ff51ad8d6a1cac35551ab807e02528d4c66f0cd62dcc2de8b6c9be311046f851a7887210f470d469d8dba1b94348869d0d3e1c2c8b851a58d7202ba8d1c0af0d6a1ae434886970d3e1c248b8d17100d5468605783cd0d72467e3948708a33b1b9438d870aa33706c41255193836e07fa8c7c17d231b017c0964df18cda450a6f4d1931bd23474067918f1b3d37a68b783c9231a05e48cd9193018e379401f8dc31baa19c430f86170c1e087c2bd8df11b66156413885651bd202628cac23516dd37a621584211bd237b42a485a119c5)) (q (ReplayFast.packedGroup 6 0x1cac34f86ab020605bc0bd8161018202fc05c80650cd606e4106820f0ef237ec03b85a11a9e178c2ba85e91b2a368c8f18de7019e08cc6f04d9580aa0a146d08d53819e02ba159c36105651de62df80c10cda19bc870840b081e10440128147029637c42598d5300e603248af46a38b7e030405f80b900aa19b435187791b2a06e4108820d1bf61584870840f1c0237e41bd83e3079936563368dbb21c212cc6dc4d89a16e375c1088db08ef316fc0bc86a31b1242dc3bc8d8b896645826c4c66d1c0e43845b2477980ea1a8c2df816f02c219b414291651b5243842598da68d4742dc2df810302de05e40b080770d4616846ec8d9d051a375c10891651b611a8e2df86a30ef212cc6a785751b7208446fc4d4f9b7e08447014779818202fc05c866b041a179c0dc8dbe8d4701dc85b85bf02de05e40b080c1017e19ac3bc85e700ee42dc25985751c0a369c3518dda8ef3383c6d78de30d470a148b245bf814a040c0b7817b02f2448c0b080551b0235f46c48d93216e033c6a78d8300ea0a1405786b50d721cac394869f0e121a8c6c885a10b7e365a351c0c1017e02e402a866d21c2103c6c7802706f60e141068d8b0ac20f741e645bf818202fc02a866b0bce15d42b08d8f1b2a0f8c8b840a582de05ec0bc912302c202fc02a80a50b7e35f46c48d93019e0a246a786a323ce02bc35c87290dc202fc337912703fa466c6c146a3a24605e42df8d89051205bc6be80cf014a040c02a83771b0a0d843bc8b368b7f05bc03285bf0d4647a60678bcf1b3d1a8e05281610d4645fe1448782967702fc337912703fa466c6ce478380aa1b3438d86e503fa003c00289928b7f02940bd8161017e015433786a305121e0c2df86cd0e361b9489381fd2336377a366c0550d4e1b348bf47838d460a24052816f02c202fc02a80cf019234fc8e091d51abe36740759127225a04922dfc6a3051202940b080c1017e015433585bf0e461aec37181fd0402002c2b080af0bce1b1e21f91188b7f1a8c14480a5020605bc0b080c1017e015433586c7229e13f43c18b3b058a178c5948daf0b7616fc8b9d17304012cee335866f155a1b044c582351b391b1e36a86cb0d4602940b780c1017e19b43358b0323ca19e455a8785059e178c6d746a3814a05e40b7817b02c20154336866b0cde470c6d18e0b019e019c34f86a30d4a1cac39487230d8e1b4c8a78125160603a427c8b3aa3cb19b4335866f16060ce4550514f8daa1b2c0b080550cda19bc09280e909ea2cee0a3814b031d1e160b080550cda19bc092818d01d24792052c0a50f091e5e057914f03251e16081816f02f2448c02a866b0cde35f46c480cf051247a41bb91e106c22cdc3c283410f2d2cde891816f1afa05e46c4836102f6364c6a78161017e19ac33780af22421ad4126872b0d821bc46c182b3046a17a459b8b3aa3d3448c8f48d3d005a05ec6c98d4f02f23624144816f1afa033c0b08055017e479c8a25149a2921ad28f4d12302f6364c6a781791b120a240b78d7d019e058402a80bf23ce02bc35a872b0d3e47048e28d5ca3cf01d40398d8323aa34f26a7c66d086e10ec6c890e11b1d02960b78179017e0154336866f0622470c6d180cf00ce1a7c350872b0e5a1ad435691e3014a09f41418de71bb21b048ea824b049a353c011808123cb052c0a351e382f205bc6d180cf02f6382c0b080550cda12cc70290e11c0e01dc21b80aea3c3379c1888d84a3bf03b48ed51c78376471a8eec0c308d5476e02f817f02511c063948700a3b306ec13951d781da049a386c6fd0e1947563378261048d46b68d680aea39f1adc05742df819e03246cd82df1a89473607591231b01471e337825f049145de6f4818ca2bb0154064808100d23744357515588f213d4271423980ea08e286dd10f01de057a86cc28f049542de3378e2ca10f01540678163031a04948bb86d28ddf1bbc38d86b29c5b070414b824a96db22dc07f880296b71c6c34d4b37a24619ac060817b0bc6364c33c8d969633005c01f815f028d2af62fc85e2931f1af405746e9a2463622307d15522b90ca616d82f2820719b4335866f0206183c8a091230652379c6c480570dd2368c0698163163202fc060817b1c162af46ec824b21b6009c6e4840f04fa381c03b8437223e17a42f1898f1c1d2af6069866b00ea09ec55e8e0f0bc6179c2f48561223e46cc21d8dc90aea381255ec43f15792c6689183291b121ba46d1816300ae379c336866f02920514011801d004a03bc0af8b371bb22c645ad8e0f157a10cc21c840f1c0d2af613d807501a62af25adcd8916b6114c2288e0b16cb12cc7024b5b81b6031258ccde71bb209ec03a80d30cda19ac061840f1c0e2c6414f8dc9236606dc2b0823b0bba1bac2f491ce9633379c6ec827b00ea034c58c8e0e966f448c6c4816301a6015c336866f0d82092c04980c304f20a6c2058e0f1c0e01dc58cc439157b447c4c7c5eb1c191ba619491231b12015c6f3866d0cd619bc0b78149028a44ac011802501de052c6a78d6f00e6033401a80810d5a1aac396872b0d6e1ba44c7824b018609e414d840f1c1e381c21c80af216605ac705498f9a9e01cc6f38dd904f608ec0db81b51b9236dc1088df4865319b430f86170cd619c43378abd131e2cdc1b98377063e05bc0a481452256008c0d0827304ee) (q (ReplayFast.packedGroup 6 0x2940a480e9224601546f18e2f22be01d436386cb0e461aec6ad80ae9c4b36b4052866d0cd614646d680a50cda38942078025221d389655e8dad020602948918ddb051e45d470d85a11b1336247134e1ba246362a6adc0cf0192356a6edc66d0cde45ca6d6c103014a030c6ed90b71c3636b47124e1b818602f455e866d0cde02940a48023041a187c30b83c50af1376e22280c302060294336866f22f238940a48023049636b66ed85a11b5a110c70d5179818602946d69149157a2cc40618103014a19b433791230292008c074824b2262033c06491751ab616846d4912b1aa945d630b861f078a160c6ef917f22f144c6219810300aa44c403a80af0d721ca4364915f0b4237346d78d90a2bf01546cb8daf1ba544c621980c300aa457c6e08d8300ee0c4405791752261460e0b48d971b2246062d08d829b5f0c440924d5b9b5e44ac6ad517f9bc615ac6e051798cd6378c6e08d830cf20c4458f5173a29a052400e80ef018a0364071815ea2e3455c34f4abd888e2af28a7c0a50cda19bc8a78dd8a2bf0294336866f1bba453e8cb8148a29305a40b691231b25380e15084471c0544ce28c8e0a8b7f1a3c2df4ab58cda2ad288cc66d0cd60f2471790b306ee36bc1b0887c9be7462c6f94def9bde12cc6c24e25888e110c7124ddb8886376a6b1c3811ac5445e8b980aea10f0a0c8934e2b81ce388a55ec66b052a2af2388c72d0e21388e14780c49c3f0b2c0624e178cda19ac709d0b31b45383e336840e9c07445c0624e0180c20a44062433b853e0cea6d3c0551b4d1ac68de86b09bff0294336866b1bf3111428c478386221e0a6f5c27f0512370a6f0c28f23a9375e324860a9b5b19b422080e71b5a103a1e4c3c91c1d36fe220840e9b7b3744376431381a210d41894db981a203246a44db181a210ec2b383129b5b00840624dab88be03126d3c5611325362e6c58e2e9b2b37c46ee46bf8d7e02ba6c5c4b31b2d36262598d909ac716841fe4d53850a354a19dc66b06750c4e1f1805523450c36189830d0c15355e8d38e25086a38aa6a7c6b5015d35165b2827f1bb11ac60db8992836302fc33781b1036e1ac25afc66d086e10ec70390e11c092cc6598828b051a3722598cdd30512383a55ad1831c4d264e89981fe8e0b0c448bf46b184963672347c66d0cd619bc8f28337067e2d7a2dfc66d0cd619bc55a8bab06822cc2119c05504650b7e6e886f480df015403742338062019a053c0cf04fa1e0a052c161018202fc336866f02f205ec0b780a50b7e029c11982df1b92373c6cd86a30e0a3704360824b049a008c0138147081e052c6e680770d1e0d848f28dc3229e47543918d450d620202347c6a305be063484386d5239a1c8c6b186b1238202046a242338b7e05bc0bc80c1017e19b43358671216e1a3c3848233086e10fc21d911922c2179c2f185751c46369c7028e1b0bf2102c6d68df1083a0ddc1398deb1c260d8412883e913291c2603a80771b1508ce34790b7014e16fc0b7817902c201541198dd91b3a033c4c980af0d721c2439480032301264e85b80c1017e19ac1468de30bce15d42598dda8e1305bc85b8d9d019e1e12119c709014e16fc0bc816100aa08cc00191c3024a0a148bc42338e12029c2df816100aa19b43378233028e03a44c9470982de01940678bcf01921c246cf423382de019411991e902f208cc5b281611a7f01548a24b65850a09ec6f342338d1e16fc0bc8161018202fc02a866b04661c243c280af050a0a1c70785e70aea2d923c2c05522911de669f91c11abd1c26081816f018202fc33580cf1a7e37c46a78da88467052c081816100aa0324384823322891c26064868f0b7e05e40b080c10172015404086ad0e5a1adc05784b3050a0a1c7028e0f0aea0f52347d0b7014e16fc0b7817b02f2058402a8e0b1b56377c0678075050a1a3c05786b50d721cac39486cf0d921e141b08dff042a37ba347d0b702f6377c03a80c1017e19b4335866f0e12389c870840f1c3e00941c2843d028e385c717814b00660f746f885e31aae17e48ae82511bdd029e2df80a502de05ec0bc81610182015433680a71b9e382c6d590b7019e377c6ff8075050a08446de8031036a4594033869f0e561a3c3848e27081e0dec09080128e13030405f866b086a10e470f8e2f067715d42f340a7814a05bc0bc8161018202fc02a866d0cde029c16f8dc91b361a4435187051b821b04125824d0046009c0a3840f0296373403b833b0e5a1ab40408d4523aa370c1b0827f22410cee35b86d1015e0cec0c64705814a1a8c34881791b920b7c0b0805500ea0a148a246a3805a00bc6a291c11ac501ae02a806a8d2319b434840a7818202fc336866b0cde42dc35180a7086e10fc21d911922c2179c2f185751c36388c205840f1b5a10742fc8025005a384c6f5814707d209440a5915c8d4705bc0bc80550d461c14395869f0ef200c43848d891b451c263bc80310d461c14395869f216e05bc02a87091b3a362606780669aa70a346f147098d461c2439486b902de058402a806500ea0a146ca80af019e2f3c10a8d9e9a9f168455e8dae8ef31a8c38487290d7205bc0bc816100aa1de41088d891b6e366403a82851aa51de635187090e521ae485b816f02f205846eb877900ea36546db477982f216fc85b8dd70d461c2439486b90e0a) (ReplayFast.packedGroup 6 0x470435d80d306c202bc89086b5049a1cac8d586cf0296063268dcd571552346c1b08d412241346e6a48db31baa094c01b86c68f27448c68c8deb0d6e19b4337814901d203bc3c98d9b1b32357c18881b3007607f45adc01316b61b923c9c66d0cde0524077914d029605a46f591231a321aec069836122a11aee68c8dc31ace36cc8f081b3226a347a35bd1231afa36146bf816501a60d84890824d049e1b046c146b1814a348c68e86ad04fe0ddc35d46ad80ee05bc8a68157029644ac89180a50cda19ac68e8d11225e3424686827f00ae05a401a86b101021ab439686b7015e10dc8598d308d63029412682510d82346a19dd0b700b61e4c6c7833b0d611aee03b9123014a34745e78d111a26015c0b483610d7605ec6988437015e1ad439586cf032613d42df46bb814a448c688805700ee19b4335914d0296063436a87230d7602bc21984370a3234c268fc0eb02491a8e05286a3042a085c68f4d8982f61b326c0c03b00251a8e68a86a29af7009400b83be9a2b040c0b7866d0cde05240118d7b1a2a35d400b801d01c601c268ac2211a2935ee33790d89abb35742df4d5b9ab6361a6bac0a51a3d34560528d2b1a36168455e8d348d47029468a86a2953b2a742df4d159a2a037c38c8b19808219b43378b18953b0fcc6c38d5b153935761f98a9c9ab70c446e34a9d953a2ac268cc05700b2360268ac10322460294336866b0cde34646958d131a220164144807702ca0c4455e8d350872168468d86c1238e3784147824b049a34546848023019600dc363910f07e605ec58186791a6135660b880c49aaf034c0658d488677114419d4d53808a42ba6a2c6430c1534f614d85e6953b19ac54e833915cd2cc602c81fe955319c4337915b048d2a76336866f15522a841f98a9c955b039c3c2c44301891b8623c90a68d9b039c365c44501891b1e8d680848d47348c1108df48d230aec062430f857a0312052c30f237e19bc052913d061d1a3e149835c861f0294336866f061e05240128dad061e1ba433686cb1aba470c081866b00ee1a3c6e490b71bb22ad42d083c90d2234fc0b581631c26382a348c433086a0cec702468f861e1ba4347816b02c6385c705468f8d960c3c6f3866d0cde02940a480ef1ade35744fa869f0e561ad413e807700aa19ac0578433086e44ca187c30f0cda02943378149004a36fa187c1030d220c3c85b912323061a4418790b70cda19bc052814901de1b2c6ae8d5300aa19ac3478d751bba00bc03a8785015e10cc36385191c4d1a3e348830f216e19b433780a5029203bc3658d5d1aa6015433580770d1e02bc219843708724492347c103216e015435a872b0d3e1a3c2d091c51ac91a3e35a872b0d3e01548e28d7a861f0c3c052866d0cd6448c3478169229244346c7468f8d961a445988d5d2246376c3488b310d96040c366868f1be610dc21c83f722311a3e36080770cda19bc052814901d235748918055015e1ad435c872b0e521a7c364915f155a1a3c35180668d1f01dc02a80af0d721ca437086b50e561bc4355824d02060abc89085bb0d1e264c10083f3000a06cc18880851afe098c69e4aad80aa36146d78dc28d9b19b433780a5029203a48918d9d15590c3e348830f216e37fc3664b6586c20632366d123020636243588d590b42362a358d1811b2d0c3e1879149088a36e2187c6cb0d222cc4336866f014a052407480232246357433586cd0a321a4459886cb22463574336866f014a052401180e90d9a0c3c34886cb1662448c6a28d5d078a355c3588def0d8209345b24d4580ee36225b2c3c50c2e187c2c180551c36448488f856b23520cdc88b46b1a2463574336866f014a052401180e90d9a0f146ab80551a8a45d46ad80750d611b3633780c3049644c2348c0a50cda19bc223869100c20a7c8a68149018a03bc7124691888e36e422380a50cda19ac28c86cb088e02948a68d5d0cda19bc0a4801d01de38bc14d8deb00aa1b346e086a31b9e01d434891448d9b1b2c2238b65224602948a68d5d0cda19bc0a4801d01de38bc14d80251bd644ec8a783d71ba606dc03a80550ac2369c8c984370dca364c38d83110d9938be0528e2ea29f1e0c6c7513b8f06360a5b2c447014a19b4337914d029200740778b65053e38be0628e2581ca378e06d815e96cb111c8918db90d9635746f58b65053635146edcdcd1ba71e0c6c84db9814a19b433585192291357605280cf01a246446dc4d45870210d403b8deb014a448c02a80af0d6a1adc35c872b0e5a1ca434f86930dc235146ae830f861e36026aec66d0cde02940a480ef01d2448c02a81b7002600bc6ae8311224d3516336866f014a05240778d6513ea37025b2c3c523712ad65b28d451ba91b2e08180a50cda19bc55e86cb079205240128ab50b4236b66df8e06956b1b2c8a7828f1bb11b2e0528dad0d960a446ed46cb9b5a0294336866f0d96103c01281488d97389455e8b311b5a0294336866b1bb614643654aad80aa365c6f18dd302d20c4489d915e8d970a3c336866f014a052407491230206015433591491ab636748b08ab51b9a36440db867906222ab409282350d96262c39182b90dc62ca42dd82029b3b19b433780a5029203a4891810300aa01dc21c85a11b82360c18881250d961c8c35d80af019e03246ce912b1a8d356e8a4866d0cde)))) (q (q (ReplayFast.packedGroup 6 0x1c2c8cf9139234a002c598508780ee10e43904e2f8096025a713c38107c6384a712c17501ca1b2a70dc14d0101386601980d107d201a270bc03307ba384e1e6917100d1381e01f80969c0b0a54701c5f91bff111c2f04dfb8b6a10c26fac4eb213937ce05b80b50bc537be07c82e1028137b631581bd005214ec0fc4deb86c205940334de982d20c440924de781de05bc0ab81409bcb05040a280fb09e1355e12781b51aad378617d8d288ddb012c3764ddb8c1a19d26ecc4df0a210576222851681af035c0ae804704d6099c6da8dd58c6219d21c7c38f071a18aa6e9cd290775357e1358d5e9b9f17543434dcd82e60d4a6e5c52b0359356602f8d589b3703246cd4dc9818611926e1c5fb0ce937060c083529b7b16b433a4dbb82e606926dcc347018936de14981810d9936b60c08dac9b6b045c08f80f106011ade0be805f0d6d36ce0c7808323761b426d8cd29077d36762298d9c9b5f09f42b285eb0b9936b615090c49b53113c1ea4da78d8a1aba6d1cde9031d36861c18d9f889e0f3a6cec6851afd366e01683c89b33110c6c74d97816a02cc1a94d93888611926c8c2dd064d363e1c183ce9b17009c1de4d878c5a19d26c2c27d0aca17ac86e8b309b031c848a94d7f854217926bec02303f135be24681049acb35941a94d6b837a07e26b3c6330c5a0c826b2c2a10d0d358e06183529abf10b404c4d5d8542356e22880c49aaf09ec8e8823a9a9f1a14150835a9a9743c42ab4d4987060ef26a0c0db0856026269ac383077d34ce0238d3181b60252697cdbd07911ad603a824f036a1ad2695cdd1079134a61c483870c551bb621780988db709b433a41d583aa1b6c3764d2581ca1192691c4731a3f0e742474d1da33a0f32057c059015d1ad613d86b48d8f01cc363499380b2264a68dc059222d0c4e03b83129a2709f46d8469d80b61a72688c16322c90ace13f82b29a1b01dc6b14aad82e6380a396c07322b91cae31690c68e534234845472782c6347a392c0631559029e0b180a68e470a0c8d9406d80aa01b2034c05500d107f602c81fc810b01cc042423b80ea08ea1e6c05b07990206039808084070164101420180b20802092c05702490fee03b83fa810701cc04143fd80ee0ff2009c72900251c76394871c8e2f1ca438b46db8e521b6a362c7290d891c863958d4e8e1f1cac38746fd8dfa1c9a38fc6fd0e411c0e37e87028e371c6c39246ff8e361c7a36ac7230da91a4e39686928db31cb437f46958e5a1b62009c69500251a4e349801280cf033c02a80669a1301648434bcb8cd64422333c62d0ccd2d7e03190aa8ab318bc2ac43058c660c12183c633060d2cee030909e841b0184106468d8cd61a32344c66b0d111a1e33586868d1719ac34544a38c62128a278c66d09e104a602f81288aaf18bc2ab455f8c5e157a2adc62f0ab51576317855c895318c425444a58c621292250c6310941129e31884a6860718cc18143098c660c22180c633060119963168664866719bc19943d380c60f4a1eac06307a92cde0528dca963319343304ab58c66433a54ec38b21992a6602290bc93eb01848484793814a34d23bcc0a51a611c560528d2e8de7029469546f1814a34a2375c0a51a491ba60528d1c8dcb029468946dd814a3442364c0a51a191af60528d088d77029469146b9814a34ca35bc2a1236d1ad65e5823a8d6716c433a4067a2ee019a358c1710d5b017c70c46a381da04ae02f812a8d3703444fa4699885a19d22dfc5b504e10fe613f80d306c20ab2096c05f02e204b21fbc6f30dd50f5e29590c087930154033433b80c60f5a109c52903ff05d428b41b181ca119a081c6fd0e2901c60ff80711bf502be89382350d3101c603881ff1be901c6038816f229a055c8958077224607fc08186a306e61ab42df83f707e602bc85b8ab51b0e015c0b481b1042635046da8d6b1a9600ec06686c683631a8c0ff8de4815f448c0ff81030d460dcc03886ad02de44ac3388d5b07f23572038c1ff1bea1a8c0ff8d7500ee040c1b985bf07ee01c485b8213156a02bc55a8de51b4205a402b80d306c245a489040af80ee448c6be8d850d6e0d8419d4071a24607fc08186a306e616fc1fb8d7500ee19bc68c8d5b1bd62a740d88071017e05841e48de50d3636848ac866f01a60d8489080af15321ae411a87291aca1b2468f469b8ce247041fccd5308610f268918d7d1b0a034c59b407196320174336866f229a0524077815f01aa01c20ffc6a3224602940ff8d2b1c0e37b46c88219043e37ac02b8dcd1b760c440d981fd0dca1c6c35983c902de44ac8a68d5502960fd603980cd04aa00dc04043c98d4607fc0528d2b0432373410f8dbb0366381c6f591231b22015c18881fd0dba1cac3788ded020619bc1bb8da901a60d8454c82ad046a09343608ddc83ff19b433786b100ba086410f81ff02de03740a4801700e107fe8918d190d6201dc33581b10dd237246d18de71c1a36dc0b1827d01a606cc0ff910f017e03040bd8e0b16be264c2b085650bce0f220ffc1b304fa01dc081802501d203bc6b7803b07f2264c0ff83f516b50fe62b08567216238120d8c377224634643588077020637ac2df83f707f20fcc35b81690f2602fc05986b51b3e366c6cc831103622cec372871b0d7a1a6c05780cd0ef203ac6c046b582d237ac8918d191a36) (q (ReplayFast.packedGroup 6 0x39147a180bd017202c47a283eb1e82149c7b287d308d6163c2c087ce8d9301743648e4707ba0f8c1f092e71e923d2c29392c29c8f017472492ed1eca4b1426d8e46a5db017402f8e3f095e149c72352d78a36130497692d71eca136c02e8d2d25854bde29c85588317062c4c952f5803a0054911811aa5e71c4436f52eda5da4bcc95e92eb09824bc2975c0bd01620f8484192eb08d54bce7b283eb07c6136c978c0bd017202c4031907525df160423552eda5da3d943a7858f0e914bb62608f650e924a043a752eb817a02e42c0d2b70a2d15f62c086190af94ba605c80b103594b9e01080150c6218bc1df8d70a5cb4b941f483dd20714b9681683e32065369e0a68da6a5c711ec28852e183664aa296fcf6509a54b7601080150b5a16ac1de52b78c9e4ada96dc0bd00424b4a96cc38107f54b5e05e80b900ba19ac33685150ef14b560e885509b4f020c6d38104a5a716b42044e138022001470952d185b2495a967c5ab0aad4b3616483789ff716cc33a4e1786fa385a7b2cf651ff64af433052c58e8a130439d4ffb817a02e49624f659eca0c7c95e80611ff6400402f8f7f017602e439b8311259a41727fdd2bd1ff64b1c02f80631ef20f8439d4ffb9eca0c7c25792bd00c602e40308ffb01761cdc1889055259b4a241ad52c780c6017c02e8ebd1caa12bc75a4f65a57a4b1c7b252cb8c7e4b262e1867a9ecb017c0319041206e12bc7b252c7817a02e433292c58c96145a961c675258302f4058846b0b5a119295fc31d023543ee19f90faa57b12e428f8744a577005400f85b10b6a07e295cc2d908e2375a95bc06300c2173c2c052b5a55a0efa959c749255a1d1a958c34906ed4abe3a483cb0e7545d62d981f322ea0c02956c06300c24aae29c857ea55309f44c9469d8d3a2cc2953c6250c52072a952c1b325470a2c59852a18942046a94fc03f01aa1c6294ec01b0042009c84c84a4a537030405b81aca53313ac0a45297872618aa94ac0b1070a013c01450b589da42d2101c28304054a4e0e0824481ef03dc094472382b6047a154c0770b4206dc4c98b310e461b9c15486fd0b994a46946862aa51f057c0778148a51b11341c98408a51720e43ff80ff11654a263258660a50f19bc33a52858b9e4a0e3278686a50318e432b527f8c0e0bd293ec3a124f714d42a55279873e16542a552778a9a49d62ff8658a4e7138430285a2a4e318dc32b448b8c0a122c2a7526f8a72155a8bfc5590aae01448bf526d85ca042c18344e189ee1382935c5bb24d314dc2d152678b6a024c1395265867e0d92931c04b0139498673b8fe307ba3f9292fcfdb1fce16847f7525d83ca09ba92dc1e506114966266865aa4af191c29b860a9797193c5e552558c6a494e19a8688a4a30b74927c3410649493619a8324a497191c924c5330c15491e1ae8372a48b192c87f52438c9a43fa920c3a30a9548fe1d1848ea47b16ac33a523b87e6423a91cc63d246f130c32d5235899248ce31d865aa46303f4915522f85b20bca916c5350a9948ae2649132a45314d411a83f30b51489e23c90a0a44b08d41954e27886a389a911c6330ce9488627b84e2a43f132484d521d88e6124290dc04b013148662e29114864b08d419241c7838e0724315521780ee10dc3905215851205b48d2426181b2098404c521382f20cbc0a0521181c6483e0b980c4a41b108c33a520b81c605d4062520988a20f5212fc28f04be06ec121520782e60a4c1b78352a40b3c1c01a8f368087010c38c52038b2a164460d52018b16163c2c38c12a3ff11cc27151fd8b2215426d8c5350a9d1eae0288db08f3347f43cc83a10f5547f61d1839d0f3d47ee1538362a3f314cc29b8b109e633cb479885a11e5147de1278238a3eb16846ab51f3809a046a8f8c575041935be01e8d6ea3df0a6406251ed81f205228f5c251036e08e28f4c0510051479e0da82530471479605b80b50d0a178a1fbc27b055a0fdc11c51e384f606d4127823aa3c310f42b183cca3ab05dc8c6518b8892462a8e8c179065e0a641a951cd80fe106a8e3c5a5238b0cd41178332a38709ac8e0c0d90131405611a85bd202946f6049815ea37336dc1bc51b388e212ec24851ad8a6615328d5c2c106f146a618e8302a34f0c7c33451a383ca0c0208fc0ef0281046608f8017023146762de867ca3370cd48e551978c4a155a8c9c47b094146462689172a3170e2c19d43c3898e125a1dcc3b900360f0a8c1c61f0ce9460606d8098a2ff0e141dd51798cc218642ac517785b20bc28bac6270ab945ce23d84a289d313f4274517188f6129a8b6c1f3060d45a616785fca2cb132432d516183da0c228afc2d9067e0c5a8aec6250ab2155c02883870775456e1d8855ca2b312fc24851538b7a169a8a8c1a106e9453e27c851ea29b0b5c17951498a7a00a289ec4f709c944ee31b865aa26b0b3c1bc5133892244c6300865aa25f043c253512b8a7a14ec014512788f613c2892c61b09e1387e15c8e1ea23f1a3488cc5d70baa42ba0cfc5d7018906660cf81990189445e0888306a21b12fc32d510983da0c0286ec33506c9436631d85910cad433e16d832aa19b06ec12250c780ee01cc20b50c580ee01d485550c185820dca0a8c18902a142ce22290af88c20312855c5350b51427e22685e0a12311cc273508d85320cbc8b6508b80b2) (ReplayFast.packedGroup 6 0x10ac0418ee880cf058c033474d82c6033c1cd47498e9a058c02f80631b1a0484052805d0de203f46a886750e923cf40af87329aa3017c03180cf005e02f4058846508223dec1f48f73079210ac3508ee723761cfa3a6c121014a033c01780bd01621d3423292c1082238746a892fa9a5700bc6954d5181fa018c02f862f1c8e36347088d5102be03ac0a68da707421d6270ec0bd01624b04232806308564bec318862d1c220f9c2698e1c8e9b048405280cf005e1d34726cd2b0da51d3628d8121019e063c3a4c063014a04843a4814d0e9a3abc78683e91e211d360318d51258d1d260a5806300ba1bc405c80b1003a005404b842b02861d247088e6e8e9302c400a80970842018c02e86f107ce39bc3098e1d0a4e13c239fc14d0196020a1f6c14d1b65048609080a501fa393402e806309723adc74a83ed0e9e197c268873f08b61d342c6859325651cfe3a0806300ba008400a873f07760e7475343ed80c6017475b8749072e0fb2726c05d00c63acc26284bd0e9e1d0471cc6611b47186c2514743806a032c6d347378c4a129a2c0c3b10553465c2534121814a018c02e92c51d66136c7b284f309aa03f405e80b108ca1d1427a874308f613c420e84a6814b018c02e85811ef2029409092c11c9a1cdc8a34121814a3de47bb806300ba0484154852d1cc10aa602e82a90a5a397a154c05d07b614b47334121814a3de4031805d02421f3474a4121824202947bc858100c601747268da31d4e3adc031805d0de20aa471c8e6f9e7a19d2154c05d00c61bc40b380cb007219d405d806300ba007c73785fb0b5e17d496d8e8b048a3ae4758827d1d0a10fc2b282a89cdf02f405d80b100c60174029801f08ce10442da841f048a3ac4742843705061b1c12882531d16086c7374f3d817a02c421692e708cd39e602f805d09661b72726c05d003a005431986310236342a6d1c5811ef2029439bc4b30e5f017c02e8e4d07b6395a090c0a51ef2018c030805d1cf639e41ed8e7e814b018c03090691e7a0fa47fe81211e7a0fa483480631e8a02947d18674814f0c44053439b9b460f22090cf3d07d241a41cd872f024206dc0d980bb00c6007c80c8fd504ca0912397c0631e890e6e7bc92ec83b31a7c1e441219e7a00cc1f490691eee1604031805f00a6007400a8f7b02d64b0495f851b1f52033c39783c90d421a9434a86d5031e052c08a82ed05fe3f5439b812103b20e6c34952bf8a5a4b0279ecf7920d2029479e92c100c6384433a4f3d80c63de4834902d1eee3cf400e801526061d243a784d1257d1d262c785970b2a1d243a68747260b16ac93753039ef241a4031906aa5db018c972506987c60f742c08f7900be12cc7ba4f79a5d63ddc010801d002a4bb424f8f79077e046c17f85590c3e41a2976c05d25da160402f84b31c7e0f8c78c5301846a424a97fc5c30ad94bc62e1833f222946267239188a5db391c75792faa5d7391c757805d25af35d433a4f77a5ae02947bb83dd07c60f8497892ec9eef4b5c031805f25d63ddc1f58f7aa5d74b5c2c084ad014a018c97552fd9d5e3d0a96bc06300ba4b5c7598d2d0e2a3aae75f83db23123aaa96bc05d25ae391c75792fd07be1ae433a52fda5ae391c97dc063258f01748a3c6f10ce941b61ef83e51d4d419e8a380709e873d0c83383eb20d53d0e1f38f428d930f741f183e120d916062c086c925de4b1a97cc1b713254bd60e882f6a5df0f741f092ef25e3391c70a52ef87c20f8c1ee80a525db19d4757906ca58f160436480a500c64b1c975ce1d20ee0fa48c4906693ff0a0c4ff52c78d920fac1f380a500c641ac71091898cea3abe05e80b108524b742334d278fda0a9c3ca46c98b021b2405e80b100c60174963846725d63abc1ef83e51d4e4b748c4805d00c6349c33a4eafa5d6018c02e8eb700be01742578e5687b33adc1ec8eaea5d702c405e84672312017469680631d6619d475f92dd07b63aaa973c01523024b7e2d78674a58f1604031805d258e4b7c971ceb31d560f6c75f52dfa58e4b5e031805d25ae3a9c1f28eb6a5af01741ec83df1d5d4b1e2c086c9231210a47238674a31302f405c9188a5871be415652bd82c6064a7a4c25104aa39aa75ac2531d05391e01080150c6218bc1df46c980c6017475e8eb507be3b0a2c0c6c90b02018c02e8021002a391c29387791d6a3b0c1ed8f491d5941a624f92f51ef3127c7bc4fa3803a005431986310235391e3648e4707ba0fa4031852720f1391e36492d70b02149c7234f79804200541df85b10775391e0528021002a391c7a4852d1f453d2624f8f489c8f018c02f801d002a033c95e9069206e3de424f81630236045c17f814b1c8e3f4a95ec3e3257a127c83752bda0de029401080151e930efc1dd85b125e9391e6d182328f9f18bc35946c9a57a1b223e6ce9b07b63a4a364c6c925ae1f341f183cb25d61f3a3e6d2d71eca1f4c02e87cd0f9e163c7238ebe8f9b02f405c80b125de4b1a364d2d71eca1f4c031805d0d921f343dc84cb25be3acc8338f4387d241da3e6d2bd0d9202f405c80631c8e41d497184a08d934b5c7b287d30d921ee426584d31eca1f4c031907725e2163c3e746c9a5ae16047b287d30d92018c24f83b10f9a165472390769e83180c1794e47a5ae3d9426287d28d9302f405884648b031b2496b805d00c6))) (q (ReplayFast.packedGroup 6 0x18bc3dd80610c22183403185830c5e1f6c3ac87e70fd61f8c07f85c31af149ce2e19114943b116c6904a1b82de03123e0c3ef045e19b433a84010f821d548c4860d0d1618bc50d8a1c8f831004336822f07de19d43e0845d23d51f0631787c0a42b073417b52118b220d5a901c0ff05e548062dc85fc9997163c66551f18a6216a278ec0ff05ed1dbe052876e9ae707a42af47df898e132460a47dba1561f7c8a987da92470e846d8475ba19e248a3acc75921561d6a3cec0a50f391eee3de90ab0f7535862c9927c9a8706240a74053884210040298d429a9b13045f44d438eaa11ac16282770376092c14d85fc9a7718bc33a4d218d1a1a2c3278e129a2f03fc8d94d0f81fe062478e4d0b8032005c12580bf02811d5605a80b30496008c0a0472d8c961a2a08ec0ef02391b1e0c48bcc8d5f0e5c87441ab82de06aa029c4210802100c336822f049a04fc197823f0cea1834345805323d600a407381e704ed05b6161827680a718bc31683ef0822005408e841d0f821abc031806100ba014c3aa816d01fe0294396416d9aee35b46b88d611ae6342c0b68039051210ec06486c68eab018402f8d4d1a6e34ec6a180ff06221d523e0c77321561dd2357c7bf0f821abc89d472d80c2017c02e872d0eaa348468b83111a1d47ae11e813d01892d4e8678b5722a62d4a8c4c299242605e400e80c496a3433c5a8516794b242ac52e4a1d943a2a4c8b58a10a28f124430482f2924b433c49250ef81fe054a863d13b12c5431614d85e2943716a430385350656286a834c47124ad40fe2648840a0330624292500d87421dba7fec5870e5d0fb606583ec9f4718fc97f4f9b80b248527a1c0cf031d1b263648f429f1316f49394f7b8b0e480a7bcc2932421386e01a8e1a9eef11e427442b381a60aca686c4351a192ab60728aac8e5b00b4396451582f614523b1c17b0ec51cfe01a873e9e9b16148d64e79853e47c26a7c1811a9d37d618c91609abf036c6af472780ae1c9a6d2c66d0cde051c01281450182103c0bc80708fc302e402e80630de219b405e866b1cf214643bc47dd85c20cca3ecc17b1b491ede0bd8df48f63102c204847b0f5f0e1425347ad8ad61a723c8c60509cd1e3622084088f13114c14d80c48ec314dc2d447358ec21cd23c3c61d06651da631d86568ec3431c3b04767a1fe15ec2bc844f1b1e08442ad476180ee01cc03a87670b6616ac2d887af0f621d842d3915324d616a42dc87b70e96181c327868904b20cd4153878d064a1e1a3b3c76900e601d43d685b50b5a1d9c3ee87d904b20a9c3c8807700ea169c8a9926b0b5216e43f0874b0c0e193c344832b06921e223b4cf770ed216d47a64f7780ea01cc7b9c1d104b51da686287689e9b43143d747878f0e0d243db4f3d8c8219ea788c64d0cc53ba6250861b0cc13b9e313857e9d5b034434e4eab849e0fe2709c44d0536178234ece130d39080e0db820296c716442c58b629d4f40fc82585a1201939be1d18db09c8f13f43704e218b2616342cb8ce69c3b387460f85bb184938762e185bd1831384644e858b112d381e51c8be901fe24d26f4c5850b26164460e4da7982a48046074da581f64a626c6c1b3051207f26a8c0d51c0d34be47c88fd074623ea696c17b023d34ae3158d290f9b150401447b98992195a3a9c1c121dd145622584ed0a29177e0dc820c8bbb177406185de8e5f18e432c46af897e130c3dc44b585b2182a1ccc56b254504861ef8e56814b0484052839907c60f7402f8f7500be017436e91888733017c02e81210dba029468786751d5e1cba090c0a5073212d43a980a507c60f7409083990a4e1aba3a9c399014a1d4c25ac4b509b51d4e0908399014a017429384b31d5a0f6c761474788e6123a090c3990242146c26d81210a36029425ac4b31ec904861cc8121014a008400a8745096a197c26892b5255d12d61cc874f09b21d4c1cc84b9014a0ec425a87470b2a195a3a9c0a500c601840108015077a4abc25984b50afa4ab42dc864f0cf61d4a1f6c03507d91d8e27681428e93034c74746af896641ba1cdc163019e00bc1cd4693890a18aa1ccc0a525de0e6425780a48733017469687151d560292090c05d0242029497587cc84731aac041412180c64bac97240a5814a08e4723812100c6017437883990ce9029611c8e47014a018c02e86f10d2508e6052812100c6017437882390d263d0a34dc2a706d11a4e95f86748733018c97e423980c6391c71083e91c21029609080a500c61d247ca869b1f1e08e40318da500ba1bc4737423980c6017c7a680eb00c23e240178053004200547748073019208e469586af0106104410d8f83046606cc35086930ec60e640828f9f090e0eea695c0631dd20324695423980c63ba4064805f1e9a01847c4802f029608e47cd81690e0908e600e80b902820c8c03192131f1608e4129821b1f0508e603080631f1206dc14180c91a5e08e234dc0a500c6017c3a48f4d01d601847c481210172007434d827d0d3e38a48b38de91f3635440a58d8d1dd2484c0a08f8b064647aa6c6c0a502421d240318d510296017c7a680eb00c23e2434d869f22ce37a435386f904fa03440588015012a09341b282ac9aa3018c02f8f4d01d601847c4869b0d421d8c8dd80d1005e04142438d511f3e0fa47d44d5180c6008400a83bb0822) (q (ReplayFast.packedGroup 6 0x256a9bbca4b149a47c62e29136a28f2c6425c91468f3f00543cf844108120e4c8bf4d3da3e21572685c1cd05e11eee1168d5104ed1e7e3cf82c922b234f41f7801526ee1eec3cf91591a164dec64c8c97186a18dc20a8af105b219642a482f0a6f708bc9bcc3ef215534f67888d3ca6ef1eec685822f002a04e41f790ab240224fc07f922f15c11eee68581390f7632144ab875916214bf66c38cec8f771e7c11782c907de1eea8acc66f06924562685c79f045e00541f78d0a9a7b17f42208d3c9a17459c68590ab149e48061d184149a170b2454087bba402169a3cfc22f02720fbc3cf92e7250a1eec68590ab25fa4dce64b8ffd19194bf685592fd26d325843ac8b22a5fb4a1425f90ab22663ff497e4d0ba50a1eec9b48d0b19094da69b4876119054da63b089550eb22c3a3ddd3650f7642ac7fe8a888f772a043b08a7e8f3f4da4117801526ce04e433783ef0f3e1eec8558c9926e64cbc9bac4c517d94dce320865b265d1eee6458c850ec2190464185a90b4e14c430385b925b6322432d82f3098a381a3cfc66f1b0e4da4117801502720fbc3cf90ab0f7612fc4b08c6126e303fc8f5c3a3218f11c424a47bba1561eec07f913318c22eb61d184968f77431c4b0479fa6d208bc09c83ef175a1eec25c852f01ca11043cf91ea8f774c0c07f87baa60711c42484bad9a162eb425f84bb199d342e676892512ad2eb6117930301fe342c8d98bac9a1708bc98180ff2266342c67a833f16294c0e981894ea6df03fc89953698cde361c1f78015045e459c9b39365250e183430893691502293c9b6c4bf26d711c491f5369a156169c54385b90b8a15e453f5367871611242044d0b9a1634148e58cd89a1742ac68591cb199d4d9654290ab15214d8e0f482708f0f1e1c345536185b24d7e23c860aa6bb2ba419f8c74a6b729545108a0714ae298453184f7067e440a9acc5b9226d108633782c904e209cc22b86db081e1854012833302f2050a00ac01508420b141395357897644ea9aac44108d54d4e0c488cca6a30424014534f8c624a1a988c18926214d3632084fd0cfd4d2e84d8b06a69303041ad48038312200a9a3c4db09454d162c8859318454d0e2c98550a683006c1c2933ea25f0ecc897533f894e4cf607781149bcf379c29747a7814a1e9a3c5c0a50f151e7e3d190ab014a1e7a3d1c0a50f4504766148cfd0b1233ca00ac015023a4c840a4933b8046009412580c3081d4c8605f80c126410d660bc83589a4319143054cb19982423c66c4c6b8046052208ec015023a19bc69d8c6b045e0fbc690930f19614ce619a8314a66f0b6417a4c6b8cde34ec6358d2111d623bc90888daa657426c590516580424caa635c66f18d64594997cd87192d45961f79090a21b060c1b244e989d2336a635cd871981047600a822f07de4c4c997811d18d6459499b910d267248dc22d8c76a46f18dc91b5339845e42aa99bc3ef215623828b2c66f1b0e0fbc6859165215632228b2c66f07de42ac6c383ef2566116c6674d0ba15633d2635d313045e0fbc685933722ca42ac63551658c6e116c11783ef215645946505327a64e115c010840ea66f0fbc8558cb49a1719bc6c383ef215632ca08ec015265e0fbc99b811d193244f468544e181fa0bca08ec45b09c20474886c63722191386239866f1b0e0fbc66c84e11a094cde997866f1b0e31bc6618cc10c6e459422d8ca4a66b0b1413b53338c860cfc33e53318c7a1962690c32f1a414cbe337832f22b14cb6012801b02354cae05e840ea65311042ab8393081d4c9e22b845f02620312992c6750c1a1a1a658d0ab1962454c65a532381fe0ca2987c7910b511f8e1c9930e839307243f153218496009c20752eb94aa4bac52e531f8992132c603531d8992132c604531b872e155a98cc17701ea050a98bc0e508d54c563278578a62719bc69d531189ea1482987c3850aad4c361a48d20a61711342f1530988e613a2983cd0525663302975d2eb14c54c0e85585a912b217fc8b24909a43e242297ec0ff12b94bee29c92daa5df14cc2c2854aa5db06242638524a0f713f483d52eb94be3e2452b52c5a58a3252973c62d250d4b9626a8668a5b719342bc52c7843e088413b507b879641ea962c5c319194b064af80ff1929306e2de85c518354afe2de85c519a5323e2de85c5191d4ad607f8808a56711cc27052af8c96373a951ccc919fe30ac1e584f520e94a6607f87f48f771eec4ac522b8cde0d448ac492588e224928c4d091194945666ed868a943b0b2422b840f004a0cbc0a1816f06ed005650e8014a18b11c48ac4a1d8272100420181370266024c50e8277218a0b0c71150c5803e02ec1254a1d8376079c50e4d79817e06b26bbc5bb192535b626192329a17116c63d4b778672472a5a9c3a121d52d461608276964b12f444c4a1d849602ec014492581fe45623f5c0ff24551f8e0dd85588fb719b433a47c1897e48ca3ddd09b12391d6607f922e8eab03fc248411d99b6487c592405383ea157200ac0530f820054685811d0cda0fbc117840108b61d548c48a1d218a1d6433a475b92ca03fc64d47598c5e1d64855875b0fb61eec07f8b528fb7433c5b54759924a1d643dd80ff16a11eee6bb8d6d0cf235e23acd0cf16ed0056197866d0cea183434587c1080208bc1f7845d23d6005408e845b218a) (ReplayFast.packedGroup 6 0x4bf697e8c85192e49c42ca8beca5fb10041f7913b0f7f32243df92fd1739479e1678372932f271c4e591e7132d459e1f7879f03aa1d745398d2f08021dc4510928722ce18541178333027a0d146d54d2f9a5e4cdc9bd9375192d4dee99b937b277e32240e8922d1b620f945f853bf8c6e1964261938598ee16545f3537b939a130c4e25337a276406463f4d2f94ae29840c484c30a4929ce5318c99139e322c0e8922d14e64b9c64f4a738b2a2fca4a7c4c7229d1d76989875c9213124424b8609072e4e1417a477389de18aa3aec1d508b624243b981d50f3e253c5398d2f027229cc20092e707de1d7449692fda26e16e49df4a7382724b9c4ac494f92121dcc3cf894f14e634be09c8915120225840e88d2f074224da50ac07904b9253e3b9879f129e04e450a521f96164eb44f04a158fe21fbc0e88db107421fda4a7c139129d256e19a867e929f253c4ad891d12230cfc8e5490992121dcc9bd49098ee6075422d8139121224424c2ca15243e29f23b9c1d50f3e1dcc4c280ff124a29cc97e81d125ce4cdc5914f1d83a23c7297ec66f1b0e27e2539c66f25f9262e07f9133099630424c2c79f03aa1dcc07f83ef14e64f2497a80ff278648bc4c58979273a0e844c28943092d4f2607f83ef245e2c5458b939d228e2c3a9e1c9b10742125c263845b13c1125617b82f30c12180c24a85490cb129ce0ea89250ee71dcc5408b53147924360c183688ee70fbc539890d0ee52a1e14d8332921b100433783ef121a44dc2dc8a871b0e1ddc9dfc13d21ea17f2543cb53143d24369df8a032136132422d890c941b426c507477387de29cc2008a870ee628345138643250e185409e90f50bfa16e42d391c50cf929ce539913708b616e42fe82a306d20d8c0c493c2a78f28dc9e38a0a94e70d7c5438a0d067e116c53953c78996426a187c2d1061d4f0e505833f14f94efe2ca927ca763062441b490d94fa24342ca8a36921b12fc93841d58f3e04e49cf890d03aa23ec48d8945275a243a9c5c64b0d0d07563cf81d5273e24341f7938b13964e6c61a538ba2b20fbc9c5899727362e3a9c5c3ef27154ebe89b85b90d0e192c57a93ad13994e2e61891370b721a3419a938b06c530c6618939b138d260e3238230921b1e7c0ea8139250a260c48693af127e24044ae895707460744299854ea75f0fbc09c928527624a149df9201275e23e29dfc955277e25629d8cae124024ec447c4ae192aa247429b864705b212d432d848905e5243609c83ef121a4804489498383aa1e7c9e18ae10f3e07549e183ef124a03fc4c19201226e16e4343864b245e2b924c1c0ff15ba260c03f8419073a4f169178aca930748bc4c14adda45e2b729e1c3ef272a4a141f78973250a293490093c194fe2a149dfc537277b192c34393598b72168a526ca511496192c9ac868692e7249c9cd8929949a3ff4525492792e23ff44b941d582720754494894d121e249c9cf8944924f0fbc4a4939d128e4d9c89b85b90afa07ec8b489272752246a494c79f03aa24a44e58c35277701fc9d9c3ef082d24a69cf81d50f3e24a29d3c049013924a61f793671251479e8f39136925324a49d393b327734e6c61881d1276f0bc416c8ad6a7674e744e389c9226e16e42be93b322d2265a9d9c1fb12fa4ea616c90eca74f30ec9cd89ce925325ac9cd8a4483ab04e43cf81d5275224a449f890112764e7c4ab493b83a20e8c49d89611a5f153c3028533091e25744a1c4b9163124ee2a78605097e123a494d39f0f3e04e40ea93a926f64ea41f78d2f125224ec9bf895b12b24e747888954927724ec4a193a7123214d40e8848b1a8b0b646a24929a6ce0fbc9d9937f12b624a44ac939d08822554204864d072615e448e93b58b724cca9d9d36707de250449d8943088244dc9ce84090b7224f41c992da9a5f0fbc47c8d2f08294dee09c937aa76324ec9d7c919275b07448bb537b897e4dea9d4c8f7273e0fbc9d48914a757187433153a9921a244c9bfc3a3215610641298e6e83ab4e7c3cf81d526fe2b8607f83ef274a4e6c5708c52a52f0e4494b53a5937a47ac4f3537f87de4e7c9ca41d5a73e07524dcc1cd25ed07560ea879f26fe26e407f93a5274f0fbc62c939d25ea4e8662b914718a126e607f83ef137248044f689eb273a451c4f249b9a6ce0fbc4dc89c1137e44dc9ce85b913764b6c1c9878ca6ff0fbc9bf83ef274218dc9d193a580fe43ba9d1c0ff0cb60bdc26581d117b14e8607f939b18b34bd462c537fa74218dc07f937f0cb60bcc2658609092a0e8c4d4537f93720d5c17b82f30a924dfa9d0c9ed240227020eac1d5273f1f8c3c6539d8a6e17142d14a73944e43e453953778c9a15f487f82150bf901f603e90aa83ab1e7c0ea51e78b7245a20eac3ef273e0c8c9ce937700fb0e8c89b8287083239bc03f807d036a07548f35377a73a0fbc9b38a5326ee44dc2dc857d0bfa1104073813d1c014e761f7939ca73f42ac9ceca4b12e24e6e03f841695c326f4570939983a24cda9cbc44d01894e564ba8a81149e4e4e1d1939180fe10629c7c049012d4e3616c8d0aa7170a8c2fe5389854609c29c3c4cb0cb54df69178b0aa503161c940479f802a04e43cf937ca70b07342af538381fe4e06179937f8c1212529bec2c504e209cc0f380db012d4dee32d86010c6e197484b848f0a92))))) (q (q (q (ReplayFast.packedGroup 6 0x43841f7844108be103c9438027072618543068915068a0ccc11787530b064c3c47e4915818a09141a38332884316b448a8a1d08412456164891c91fb31d49ce8c6c8f3f01f40ea8915127a0bbc03e875d129a1d7422d83ef11fa4a143cf875d07de18f44aa85b90cb644dc6a68c7692ab11044aa493d80fa075449e896892e70d6c199496985de01f41f7896918e6423c63f496987de22bc8478c81270a0d5a486c2a31219245603e891505de298403e8969250a296c7fe81d514b125a6177807d26b5246e03e834912361a344a6844d081507562d581d492b316b46c342ef80fa0bbc3ce845722ca25542eb85ad245636aa48dc3490d1a1e1c22685d71236103a4aad16514ea1a324a6c5ad00290bbe03e82ef0b5a1d7238dc71b0e15251e08d815e927f2b9c9688c5c85df4b9c177491387460e845ee42ef927a0bbc03e891303aa0fbc49f930919824d5c65249418a8e182a49fccef152627ec682892919b50bbe97382ef127b01f448a493b80a20efa177c07d03aa0bba498c6390cb524962e2863f0cf523fe1ce8495898e1d1a177c91300fa0fbc492893121220fbc17789d911fe12260e8917716010bbe31b893b0a6a125489d84890c1612341778db092774d5c6504931a12229949ab8a6e924b0fbc49290911956332465a89db12531324493c1d1212d24964c28a96923b499c11e93269237009c122491987de423a48ac44108b6102a489c07d002a1d72487c245066523fe66792b3196523ee0e8922c8f3b01f43ae47758c3a189c2bc475d8882102a0eac7e31b7d01f61f781d50ce616bc2d585ad00fa1d74942879d027223ec3ba8945128e246c4c1894a91f74dcc6424775a50a1dd447d88fda75e322247dd28518624ee44e4898312f91dd652c8a5b140e260c530475d80fa07542d685af02721d743ba8c351292272c03f8b6d02a51dd63ae81d5027201f43ba85ab128a16bc47d81d1129923e62598ede8eeb1dd43ae81d5027201f42d583ef11f223f49cd81d10b5a4eda47ec5ad26ce16ac2d783ef139e27348559137132e08bc2dc92db0afa189c0fd897d06660b64321933891f323e457647758eba01f40ea85ad0b561dd41f793b88eeb16bc2d585ad0eea14d44da927913451dd61f793b9138d1d760ea85af0b5a04e403e896b148a243c03f85ad2766291203ec1d50b5a16ac2d7867307de01f4942879d02721d743ba88fd12ae25847fe895c91fb24946308ced272627e23bad39512291d760ea85ad00fa04e4339879d0eea1d7447e85ad0b560fbc47f895926fe250247fd2850b5a0fbc47f937f127a260c48c48ffa50a16ac09c8ae091fb16bc47e8139120923f647e92850b5e3ff409c88fe91fb16ac2d7813911f91d7633985ad0f3a4a142d585af07de1d744898a5126fe2a12489c91326fe24a2489c13912251e76337864b0e5a4abc3438409251a0e44196862a8eeb075403e85ad0b5616bc1f7877501fe1e749dd92f515b91e7607f922f10191dd694285ad0b5616bc3ba879d26fe24a452648f786921e1a3cec97327811dd694285ab0b5e1dd449889768eeb16bc2d59285124d01f60ea85ad0b5616bc1f7813900fa1dd44ab8915120224ec49f47758b5a16ac2d78775272a03fc97a80ff27491dd6629939b13cd01f61f787750f3a4dfc0ea85ab027223dc03e891d11f30b6494582f291ef1e749dd87748ff31bfc385479d83aa04e43ce85ad0ff11e7603e877503aa16b42d5879d1e3a03fc1f7939d274218dc9d1479d8b5a16ac07f8c588eeb1dd43ce83ef24011e760ea85af0b5a04e403e88f901fe48bc4bd477583aa16bc09c807d0eea16ac47e80ff124a451c4f547758b5e0fbc3ba879d26e223fc9ce89068f3b16b42d789bb23e227023bac5ab0b5e27b49ce89e480fb07542d681390b560fbc03e877526fe16b45a98a308eeb292c489807f082e292a03ec13903aa16bc1f783230b5616b447b897100fa25a23abc4f90cf507560ea87570eea04f450785d70802117c3ce80c48f7f186c345479f95ea2bb47fe8aee8eeb4c4c3ab81390f3e1dd43df89150faf24044ab93ad123d1efe50785b902720fbc942913724d225523bac75703aa1e7c3ba83ef0f7e10043eb80ff25ea262a514c4b92511262e07f922f130d1f5e50785d713161f5c6768a290e591efe50785b90cde361c3df4a8185b2191c30547bfa26e1efa507c66f26491efe07f8925245e2c523bad28508021efc54087751512283c3968a75869e28a61a88daa941f3ff454847bfa50a0fbc3df86531263192c34385b9226e4f023dfd159250a0fbc22d87bf145e28945138a2909924a023dfc75d0f7e24c45208a850b122a32498d3c70992196c84d8639141d1efe3df8a7b150a2a349b28189235a093c1b447bf8cb2197431c84c914e91d7649389768eaf075409f879f0cde1d743df893102721d5c31784031bd925368bb891a92631efc3ae8931027225344a4894507de14d454e939d0b46251c2dc937692631d743df8139129a25144a586370cb2165449847bf8f7e1d743cf81d5027e1e7431784030cde37b6697841d0aae1894313861903de37b2697c55f0ab20ed48a44a738c6e49623dfc1d508b64b9c3df4997938e47c44e447bf8f3e07543ae8a731a5e459c20083ef132e4bf499b87bf192d4cde9ba933703a248b42ca82f105b22b1299bc4c318ed) (ReplayFast.packedGroup 6 0x312250ec7d709d20e5c21185b1143a005456e8b6d89761aba56ec66f192a32645f6932f149713342cb9270943b31ec9c1895093df165c2f9495f899a426a3ebc4e9070a1f5c48fc62f0b624a1a3f3c58d0be51f5e09c840c89d3108c00a83ef09d21f5c3f3895f1212345c3f3895f07de24244f7896127164a344b1891e93df13245b6913282ab01fc0c4815492bf23dc2d8909f1292257c9b484c913dd27ee2dc85ee93df16c4525865c92bf257c3f58d00929332544e589491736279e15391588fcf31ec4a880ff0fce431466c938b251a2c1c4b1d17712bb07342ad47e78b62427c66c931f22651f5e274842307de1f9c3eb8909123227ec4b1939b18c5246625d914e9213272c61a939b12911f5e2d887e7002a13a4211866f0fae2b743f38015084613a448485b1123249bc4ae91b293370a9c2f8495d81fe459c4ae4919a58246ca484c5b1192a3264937916719191f5e2d887d70992242448c936f12c524662d88a4b24e1242696089088faf32543eb8c988fcf13a4211879d98f6254407f922f160d13a6211801509d204e447b83ef21c21e7448c840b081a11341c9931527161f9c4cd8cb0937b0cd41b1499ba46a25564e58b9b18a6323248cc5b1213e1e741f78cb10b62255426489190cb618e49378cb692ab0fbc8478c6e8fcf325468084c90cb6180c31c82f119ee07343d1c5390ab51e761f7918918f513a609c8015084613a43d189bd0816113487083ef0fce1e744aa930725f6266a4aacc9725f625524dec4e90b620fbc93787e70f3a266e4aa92b323e12556637922b19191f9e64a8cbf2566340a3ebc5b114960d5a3d1c4e909860fbc89d879da11e330a211c0150c621e7423d8139137a2ebc62c87d70f46108c47647a3802a335c23d81390fae0e141cb88f7027e0fbc3f389550c6219bc1d987a300520b9c69589e7176e266c5c38bbf03a214cc50e49e7a2b20a9c4f38ffd13dd34ae3278d2aa2b306241b447e7870a0e5c23d863107de33ac3f38ffd19ee193c7d183b312a93e8e337802905ce34aa66bc47b02721f5c1cb86311202257c4ab8dab12c2108e2118cd68faf23dc25380fd0fae350c4424c5fa2ee247a62cc0150f3a26f45d789f7002a23dc09c847b0c62128425c8c5919ae317c4cb896099af19bc325872d27160cb49484c5988f6128425c801511ee04e42d8909f18b2317e4cb9019179131662d8890112c2257c937892b12ba314e1538c52975f321409c895113ba2ebc1cb83b1239a31225d7ccd711ee2ebc153813912a211ec25380fd18b2312403f815298b3335c2d8909f19b2155c29c8cd118a7162c2f949bd8c6200544de8c5318b216dc9434c598c62108e211928698a71e7423d84a701fa26f441088db2732215a4dec015137a27de1d88462937b005423189bd0cde16c44fb8add9b0e34124fbc79d027227dc23d84a10972453a544c3cb1f4527de23d83ef15ba16c454449bd802a1e7423d9159242231644cb495592aa10546298dab1379255662f89f712aa257a62cc3972292316467792d513f5316662c9270a423335c666921119b5456600a879d027211ec1f7915915ba49e41cb92fd24b24c2620a8c62a4b3496420a84cd17b94bf662f89f7239a257a93cc79d08f6265a92cd2710b2e2f744d68955126d456623d83b1132d292e2cb858b0aae14e460c479d8f3a0e5c00a8a4b22b20fbc93c908f197e2754657925917f549e61cb8cd713ba3334603925983a24d0a3ceca4b0c6219bc1f792591962192c9c5844d081e0e441c984a70f3a18aa92cc4e907de423c46244e987de13a46525159a2b20ec4900c3850819456687083ef22b24804205844d24b24e2c6585259a11e32fc6608cc325f647c2915c4f7259548061f785b1240232c484fd26f213d48068ac85b1123232fc661926f23e332dc8b3c63f0b861d5a8b2c5b1232d45661f78ca519b24564205844d271613a623c84e8a2b332942d8926f22b2427e325872d0d0e0d3c84f5159a4de334466b8cdb09fa4b2a8a4d1490b22165c608514999d616546104a4b9ada292a47bd30d11ed451e4ea8caf1e834eb457e4ded872636fa525ca4b190936ae0e891fc9a9b055c0a14ccf876232d62d885569497292c650c3b1191716c49944c8593ba333463bd3ad160d31662668898986316bc9434ae1870a1e3256ecc4912a225544ee4a5b89b6128200ac01514b5283e3219360802b005409c847b2682283c3c64a938ba615f414885fc95130ec42af82ef267d122624489d8950b07444a64a7589ee43ea52dca0f0eb9296638c822c949b16b49434a4b881a0e141c88996943b16542a64a0f802a27b62d6934e93cb12e432d49978942129c25c80fd132d253617a894d0a9d272623d84a122e60e1402783bc937701fc0a849b58a7a077c2ac49979e82196a4c5c5ab273d261629e81e10ab11bbe54e857c810b1bbc0424969840e15f24aac07f0832054c4a6c39701fa129a3cec0fd2299108625c84a285df11ec03ec051009a129a00ac07d03aa1e742d682ef0842297464280151237246c4e5493d8b561f8a48ecc85123707448bb8af0922b0cfc1b144218f3a16b4973842091fb322c47d89ce8f3f298c9ce8a5a88431e7c3ce807d0b5a10848b288fd089a103c013891d08be246c48a491d868a0a6c199891b8c2a4a1a47ec07d0b5a108448d82ef22ca)) (q (ReplayFast.packedGroup 6 0x496631e863915dd48f62d8801b011e0ed46df4b0b9616131c5695239995211cc63f5237a46e290453d84c714c148de91b903f099a28ca91bca370996295a91acaeb09962b22915c8d5113a131c45d52118ad64aa28f8c0a50e75471e1748332999b333425d84c3117533368e384bf199907260e48a1d943a1e728e3cc7f098a2f9a8c4c5f318f945960619159879e15f28a9c1df1a5d423e0ef879c999b12f46054c599ec63fa474c901b1f2e029c81340bd816202f23dfd155115d02f605e846a85533164666891f0f7e04e448f82a9211e20da84fc64b0692335c87b8453213d423e4188835211e0fcc41e4ccd999a0b84088911583da0c1a666c139199a0aa48ac91152466454a8acc9971081454e5488a6f247629428a6c537226716ec2d25115a46629ea879c5970b1a2a32870c57f0af208242f147bf85c2044418184a7060e0c6c23e847f03ee42a405892e90f7d3d96260882e9a5713e427a8a7099171d741ca4a1d817609124cbc4c3106d1efe04c815e85533164154479d826a00a2211c4c511250bd617a8ca885d30b9c1748028855304e43df84f3132e43247b282a90846427c253810f0212112c22781bf0f3a0e52154c91f0552265c3df86251a5606041a48511251202dc24d81ad02be0264024855a932f43cc48f89968f7f0aa43378cb10c5e1efc25380fd0212043c50e864b0e5a4e2c211834f21c245343154a1d99161efc4cbca1d094e03f44cb82f29eef0d241ba49978c120b644cb8f7699171efc2d88c8a8f7f0aa450e866f1962186c66b87bf066a44548aa887ca22b455440c91fb118d43ce8b2862508de287487989631eed43ce6b68a1c9eef2c045728b231e7b13d48534dbf9b7e10c250ec139143a3cf425380fd123e13cc9178f76a13f05ec2884f77960e2be43708ada9e7b28741548d2b06923dda50eca1d0552427c25380fd0cde32c479e872d26f93cf619a8349245e3cf2870c53b0a7206fc2f0509f85521efc154861b19ae3dde31283350cde32c44b18f3d961226048fd8ab6943b04e450e4ded85361a22695c61b02f6345e2888d0b88a61a22681c33321e618aa50ecccd1a0612a407e88d1245e2872681cccd09724d2c84d8a1c8edb04143b6818e99af0d243454cd395f2428456d4a1d95f2287456d4ccd8b624594645c4a71916056c2184cb18c5e48f2154c139055132862de86430cf5314e1c28408923b0fcc89e44238c5e19bc173853d0c550bd64ab8c4c8553108c15482f51196328448e83b109ea11e426090a717c524762608c2485eb0bd44658ca111de12e4250846f09ea429c45647cb842243fa17ac2f50b6210c43e584f518a51f2e04785b10f962472650c4f50a3d108e2118c5987621e442314c4b8b7a3cf24a1c5370b8a471c88a44238846312c154879118b2250c646c5bd18bf13e479e4943998213e4965851f128632da62cccbf09f2249465c85390ab64e3457f4423855213dc21184e298a716c4218851f0972056c2544c4ba46e0aa25dfc19d06ed24de25c84a8884711bc30489368553108c66d8cab05520e5c1d88957189d2ebe31d84c50cb50aa62118cdb19560bd423c82a92142313a590c2d705e12b762d58d86943b265c23790a08847108c45f49518c361264330491d8aae1e76312853d0a764d4425344238f3a2544211879112c20ec4625891d19ba0fcc9ce8f1119a51e764a8879105ea0aa43ce89618b7a257627e8f3c8f5f16f41f985a30c0a42823cece4718950aa62d8843102b616c415444238f221e741cb83b112ba1ebc1f9842322a60d5c16b859705e2106412989a68f5f1ebc5eb495d9896255e1f9841488470fcc8a9822f06660cd42114951994a252627e892b88f2138a3d7c597098a49c23ced13b132e12e431284a90ab603f490a47918b564c4a3abc57f0af6145622883ce85eb145417682f487874ccc57442f58f2204e487083c3002a0fbc17a8ca10816113497d879d227a4e7465c8afb0b7a190c3ab42f5802a0f0c3c8813907de0bd48478cc924722c0a17ac3ef273a44f43d785bd1942168c20685310c0e0e441c284a701fa257417a47af95fe32e416c8ca10a720bc420681cd070a156a3cec79d24d6423c65e479da11e331a3c8c01502720f0c3ce83ef0f5e3c443c88cdf24d633523c8d39d0f224afc651864309fa19ea3d7c7af19c2337c586863d0cb2165c60647af87de1e4416c892b0f5d24de27084a692570b642d883b11bda342c2ae479196121e4457c479d82720fbc48e879d17422ed43c8c5bd0f22168a3cec3ef0272247493590e112561e7466a85390c9a4bec2bf844d053e178a3cec79d084524ae317866f125619d416c85b10f5f0bcc20680fd07221eba495c62f0cde19d42d8840d07220e144cb8b0a923b329c66f8bb11612242627e90fa8faf16c4937479d867e3ddc57c44e98b620ec493744238b7a168c2ff867c87871e741e1842309d21f5c4848d171201242621183c30f3a13a43eb890903a2345c62f49099a2e255a3ebc9dd12a23c74666479d8786321409c83ef211e451a274c91d13950f0e21184e90fae24243ce801511ee0e5c4a4801511ee287449580ff126e0f0c5c3493781fe48bc9768ace9257240449b892b054e27bc4b0938b0b7217c250ed2c1245e2c82484c7d709d20e5c21183ef143a2b74484891926112b764ee89512722) (q (ReplayFast.packedGroup 6 0x294c623894f17a9294e49f9221115924fe154893f1162294c3e48bf494a711cc529839d097a123a529cc0718b6303249fd155127d29160148a1d01760d6c3ee44b7a5fa12da49fc2a9115e24fc44849c5821a07dc183493f873a131c874479f83160aa448f89c50f3e28dc5248a5714ca0e7425e87468f3f1e7c5298a47244229123cfcad715ce23fc52e83f325d624fc3cf4ae7948628f41f98f89273a28fc49f8a3a95af29543e48a34938b0c6c972418b8272062a23bc0190046046a0c5c2ed15c6062c88382a905da271423b88b715ae48844774ad79232330a25bd22111fe309223bc47705520bb4571818b138a12dc8aa8c7509f2198c492864d18d912de33792fd15ba12ec23888cb0c8213e433d84b7124a16e42de83c525f632e253ac31f226911de15482ed15c6062c4e29107123e11dc6318c352442310223bc91f1e2211da49fc5ab0c9a4c142e4d2f70b9243fa23bca75127e311c9d58476927f11cc578893e94eb30ec5788c2c8f8b16f46bb45cb86c613cc19a872c83172b8c0c582a909f7135494444e587e64284272860509e64ef20c5c139138a0aa453a85cb09f6158479e818b0be34554465418b95ae2b9c0c585bd0f8a26645c08b91257e131c20d848f0be2181412885a48f8b4ccc4cd897e83172bfc4eb87c5174e0b640c5917695cf31c41e1cb950b7a0f0a27dc5cb14ea27141548ae909f632ac5cc847315ce4bf462e4ae796520b645734b29a4ae2b9e5948c7d15cd13ee15484fa986732e457d8ba3183f16f49994b99998e32f44ed8bab171f16ec4cd4af1a27a13dc91083f3124a30ca574c5cb14ea2714154923d017a0e5c57883ad026a04c42d88ae90c4e0ba42ac938d0ef92ba62d8923d03920ccc1ad80bb15d12bc65c78af108e61d1c2638ad525a2307a578cc93173e273c64e8af117e52e3e27b9221124a323c5779333173102f691e85b1017a49e22e5cae30cde2b722e4c0510a720eec1c182110afd13ee56b8b8f09f60b644889069174513ee57d81cf89f224920c5d33321f643b493281cf0b96172427d818aa11f187487f4b8f98da2e549ae921895af44f491084f707e62e3c87d8ad694eb29d44e24f3d95c6193429c85b1247a423c2ab4af18b1a425253ac2a914ea45546614a7594ea48845d2891115f929d66378b9b14ea2bc2655cc3b18ea324c64e8c7d87e649aa63cc2a70bdd30fe1cb848e938b2b8c61f864b0cc62b8c61f8c7911a204e448f82a9138a229497e88be938b27146178b9718fa31a415383f306c60cd43968ca589e6139263ccc3f15c64a2425c891f055216ac09c8ca518f22bac16c82f1039a157c1cb8cab0e8e22fa655c9c518d24b041f9825308312bae5758cd308e62be263ccc2f15b631e461e4ca598f62c1c6528c79a2ee1d1c0e683970abd316e27e90a6987f04e41548c3f18b631e463f8101117d31fe62792fd195531e66349227185d316e63d8ca519b604062398100987f2b8c3378c098b62361a574d1530f392b8e09c801295bf472c6834ab188961022539cbe7138a2e5c63e8597054e4622508c4731e7a2a42502c5b90d0e27be279851e92f7426c5084963840e15fa23bc943187d0bd62d592f6820313f4271407b8b56157a009c91f00260aa491b807b14a229045308d2314dd01ee009891f055248dc03d810121362822080c1011a46426c5014101a136281203dc013055248dc84d8a068027247c009807b05ea040423b8bff188a1f261ce90ea88ef0aa423b8ccd08e61d1c1ce87c7a142308a23bc47318c22f8457284c705b21d1c92b839718b614e44b141018992040423b909b09922b1c1ce9131091d11de080847309921d1c84d839d21422b3a080c4c90202426c56c41018992426c3a3897b15860e5c8828adf0c9e4c145718597212a147c0808ab085eb11dc6268c0b19b20e7417a47af89e64a1223bd2b309964c7c5eb92fd17e904062798cd680f70aa403d801302022bd46398c97139a30e416c83f3082e0bc4129930e8203040423b8ae912be2f9223bc477099a2b145f682d907e60bc40e68957072e157c2ad85ab0a722fbc9358c7888ef426c5788ac512fa0fcc88284150a3e2bbc1cb84f30c9e4c1466b8af3156611d615389ee82032b5c4af8bd280f730bc63f8aeb17ce31a463d863d07e6196c983865880270aa453987af181242445ff8b0119821f1c3e489d9188a3324263839d05b2123c24b841b0a3e1054302847508ee040403d843709f60bc40e78253002616942e591a49813132484d8c0922762c0a604c4c921361d1c604839d15aa4ab45674c0995ce26e627b851e8f5f0aa4539923925224acc265931f246a2f5c5fa83f30f5e0b649ce8c0905e230142d589b8a567426c56d8ac91a462be2539d309256631d45f28a7318e54ace989930d099a4acc5f95313992e30e448e8c9ea61b4c3484d8af1123a2bda986d2b318754c266178c7f15d632045f38c6918f60fcc31e865b06ae4c1e1f28414a473313491c8ca921423362848d2212122319c1f98d04a5fb11cc85052ed8032009c1dd52e9808a089a960cc2f18d231ec1f9930ea57f2e041ce8b90a56744ec2668bd317ca24745f652ad87e64aca948cc0d19564a442658746a44311cc91052a983de157a948cc4f073a303293cc55724e314f429d879ca11f0eb4956908f0ab131e65f584cd18f1) (ReplayFast.packedGroup 6 0x19bc4ac895b0be221fc0e9823993c6260460f89de83a717c409c895b0cde256443f8af10fba08bc20885350296295c2d48c4114921a6c2de85c1211209640b287d503a6032c843823895e319bc4ac833514af47ec524ccdf16122424653495b827204c44ad83350be22bc440d8a57149207448bb82f10c12334a524ca6509ca292252bc66f12b2295c8fd8a7996124eb453c4a578a6a2adc5d08a5714492bc609c813112b60cb451384fa92e3113c2be495b8e5a30f42884925897219822f8c0130be204e48aa88c08be317c449289710272256a4a6c2d9192a11bc4a6495b92b6455462e495ba2aa190427c8af112b633664eb93ad15fd317657e93ad13a925c64928971027231744774cab9e2232f262ec53518ba11e46554c5d98ba276a655c85d192b0b646eb4b0396064ae463a4c7b89ea232a492c5f112e231ec64a81391a5620f48aa89251e2229a264ac5f105c20c6c181815723360dd263dc971108617c44b882e106360c0c09c80fd022245548d98c7498cb13cc33f495b863e0b3c4ad837298c712ec9b54af199422bc262ec1d122ee2c0a2f8d1550be1316e1f9937e923b044418145f18be225c409c88cb09f243ec42745f1910a316c4b885f11116247443c4c5b827221f2627c333066a47ea626c31d0cc9312e84485a1133531261cb854e95e3190433d85bd15f917c62f881390cde25645789155118d2bc627c9155189623122f8c971027217c256bd29f044d270605980c108d50966153825892e32b5c4b8499da25e0eac1744971938218b494385ad002625c44ce8af1104623740e8917710b12bc6578893f10392bc657889ef8b2617b42dc938b098227ba578c81303a22afc2c989fa957f45dc424499d92e2270431692870b5a004c5788bb9133a4eb455f4af192e2004c57888809723164c47d4af190220744178860705b215342c98aae92e3270431692870b5a004c4b88af1107d14865c8852095e320e44168c4d101525c64b882e1144f04448d449718272270431692870b5a004c6248a27106625c45418a3f15e229b24b8c839189a259c2c98970989b27ec4bac593105d25c64ba896724fa25c24fdc2a723f60cd44fd90f69893192c18e84d50cc928ae14d90f6944f287c5158a27144235845164c438b2649ea620c5350b4930f687b84530e5930d62d6805d00c202c495d82d5044d30be225851097c7018c6ad4b9b804e12125ccc34f21ee0a6c3ee4b959226123a594c1d105e127060098b2911b62ca44b78013138248ec09c88c0972716248d64b2992de2ca441e8821275a215a594c96f00262ca45c989c1073e2e546d881d1027220625cac13910692e4e009896f165220bc09c8ac7275a2692594cb2913820e7c4ab4b9189e643743964b29a4762ca251ecacf135a4eb451e4b2993422b0c9d68a3095e3131c574c3a10e8d2b9e1d08a3095c70444254830700a234a41de4ad78272427a547ca47114623047378a6783a22062523ca6726d6291a539c1d11cdd29ae29a8a5785b2294e23c8dd694970e8c3a349c1914e20c440a93ad109525be18e924492ab0e8c93d47bd81fa1ed625c84908e83011c08d45cb8cde340a154c4c1111d004e09c8012831712f44494013923e004a080c0c108c9004e3378cb10552004c0c5810115c61d0453b8a651492295c53c8473213e25bc51282a70b951d0684f874112ea2a3c515899b0b724a249c584b913dd1d06325874112da29b4511899b0b7216ec9c58a690ecf14e43b34741a47620c2080c2e122221d0408082a914e61f04080474185c2444408082e1138a0aa4009862f0cde1d0452587b513961ef45cd9271133625542dc864f0af615e431582071381292e1548c9509924caa3a0c10105521d043da88ae8e830aa452588a105c227141f981ed055210541cb855b0e8249c2525c1010f6b0b840f69231060d172e2e590a682031ed408088c893830e343ce47b58f6a0404476493f854e24fa4a7c31b24891ed63da82a9020222ea49fc99b06c616e419a90f68f6b040497e88aa8f4b0cd411787dc8f3f16e44cd4637814a1e9225bc4f70cfd12561f988aa82030b8408044758896102a080c31d221102f60f6855a802702f400982e12222247c154810108ea31ec6408c691c8e30ba23ac101017a12dc24a847519b23124603931f1a4512565fa8495195112de9488ce088eb02f4080847525fa313424ac637270d11d697e8bd682030aa405e8101117a22bc27b81c9999a147a080c1011196040405e81c9098e11d489d8c4488eb02f408087c903934d5c5ff4101817a004c17089c5039216ac9108101098e23fc3da927126361d1a0e4c1c908ea33045fd8cc3149632fa23ad22118c623fc08041c9839212546648bab1802276c23a8cc6892b072424a84b7188a292c62144b783921f2424ac9a5170224fc5fe41c9a442040447f8b9318ce319423a89c0820312dc5f140bd831619bc3cf8101247a2b7405e83ad0392125453e8a77144a25bc49f8a78892b1e7c080923d0cde2b7405e83ad0392062c154849512d6297452f8a63127e288224ac79f020248f43378add017a0eb40e48397031612545358a7112da29b4511893f8b7a266a24ac4950316488452141c98b6207243ee8179026a24fc697801f148924fe0f18a44820324fc154894f185e313c0808c3c929f0aa449f88a1127e)))) (q (q (ReplayFast.packedGroup 6 0x26fa3d9c7e901761e6423c87ed0a6a1ecc17689b714962b924dbc479192a2bd23f6cc97247e31823d9c7e901761e6423c80130cde26dc5258a510f6618cc33a85b702621fb24dbc479130f428461c47a9992a25f23ccc79908f22e5445b479988f2004c3378d870b6e04c43d4848f0f321fb627184f30ed51ea627184f30ed642843d447e9817604e43f48a6518e51fa609c87e90fda270c9b589b68fdb3d040e882ed0a6a153c4488a8f073e30b23f4c13912de1f965238a548eef0e845ea476ba2321a1a05dc139082202ec3b5860d13a211e432586350eee27e44c487818a6a12d23bbc1390c96104430689d1002604c427184f30ee21ef49d687808ee30d3c199829b0d191dae00987e501761dac3b88479002604c427184f30d160d3c3d387bc8ee304e400981350cde18b46c3897b02620da41a782ed186a1ef23b5c0bb0272232409c8013026a19bc316895912f618ac29891470ed625fc95c89c28ed723ec448859319b102ee05d876b0eee1dc23f2c1a106920ddc0988333051e1f0e3e182448eef1834325864f149a2a444bb8a8d133a2a523b8c0bb0ed6004c3b8877708f204c427184f30f7a0d3c3454771802618b409a813912f60da41a781310f7a1dc480687468f1f1e3c009476b80261dac0d083490f2b0c641ba476b8c6629343ca864b0c9e11e44c387e90ed61fb44ce87e4930f04c4009864f0c66293449f833309c613cc346829b1bfd24fe1a787bc8f87007c3de4795802618cc5268139026a25ec3c58369066a1f0c3ca876b1a4e0d8a3e1c0130c6604d409c897b06d20d3c3c7c1310f791e2e3198a4d1732261c00f824506661d9619a80a50c6e1d7c8fd878a817704e400981350cde02ec537862d12b2192c536897b0eca25b449f8a228177104409c8013026a18cc4e880bb12f61d961a483698b961a2205dc1390c6629341b4801f01761d943c787c3048a313a4e8c64b0c9e330458489d9197626762c285bb16190da609c86330822261c5d48cc1161231cc4ec82a708e20da4248818301fa285418381cd2459261e098801317321ef24bdc1310c36121401087bd0fa30d3c6f683328f7b117422a80c484b318a44ce401384b2004c3de41d385b22adc84d40139ada09640e9801317691efe8e283628e9f0d24344813113a109663e8825905c21d3c53b8c7713b91d3e3e882590c521efc3a784b909420e5c4bd8adb10351d3e3a787bf0a6a1f4412c82d70c522a1440d474f84b20b843e88a0b0e9d25ee12c82e1106e1f460e987d112f6130c476497b84b21f444bd8b0105ae0bc40e8898695e32bc44fc4b0192f61f440e989f90f7e09643148af092f71f4412c82e103a625ec548491b9236297256dc1d11b612ade25c84e10945291616b8b288fa335b43a7c1d30e9e14d43e889890c9204e49b089d88fa31d3c3df853504b20b5c3148a848e9f09641708a4484b31f443a782590026321212cc74f10362adc3e882590f7e2c0489d495b8c4a11f43ab42598e9e206c55b81390e9e09644ad863b0cb21654606495b8fa22adc3df82ed0e9e18c431d8659275a161c2c88b0512b611e49428a4d09e6429c56d42598fa21d3c12c47cd8a7e1f3255bc74f03a6487c3e8499783a22ada4b1c54112c51f4e251847d0ef91f463a781d30fa231743e987bf132e14d425c8111060e12a40e68c488fa329dc3e88c450f7d31fe84c8c698756129a62ed2330fa531160888c45060d1f4e3a781d314f61d3c0e987bf02220c1c3e98c44960312e40e882f71b62253607e894c930f426c4c3474f9ada1d3a578c1d114930bdc17880fd0c0e3124253494d872e12a23a7c94d03a61d3c52284df15e211e45244af18c0a2bc2522c1d3108125363df81d30e9e04e44ec8cc114de0744580853512991d3e3a787be8efb07740f58a448e9f45543a784c302220c1c09c81d321361df4622474f82220c1c0e9874f188b07ac0ee9099268d2f5e0ee81eb00512efe09c88c893a317544e84bb582724554659465d8992425c3a385490cb92ec654893ad16452e862e792851b6e17f250ac491091e03f42a48a1502bd2b9652893ad15c91aae38786aa961b48b42f7824f18812c266628a4d18892be608681eb060d2bc6524853522aa3302505d09b14152bae238853519292ade6d8848d05ed292664a8a4894fb29840e88a79a2ee2bd23dfca790f821efc0e988d494f31efc4584a65a6d631123dfc7bf0272074c3e08a57a2aa2322524d1551601289e44488f113c747ec41247bf82721efa4efc5b70ce927462eb90f5177e03124c0c3a307422f7a4adca7913bd1f561d183a117ad17c6222851083a7074c2f887bd802623320e9c1d30be223422e0cc4b226d08e618e83030f7a19920e9c5f10272074c84f823913c6252429a8a6513a22be40e8864105b2182c4a6847118d108e609c81d3213e17c4170831b0606055c1ba833511ae4d3445f41d38be2074c4ad81390a6a1f544f1823913a224244c042398be204e40e982390a6a256c3ea89e3144e07442e091771c8e2b6a513ca651212282a4f1ca4913c508e62f881d312b604e43378959144e08e453c85c112c2292658693ad14f9289e5da8ba117622adc512c4fd19411f565da8ba1144a283c55b45c194ca09669d68af883a70b8451385f10272074c43f895b117e2bac12c890918fd09664848c8083a7) (q (ReplayFast.packedGroup 6 0x2ca416c8b2b12c22c9a484ca2f142629bc4848a9694ab02d4059835a93b307444ec8949140127e65d889f8948f004c05d84d10ee21d3c098832106b6287605a8293053a282a3b8c74f017618c433786750ee228745238a5d0c3a295252ec66f0c6219d45239289066647543a98a550c36128c25081570642370c6a98c5894ab17d43444a4786a20d3c33780130c6219d452a8a470946055c2978a53a5ba42ca523c1390cde18c49448a4d0cea186c23e8a53081a353c1978a4694ab004c1a8834f0c6219bc33a84a10c36294c33087a72165294e2fa8686943b1dc433780bb0c6219d42db8a5514a61f0e009813106661f0c120829b0d12186c250912f0756287215fc2bf02ae14ba52ac66f017618c433a85b70ee22912529c629149f10a42504a478642402c47690450b4240f2522c351069e004c3de8a4702ae128c30d8a44948f14bc3418a458cc21e9a51ec6270c52043c24f839505d11dc605d80130ee213443d38a3d002604c4293911e947b04c405d80130ee213443d3834f1441288e7dc8fcd0b423f1a510c459215d1dc600987710c3a0cb4293868a8ee319bc00980bb0c6219d42db84d10f4e149c3b84a0b8456010c112477182621dc43de474f81760b84088830306321d3a3bec58919f51d3e05d874f14461df43188a4d05c204443378a3d05c2004c0988a211415288e05d874f14461df633786310cea0b84088830702620c0c09a831d04221df423e84a71a520e0c32885f50af9288e3188a4d05c20444337896f144628f6251861b15c5288e170801302621e9c505c45908c2149c3b880c48e9f282c05d82e102220c1c09a86310cde19d42db8af90e9e2886052909b0ef5282e3d980ba8fa70b840888307026204d43e947b3822218c433786750b6e0afc1708111060e04d400984d115f21e9c3a7c1dd18fe2f5a15fc4290951007e00981a106920ddc09a8139026219bc199828f048a006400f8027090a1ef42db82610cea057c30687b28473004c0d0866f057e185430e82390ce90afe00981a10692282c19983770c1a0afc3a7801f0489282e00981a10cde0d24503cdc306ed276e18c913493ab0a4c1ad49d1a50a2f2c1a790b2817748cc05d47e997ae0c023d4c3a30fd108e61a483770bee1a2205dc0bb04720b8416b81390f520bc43f2c1d110491ea65378a91142611e43bbc5351bad08e63d48777047204e44e887e513aa244c3a347e584721ddc3d489d102720b8451187e493a304e44e88949139e4eb457b47a9847219bc6c385b7065a17d487b47778472004c3378d870b6e276c1708239140e08e43bb813905c21ea43f28473091e0e8c57347a984721ddc17082d702721ea43f2477785c21ddc503ca4f26d629723bbc13905c20b5c503877708e60cb439684f309c5281e29a8a0714a6295211cca0b05c2246c23882389417185452682e105ae282c09c8a21147a288e5228a469443288c5104a4788e614d43a383a1192a25e251ec4730a6a2ba46eb8a0294472bac4274a2194da358451a4a0b8c2a29341708a0a8f5314d43d48b291442281c4848a629417205c4198a151722282a50ad3ad15891ea623c87a912d5282e9d68af293bb0e849a1495d8b2616f45864239891e0e8451e40bb817608e44ae49db834229d24aec13912ba27544a488ee93ab1ddc63747e58a6a27544ed84710c821f9425a923f15b1276e4e88a5493ab311c4ed8c7514e629c24aec13912ba2524457877788e21ddc247495d8272257423c89d5149622b24ead0a118752576623936b18e908e605d823912b9266668289491981257647a8949177d1e3e18d83748b830c7c1bc42398472170445b8ae91131170611c85c10cde25643c748fd88aa14623c7c78f11fa11cc331864d13aa306c4ae48fd92c222e23c7c78f08e627746b0889e8f1f2fcc64e89990b26193447e878f14c5170611c85c1141625245748c249417252464c49dd985227561d0848e8b8319bc4ac82390b8227544a48ae9185127562e089611ac226cc6b08473171a124427380fd189607340e883071485170633789590b82252464e4999939e267464945c192c2273c5cf847909ce312c0e681d114c60c7418042398cde256411c81390cc618d432685c117f6330c65f8cb70b260f2c29992fe8b8317044cc8cb9130e2ff24ccc99913aa274c4d2858524f927562de899d161a164c5fc499993b6267465545c18b82270a4a1c0b70a311e3e18d90fe8b8331c44ce8f1118d908e63378959027208e432685c10f1e330c57e8cbf25e232da3c7c5c10f1e25fc4ed89d725e2274a3c7c78f12862674663478f986632f22e0cba7174a26644ce8ba2847319bc09c89590f1e08e44ea8cc315fa32fc1e1c33f23f508e629a866f12b204e43c783c304722c0c2e093ad266616f44eb45c192fe2bfc0e885bd0b8108e64ee8a0908e208e24eec66f12b21e3c238866f12b2124407e91a914da307c538478f97562e9c5d289990b7a2c342c98b80878719bc4ac813918e231d41e18c6e86d318b43258369069e1e3a4e8cc6f138630b45f281d1137f0e7c6d8477787461dda4dbc34f0bae1a224c3c3a10b1249ea3f6c5070d191ece1a483690c66046a3ccc62d0c960da205dc0bb02721e643d984790c961fb44c38a4b0e8e1fa61d08be08f67192c30689d126d631ca3ccc0bb0fd21e643d989cd1496) (ReplayFast.packedGroup 6 0x3a6481e8fe9086a0f8c2b380c905061a723d9d0e70b5645743c8862f14fa2e541aa8b99039a154c0ef917f05d601c43158635199a265c57c89090f652e6631785ab172a156430f86270c32374c022832104592e564fc80b3033a036c5724a7da1ce1e44317877b03de077c10e820f04360eec1758d75070634a432885f90af91dee16782bd0b5618bc97b85590c3e189c30c853d1ba60834022877a921344ec53989088f67196c53e477b864208a23b7c76f014a45dc3bd44cd899a1eca4bdc3b712f52e4623d847f02912d3605a8d78968705bc0a44b2f82be03bc8f94b29809e046a536ca6d17a12c9620580708173052405c80288e531ca48a7495d83ee2572585c23504ad2c268c386e8960b1d740384b03849e0d8a580c3af08fa129a57fc5ab0ab12bf6635824283ab075449e8ab115f316ac8ae898b09e12bce57990071dfa094c7e14af395e6093c12a8ef695e73bbc1288fbc95e31ba48c3807095d3186c3ab4ae7851e091a572d0db0ce92b8e49e8408820302cc0804ab793f2283c2fe4ab380a2155a551c1bb04912a5e1708302952305e40a44a8f90e623b44208825151708d486747e18fc2057c53b80ef2332013c0388a85870a00a2524ca491686132c5a64a4989922922206c40d0a760e142ae4a7d993e33846158c6711fe332253dc299049508ee2d0823a94ef009c011866d029244a40608a759c1e01c2539c2f122f60b645554a5189fa13e465444cda46a133452849438166250a538c45b2301291e15085e69403291c5004a6f8c86457a536cb7b066e2caa33cd027208219e48224a6589e2102409b81be94bf11e42388c7291fb143c47e4a51958a2b242648ad293f327e42fe495da152284452846378c6e257252ed09b15a92946083830293330ce454d47c393320ce43e14a4f86720b6c19244238986108a524c4cd167d291e682823516f529162ac86270a7614f41838a23820e00a2508c2e305ca00a24bdc3af12f527860258d40898f26c44f084c71399283e05a80b70bcd27e6223846493b3111423249cb9eb612cc81149c38cea17f48858070933313e45c149978a1e04cc0ae497b822224fa4aecb3906822b0249fd26d060e0b8c014492b96ea17145b8492582220c2227bc67d09ee19ea48dd09900520424251490994a229ec5308a1114dd23f69518ce089ef4ccc19c8aa309ee2a823e9cb7b219e2a5a3e1c4fd16811ece5858af48f4f13f441a4799a04e406c1b08f968f170cdc43a477189f213f445f42a989760aa23afcb2f06822aca31bc33f06722aaa078c0f101e618aa244c33924e50afe0cc80c5010e4a3a11cc3451b71007e05d84b90472004c0d0852f0262115422e845b057e122400981a10692007c1bb861d0c4e380434482950bc21c942bf448982721462173cb25116d08e6009845b017608e488980bb097208e424482e70fa618da173c239017612241b484bf098a0b9a244c489222618de262889b113220bc2c888fa891312e4170825902221dc418384a9039a0e5c8fe863686d312fc9ba4259897e13144474239847209641b484888e9f107c33a4369817612e43378d8706d2249430d8a4e86d31d3c05d823904b20da44e584bd13590da629a813906d225ac4e7897d141e270a3a7c259017612e43a780130cde24246c3474f84b208e405d874f164a1d3c09c89970ebe12f44a48a428ebf12f451a474f92361d3c52f8a6312ba28ca3a7d3ad109909663a780bb09721d7c1b488170f1618a412c84a08e9f08e405d879909721e9c3a78a7c8f4f1e9c3c54799945202ea3c5ca450f8508e605d87b3047212e43c5801308aa04e429781310a311e2e170815706060c743b2c74f11750da625e881285cf2dfc5f78ac5183e2fca11cc01305c204e43d980bb09720b9c29784f3047224ac464423984721e643b2836885cf02ec25c82e70c963132173c18305cd1d3e25e889c8d3343343ee42e7904a0b9c170878a85cf222434d88f0847304e409a897b002502ee91982e70cde004c05d86310cea1d3c34c85b70472068449f813911f924fe00984d111da227441281d11b620e7c455469980260afc26888250342074452486310cde126c34c815e8e9f19bc05d863105ce19d43a7893f0b6e004c0d0866f08b211846e1813106ee0d143b780c4927f24fc15fc66f002618c433a842902621284314847b057e0d243e1493f8026134442042e7a4660b9a3f2c5870b222a2a3b8c013026224fc3e1475f814a1d7a173c771017618c44fc8a4d02720b9c3a78a2313321f944ec8631149a04e447e81570642128c2548fc9147b11f402883bc94471dc417389f9017638e409c815711fb004c297813108b2146215fc8fd057d27e63a78771144612264fc81390911289682084b320691e9e31484a1225e0eac3d382e89447004c05d866f1b0e0b9c2db877112130afc09c813111f91f965378a9709fa29bc3708a5085cf004c05d84d10e9e289431482e7094e0e5c42087e51b622bc2173ca2505ce1d3c05d801309a20c843d3866f0c62242433a8771021e07e44768139108204c41988a3d0fca288a51ec5190896113c51e4a23802a17d45114a258e9e02ec00984d10642242452383330ea602ec31880130cde11846e18a0a9213004c05d84d10e9e27e405d801309a204e43a78771091324242448a5d140227f4512898894bb))) (q (ReplayFast.packedGroup 6 0x52c6d2879503060d7c28d8631093e14bc2228cd323ae03bc90987631b3202a46c48d2b0242393a695c0cb06be4af436b86f91bc212bc6958e849bc312bc7454d89819601cc7298eb31d763a34743805702c610d4128827b224102a68eb8d89005a032c6f083e1257a0f240c98f571ea61a9c05482512585378601680cb0792064c35380a902c61be47ac8f5504a20ab26c4c02d01963932695c25104f60ab216fc2df05591e5e0a58da5030618c4695852f09321e5c33a8cd30852030c060844109e237940a18023002e009407c83bd066616cc1224797830634ac297851b0196354c3ca849f1b3247540a6835f1b1205943cb8e45005a35023cbc7971ba738fc6dcc4b31c911e5e02d8165019601cc1f18f4b1e5e10ec13f87969b13390c79c83e31e75350672681929a57060c318814b1b4a111466983769a070ef4012811499a719d42148d8c8f2b060c6a0879519a6350469584290ce2060c24f852f088a18c46818d8d1b120de26c6cdc301ce119a6c4c31b1139340e7578335085219c40c1852f09e6013c8818d03113e36dc2d9868306f237841de4d79863619a26adc5670d393506669804f02964cf2503c4670472281a695c18319a6127c297814b0c62349e9438d2c9a470e0421a83cc99b300b40344cd399b2128c25c923319a5347605980c108cd340e446807f102533660c1814b09321edc2974cd38296060c44e84d1198b14bc3db84a29887237c4788c4311d9330e03f88249983050465dc017195532ce0bd814098eb014401483af18e90fde0da824f07ed1ad67688ecb0d6a3b3a655c025077932a6013802505d634a2650c041023532162b292a50dce1c7c2cd400da1160f34006801113251c6e44588d7031220222e6c71b0b9931de281844109e131d602881f898e30c740f68c6fa11e0c02636c66d1b0d31ae06e81a69763467419a8bb098bb42642504c5986ee05bc47e4c4f9e220c7c4fa8224976b14d45da854c989b01445424c4ba51212e42904c498ad6159481c4c4784fa3ab2622c16f01ca45f261dc16f028130d6070805d03021b2a619c51d02ce3d0a07ac0f50ec530b6070852713b130962d790d4973310f40d98b98983730c40094bf985b60c9a5f9cfe509663faa5dfc2db0c152ed662081cd045e09c25d9c5af059217f25d8c2a306e52d6e0d98b5b1b192eae0498dfa975316ac9544ba78cd632c25d2c5b31ae52e8e2d8915a94ef032c70d49858b66261211bc66f14ed02be11b80ae8ecf19343b34b998ad634741cc4b958dc61a941e4800516612be622d8408858f0b140f2822c856f0b1c15b80c495c7013c8738116956f14fc1e74a658c961a1c150872c94b307a497b4a4980821c624e1ce050d19265e2d5893d97422f2a1ddc04f077523f607291b68fa707342a847c38346154a1b3c2a706cd067e2ea819e8edf0dcc394c2952415154e1a6834b0189075605f80c10bc5008631785ab004207b439440218b5600840ea809303d24cd20eac02108b600841da85ab136a07541d884f70abe155c0e68625094e04243b7802883ab47c401083b50b5626d40ea85570a76265c2d5802103aa4c142ab853b07a61f4c26e893d1b7e4a7c66685528f671b2497145538a1e0c841aa902f2086409c74c904107d21f0c47e41d580421f4c49e83b50b5626d40ea85390aa60c843d980b5057a29623d9c321041a1ecc168822483ab075401085ab136a0ed41d68997826e00a233cd08320ea0f8c75e41d58b5615640e687d303aa48dc915917b149107563e985ab136a00841da893d075a00a407d80f901ea04bc26e862f0cf20c840ea8dfd0c6a18aa33cc50f0b5626d4124862f132e158419083552016409c7b190411bfa19e403a828502d218ac28a85d30ae6174481a8fe9018a10ec0db80c71325265e31783210ca237f431548fd94ba23f20eac65b03a90ed62d583b5255124f62d5862f22d243c433a8557085610743f08aad00e11f4e010862f149900862d5862f004207a4394d1830ab1035606a809889ef14ec1d7855686b3068489a41bf8abe156429d83ba804316ac3178791004206fc57387d3260a0d642fe85d10ba611845388ae30e3219d43f090671ae90d662d587d325ee07340109305075e2b9c4da83590ede246a1acc0210fa64c141d78ae70b5626d424c8359132e29921acc7910fa624f42e88ae30ba616e49828021093212e431785ab037e2e541d78ae7136a14e4317835900e202e407c862b0c6a196c0ea84f70e5124f62d581bf0bf91f4e0df85ab156e18bc3e985ab08b218bc4e18675127a383a55bc5ab037e2ada573c5ab151f0edc95447d3a2d22e540d08459148e0dda0dfc0210b561f4c98292f70a720ebc1db81df041e2a3c3ab861b094604240df85f922b12a3e3c884b9151d1f4e2d5862f0fa6087410d92d68fa70af416882cf004216ac2af8559076e14f410687b386421c6411447298e522eca010c5ab0042352a0eaca010fa500863d985ab0042278422c85fd0f220754873915d0c5e2ca46a9877b06aa0c84038822b045a06e414f855305d6179c484c5730c551dee0d0815e80430b4415e87b30f2216ac3bd81ef0aa60874107821b077645fc0108383121212e4573845903312b9e6c4852e9213486c57384d912112a3e547913b10ea23bc4138a8b108529f619c88449213410c81a900b1e0a) (q (ReplayFast.packedGroup 6 0xce4553478b94fa1e2c4454f2f8bbe08b253eca7d10b929b631b8a6c945f033c0c6492d973a24b407f8a2e9e0b3c1445e4f23902e1fbc07f880a9e3305e41994f179cea18aa53eca7d108d3c561f1859e9e0b4ad44214efd873e473277bc3dd1f493bbe07c81409dcf03845244ebf8a922fa24ccc33f13313aee57b8b57066e2e7a75cc0df1d6b011438c4eb38032009c1df4eaf859e08b2756c1ed05e93a3612982511e4539b62d782c50bf938de18e92428b3f00b42cf873b0e3e1aa271ac5671d7138ce71a8e6d1c66093c71b4e6d84a2094c7364e8b8b5617f2743c5390c9a15fc3e592f69d0b18747734e839d96152476b4e6b893e0efa71ace351cd609547414d2f8b6234ba73ac027004a0baa739c5af1b0d1cde1d88737174532ce65984f08803100428184f080a716cc1db805283c314f40f08ba29caf07941384e538b2617b2541c5bd1bf929fe06e80428fcb20a442680ff0fe5162e3f28a7f0b162a0a727c4ed217d393630382f08e8b1d144674e45834214ba721d1bb0e7d38be06d842b1c5d38fe299854a9c73226c2c888949c37162c46e4e059082074446f4c7b8bae17f23b8c77118f6235a6fec643068219f26f6c5ab15c217f26f0cfed1ece0c44814476f8632479a2e5c349187a1cb43b790f686630cc43db85ca99b30c7c860476f8ede3dda662c5bb0bd9229619b909306c608bc9c4474599b223343a288d3114a331446a4dd3810e09da452c74511a6336446688a50b26224a452c62d114a4a1c788874511a6193c2f685b90d121a1c6dcc18106a6030c14e857b156e15f25dac2a31769362e1a483729b1334b427848a59b16229425c8d89248a2352452ccd9119a22942da881b097236e441b81d122ee21426dccd89063a23526d5c5b924a5362e94488d519b223343a288d3198b16446624d8999b223343a290d911a5349e27986e095b700646c548a588c61d1666c88cd0e8a349c3128adb11aa36241cb8851127a16b445283a31162128425c909a9b1b07448bd4d8995b623544688cd9119a49ec2ca889295b7234466c88cd0e8a491449e85ad0b5e2294449839f10360c7456d88369a4f2f2c94281810b9e193c3358d2711aa4b6c2bd844f079e0a74316838f1e220cb41a94d2799b223346c485ad114a234444985951a4d36263a2893c9a4f224c681c39f24f5336666c85390b62155c1d888b11a0613ec46a4d03897e426c4284cd98e8a265c2314cc5a662214263ac1e90b6615623b3c76727152f161d884a08e53114c3944b35850e0a0c13d8fde85bf0b7c1194af38c621f6a570d38b1b6e43da3b6c0eb02c61db206ac03f01a92b760249180957729d41c2807094b3013c2504a538b7a16923b9c66f0ee525a62d98a58920f16c42af4903853623f2480c28904011eb65e28b3506822aea3cbc43d0f591cee06480688e6717742f084530d151bde14d824a8b83110c1ea43f58aa61a2a1f5c39f0a950d16072852e854b134433041958b2249ea090c1211ff2158c7ff41218ace159483941058542178a054c1910daa1bda01bc183020a127c297863107d600dc69340818046045201bc3eb1b3200dc1af851b0242032c0ca86d12376060c082849f0a5e11146a986310ce210a4669837906ee17041a48345054a020419780a907e9020621484450302294c233849f0196423404042a5809e0bfc2aa8d02810346ec03c826f23ca0a9404089011206241c01685bd1ce91c5e1d785b68b83127c696852e899f00b404042a580f22bcc1528e7307c23f521f5c183020a127c297810900f218c4222817b221e334c57291d307d610a426785af08ce02d40bd835d0272250a267c183020a127c31880790a5e05ec5728eaf08520424088804f099e15546c58c74899f060c082849f0a5e042403c8631088a05ec8878cd315ca474c1f58eaf1aa6133c09c89430471133e1ae829d044d0fae0bd850506920522152c3df07d63d2474540379b32133c15280cb06be146c09081950da6374466c86d12376060c082849f0a5e11146a983970c621fdc39d8111021220bc0bd910f19a6474c01b889b08c247bc44c83f51b6100de8fe8dab006e0202267c0cb06be146c09081950da61c5c0c18105093e14bc2228d530c62121c2678715113a334c2e042a581960d7c28d8121032a1b4c6e88cd9140e1c5c36787330306041424f852f088a354c03c8073090e1e5c2678e5300ae2b8438a8631112a22741d88d8715ba36342d9889b1d1a0a944094797893e14bc222804f0c62194c44a87f70e760ec41d78109123605ec8878ae51b1a16ac8e987971136119c70891e512d12b867298eb31d76058c21a8720940f107457047979cae3afc2578eb68e67060c082849f0e650fd601b83f51d6a0202399d1df0a5d0416065812100f21dec3cb8035090e146c1af81830c62065436986d10d8a46ec082808301d2104466284990a4e36943998183140e2b842784a078286051c05980c1140d350672681948f2f048403c877b0fee060c6a980790ef6048428d91d5198a149c3cb8dd30f2e0f8c8ea8d991a57350478c4797a3aa36647228f15005a1d32090c1830296048466287970242146c293814d23aa34ac0b381631e2d35067a584b31e8934ae1af802d019635023cbc1211b32060c6a9814b029a39148ea8e3f198a149c6dc479589be050a090c7971aa6) (ReplayFast.packedGroup 6 0x29c0528ed500de353c352835f0daa064c28d810281f73b247188ed103563b341008e3101f60b7a100cec91c6206ac7668433001a03ec3428517001a149c8598edd1b3a15d42578ed8835703ec05180ab015a00340538ed51a9e0d7c081851b2166064c6ce86d50ac22e52081c6850866145a07dc29f05423b340538ed4803b00943868ed9003a10cc21d84350d7e3b7a00ec1031d9a34e476f870d1db215dc763800d095e3b7400e8daf1d063b4406185270e3e0a5414785111dc63b3c2b5820325e6343200ec70d1db215dc76384af1dba34e476f801d01f6058c0b48ec91daa389429480b50186084c85f834b026e06aa0dbc1b7242103ee17481031d9a080476a870d1db23d540818ecd0aee3b1c02b80fb00463d0c4c98ecf03660cbc87191d11d96097c126835f22423b42100c70d1db215dc76381031d9a0c441008d091dc6384c7aa80fb0206346c7664d0982063b343868ed901f615ac68d82e99a723b7c01280771db6112c17442019a723b7c01280c3040201dc35fcedb05d313b4207420182063b342bb8ec700ae03ec8d2913f04023b8c14d8d091d9d08063868ed901f615ac10041039a723b7c17482971d9e0a7c771807501f60a447688daf0aee3b1c02b829d1daa05a435f81031a1a1c8436780c3001a3ce4764836102d23f0c2884d0d8e1a3b6426f84ed1a1a3b6a79cc2e9052e3b3c03a80fb05223b446d785771d8e015c14e8ed502d21afc081829f1dc6030c69c8edf0e1a3b642578edd0a52393c85f8edb09be3432727c44b1c9d0ba669c8edf1d061c3476c85771d8e015c07d801d001a38942228ec9018a058c2578edd0a4e14442768edb00ee1c8434f82e91dc13a0e00e800d018e1b2a709c025004601d403b8ecf1db61134125813f081d35667de8ed49a731c3476c857709663b1a69bc2910419242622285270a211c2e3858ecc8e3f15dc763801d001a36dc0738ed51c020c44766470d888600941e746fd801a1c9236fc2151d9907f618881fc889300342248ee08aef00348c645718ae215dc31542e981c238c41f1806e81f71b7c07d8ee30502321207dc4470dbe09e400e8023001a031407d824b1d9e09ec76882e91f8e3d6a174c2d10bc103ee13c801d0dbe009400b80231a7234dc17480fb041a1b9e2b789088dbf0074766828385163b8c006844705051a5614a91b6850f033c03440078dce458c386869f079a001c036423b850e08ea0ebc01b0e3100360eb8ed1001a384c71841d781661c7c766827d1dc2003471880bf1aa61c640218e830032006c0158ecb03661bf459886df0d2a075c126824f048a3b3a37ec5610ace42c476c417d87aa3b62006cee1001a033c6ac41618bf211aa006cf390e3e3b340b086fd1db2159c1f1800d051205f476a46fd953a3b6c7ab8edf1e7203047ea806b0df93f5603b871f1d9a37447cd81791da93f360e3824a9e73030405980a31eae3b7c21d84371db23b6c1c58f3907d23b5c20e810115f2119a79cc0a31eae3b7c21d8ed91e721a7c0374f578e3e3b340b0817f03023b1c3828ed49e73458c056871f1d9a3ce42b0820102ee3b1c1888ed503023b7c21b8d5c9e73028c38f8ecd02c23d5c76a8f391dbe05fc3828ec69eaf060476f8f39886e462c76d4daf81a6034476485151c6105f60be818111f23b1a6c7c43d08723b646aeca9d1db51c7e0bc870b0e3e35660b78ec8990b0854768471f842a02fc76882df9c623b541b0827f019e2ef476582df049a093c9498ece842b085476946fd9b1e3b5a0ecc9930e4200140ec444980c603148f78279053a0a4c7678ecd1da206dc6ae8b3101a21b9c37e8daf0b42112476d412784f2018438f856113ea0834767802304f63b440938ec70966039c6d68ede8e3f028471380311eb5166e76b837d0b35145628a870b84323b4a28ac71f0e16145476c470b990a3b747ab8edf15323b5c38f8ecd1dc201742b383db06fa10ec1e6870b227227fc767829b1ab23b1c0b888fc9ab3321476e8f5711f132166428ed90e3e037402e8d59017e12bc79c4d59888e38946ac8ec7095a3b7a642c5150e3f354c7708ecd1dc63b5c7e6871f1dba0f9479d8c848e3f3b8c7e68ee11d9a159453f8ecb1d064a94373871f0a5a166432984da9f9b3b842f58f48990b3b2c7418c849f930fa419d83831dad145685e801b0a2935762b385651db235747714fc79f8e03847184fc7836a07342ba8ed91dc2158406380b700620f8c0348e270d423b6c07386951da2093c0eb8e83070a10742044fc38a36064a7dec36b1a9d3ee62598e569f1301bc7184f5b9da608447654e2b9e763b2a141c27d05063b447158ece931b26340374f599a5247a27abcd3901ba14a461690b912b2136a7aac5671dc13d4e0b591d51d8d0dc61b88ed29e933b44709c2211da51fe614d844d1c261024013824b18620912157c24f055d166e2b18ed71d060f6c8f087f90b353d0e03a92f89e8347447674f3d940e3b5a224c44900c615948f78ecf036e27fc6c29163049e1a7c7659367083a3b5c70c8e311e77087c7694f39a31a3b1a3c1c7831d8d395e0948ec6977b08447694b7382c24632054c3f906c205940544b6b810e057a599c0c5163f11146e74b178b5e0b1472b47ad8f5a2dcc19b8b1e95732c5c5de833716d52a965528ab906822cca552c33f06722a92553c7ad067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a053c5950aa102960c08516813f044c1778004811f07c408983068007023c63f800280df34c4218406382de2bf454b80ef1a99017e150920e80bb29f43c5833f0682217a018c0eb06222d6a015c3110e4e44b4480401d803a40241298fc4803b09541288fbe801b0a542fc82d48017369c7bd8de9184d000e047879c800300040068ecd00063b5413f8c84800700347668215001a3b3402e8e31000202b400180c71da20a0413d800b1dc63b3c76c8ee113ea049c2b08edb1c2e3cf2006c001000602c4141400b800209ec76782811dc609f459d8ecc8003000c072800100163b6c0068a9d1db1002e2bb8ec700ba10e421b800a801b15dc763800300ba10f421d80e500173b8c0538ede800b0b84183400180de002c0008ecd000a00347688003018e01747188055228a00ac0198031003a3b5a002c0751d9e0cbc7164001801615dc763805d1c62017c1af80010d4a018c36a8ec902c6054c51740018006031c02e8e31079201bc000800480c70db4769405f801615dc763800300c6017c002406f800615dc763805f82c6017a002c003018e02dc02e8e3100aa1c848d291450d3e44fc002806f16620f2c2b0817c80c701d47a0400d81ce000a005c5771d8e000c063805d1c623b540b48103190a000c063805d1c6215dc7638ed502d2040c2bb8ec71daa05a402e8e3100aa000c063800b0e421a7c0068ed700c600ac018801d9d9606e400180b501620174718801d041a15840148a8507063b6c76c83131dc1018e2bb8ec71daa05a402e8e3100aa000c063800b2289003602e8e310066018a005ced50aee3b1c000800b001a3b2c031869f22c607f45de8ecc80c7000c063805d079238c2006c0031daa003402fc0e51d91003602e8e3100ee3b6c00085771d8e05a400180c7003a00341b08deb0466052c34f86a502821d8c37d86d506463b7c0c984f90685000e05780a51db2018c001805f1d9a09f402e8e311b5e01540068443013e3b84062829b1d9e01d40d591a51e8637442b08e1907a23b5a0d5c09f014a3b640318443001a031415081ab1da9027e02f800d00063b8c0d98ed51d9a09f402e8e311b5e0074094809e8367029476c8443015e01742248e30815f029476c80af1dc610e46ae40af815e3b7c001805f1d9a09f46d7805d1c6215dc04f8ed5014a3b640318dac815f000c02f8ecd04fa36bc02e8e310aee027c76a80a51db2018c006843f086e3b8c76d82a122f9029600e800d015e02ac09480a4815f017471880031b5e017c766827d1eaa06cc77040a58006017c766827d00ba38c46d78ec7015e15840528ee31dc206cc189843b1db63b7c05381258a56393a052c0af0ac20174718800300be3b34763827d1b5e00343cb843d07c202947a184b31dba3b3c76f8527088a42e428b91ef179502be001805f1d9a09f402e8e311b5e01540578ee30ad610f43a581d8815f3b1c001805f1d9a01747188daf001a3b842b383e30e96311c6898edf014e02bc767898d13fd02be3d0890280bf02bc14b8ecf053e3b8c0018daf00ba38c477085eb177a3b2c6ab805f0b421bd476d8dd1140e386476b40af80c200348be8edb024a02bc76c412580c200343c240af80c2003405786cb1dbd02be0308ee100060174718800d018a111c771856305023d4c189405f84f60aba001c0031da100468518466800f107423340039dc21b7c001800d0aca159c7718ed9052a2f8a001c05d1c62000c02f806100c63b1c0038ecd1db20f8c057877f06223b54769821b1d9600c4034869f0022049477140af9da6000c057806300c215f476c805f1d8e04967de88f8815f017471880611d9a017c0038ed50512027a001c0af1dc60174718800d0406084c766857d024a388c0628ecf00060a4c03a89ff1daa44fc8b1869f00de017471883e91dae36846c78f9b1dbd084e02e8e31003a0034700825f1db2083c76582130252001a12fc2910df9080e10186de842701747188031003a00347138edb08963ee476f4203815e3b8c02e8e31001a0a2c0928e23018a3b3c00189ff22c61a7c1018ed9087a06ca101c05d1c623f2402e8f88824b0a2c02e8e31001a030c219812503661c9476c41b387c61a72092c05d1c6215dc00340af801a03ea02ecf491e7602bc771805d01c200340928443018a3b2c3858ee10bd609e46d785151d9215940d98b311b0a44fc12786f51d9e0acc14c8ed4815f0174070800d024a110c0628daf05461454764801d053e0a6c1508ecd1d9e3b541b08f3b1d961ad41fb80af0622395a092c0e10a2a3b2402e800d1db204941018ee3088e031414f829b05423b347678ed513fe44fc37a8eab1c55080e76c8ee10bd63cec6a9859a824b0384770805d001a159c2b18ecd1dc60a7c8db40a3871a129a008d16322ae0e6400891e0813f3b1c0b48782800f3b1c6d78ed1001a019400187251db2033c76480c7000e372c47c40079b5e3b4406783711d91000e7188daf1da2028c14a8291051e3b8c7668ecf0aca27fc0018ed907c6001a001ce310aee3b1c6d78ed105223b341498ed506220a547718565051e3b3c4ff91630d3e1b8c868809f024a000c03683e91b323b5a100c167242d06ae0b48b731d8d03ee0738694814f3b2471880fb014e3b447698d59014602ac03081038e0a3b3207dc00d01f60a5436640a7814602ac00680611d9a) (ReplayFast.packedGroup 6 0x2d245a08b3f07463d243a34195911a22445fd8195122632961f991370b7232949c5491397f606545f689131eb52fee7cb8be8832b3dec0ca8be517da2fa41f98bfb17d6193c89b85b9194a1a1a5fdd26b17dd06560ca8bfd25fa30820cacf9707463df45ff819517f53df67cb83a31efa255c7644f7d874649ec7be8c229f373e6c92d4f979f2e30427cdc22d23920de27cbd2fd17ed3e269b68bfe9efb49d49204b9b80462e6a7bdcbe117be2f647b7c5910cb23db631e8ac29ed70e8c7adca290e8d30be1d192ee8d0b29045198685185d1ea65f887a918293d5e41781d11129249e49389a69eab192c2688f53a3e2141471288f78a0a1a1a3f4d1f10fd11fe666b860d0c360d242a8868d0f0e13c486a88f70b5a1fe27a7c5050a5d3d2625f8b3e9e87192c099851496872d0c0af4f4182de055c0d24f3d875612820a2c32f0289288e8f8810d14450b2e8f88edf05720b2c8de845714350df61be83a49e7711e49244f079e0e0c0a79cc5ad1ba93be60888ef89e5f044478391169c030b847004f078c52128a77fc111094d368e15284d11b451ed623887b49df3445c778c629094d3bbe2d98dd49dc7079488b4b03866e2c0c8494ee1822212a2727ce4f1edd3b7e04985b504ed25064a0848e9dbb044476dc4a70c520c0a76cc5af24453b5e7278f6c9dab11ec84e4ed38aa61b8a768cc11064a26a2767c39f1e1d16062d885809d973b2c8234ecd89663df2765d03909663d9a764d14919da4d146804ec79e0e05347cc44c99c8e2682263c4c9098d3aae03f80009d1b004c0a44e838b624bda735c68706b9395e84c84a688370e8c20d4e4f9c9e12cc25690529c9f4154257905c887b016c21e91a09c6319b43158e2b890612040144e278d121462712c68b13fe14ba711c39f0829388605980b50a0a0d4c3464e198a4e118a709c179065a3bba700c349066537ae00a91268993132c26489a682d7059c0b58f4e9bd3412c6248fec9b9f201407f883e9b973a340004daf81ce11aa3c2c42311391e0e3c287829b4f0c641ac4d9d8c5211f423f8bd7222d364625584ad1ed5112e0bd844b221e00947074d8f8c3a189c2bd4d85816e03040d24d6589e6429a6aec6bf0b0535665e286251745355e260847909ea4402252d0d9097212925a5c9991695353e223846a9a9b2e8451d4d3983d20b1403d8e2f04ed347e07e83289a37006c6df4d138c7619620f3c00b2085076e0ed81e70051343645780ff10690d161a281a50a5d342619a8bf899f722ec40380ff108133c619b8d9091a305e428a42899976129a142c289050a3f6a401c80311a13396469888703122012363ccdd0d8e259255cd28d09e12a965528ab899c30ce45fc4cc98c3a185431186291f99331e313861d0c4618a40e38e2d0dee15ea653c6410c922caa528ca51199127fe07289fe95d3189457447e18cde1f8200fc545003d02ee2a280ba97432e845e54611886a4b62174c61105d105860738160801b039c006473b805a1cea651d2d31b0d2ba62408ae897434adc5d0476584b21d92051c3830145300660084f917e93216797822a837313b40dc4c7f809a43f2267c251099d3176026802923e607e41d78c5c98f7012c1c284250779001e220800695fb0cbc05980b515222bf40778b6a988f05e48f742e98c32189c30f82e8986f043c08487cc985f12fc8744c2ba50a1a745e5480390062212252c6590bfe180c2a582f3072e03f42524be38b0e3062304c727044d0c9e3048326977b16bc6ea4b9594fa004a502ca050bd92e36166819d06f1142e2858dce96e7193497b821125551ab626884a281ef03dc35684a296b746e48a84b3b88a6178a3e5c64d0a724bdc3e587569663170c2f64a7d8b6a4a1a517c62f1ff527fe223805e932713448d3498d8b1214cc1f5498188e2347a480c397260923e6282938a8fa716cc16093628f430d14233478b8e4e27d419947858f0a33ec2e28d008f0b16f42e18cf88f0733fc68385bb1a091dfe2d88403075a10c20b0c44702c11df600d8b5e8ec7150412542a98b8605f20c5c2a9031622c2365c49f0d951d2e0278e6a8e53013c24f90e702351c9e14e820c86b705e41ad471f86021874332471b89a219a2371c6e30d151c362b986e7038a0baa385c5930b2230aa382c98117de0e7c61b46fd859a0de237dc163031d17de2fb86748deb193c28385d90d0d1b8e1ba83730e521a2236fc141028e05ec27846cb809e4cb41df46bf871e0f3a35ac0190046045a34ec29d1b811a56011802725da34bc1df4685947228c41d18a328b37043408387cc8aef200445a80ff10751546327868a8a2b35943454449866e0d045c643f78aae14ec6df43998b5e2bca1b8d12b03e602c21a1c1f3127d0c4e07781428623011c04b42f9a11e0c0a174c38f07a50b7e31990ff05f218aa159c71b03523e5a157ca5119c1002e0058e21055e16542c78ce4855f388467885451c421df214bc02704910a3e0c08bca850744ac2ad425f821a0012119c2bd18f508562ad8627060d084e1d984a68407009400d811480c3018414f939683fb11048a1401d803a3bfc778824f1df107c627c8ca283b3329c27c8cc6837305ec61741b385920dca0d5c5af0b6a119a0bec5850bd905a622780a4824f039c85c41038b7616342f640b18b661572057c61d0c3604442538307072e)) (q (ReplayFast.packedGroup 6 0xfd40ca8e7310c2131c20085ad244616b427185ad08e2363449344e3a3e226b44b3893d0a6a11c416d8d211355100620084e318c62232271c66b1ce62e0c4d38c07046a424c56444c78cd639cc5c289a9182208d48498aca880347c432585050d1605e43b543f583920fd4200845b098d10060e483f5080216b4335922308b6218444a84e312724c8c52044e3999a4a04271863b21d217fc2a387b8880321841fa81c90b5a19ac3a3922308b610043d78ccd246517fe238863b0c160b6c6a64401982a1f7c3f543f5839206541fa8be917e21004263cbe71ada2fc2200c505250a3ff45f543f587ea07244308ccd098e100444a44c7970e1ddc2d785fe87eb47c426381c9032a141423084590aa60fd4346861b0bae13c462284d90a5d17fe2ff8587174224ca200c7770bfe10042c38941125e24cc16e924d179518068f8898321aa17ec23084590aa6474a263c4c70d0a33343ea848f0c02196c3bb493397b6318c602492f9586318c5644685982a1f7c91944c7839221840ca866b0a0a4a142638ed9126626c2263c4c713f6218434282db240624e49b6892e93f7305470390c4926714149428932936314146088c0f135214dc11a85a50b5216e41f7865da24a23da263c9fb142a2184263865d13624db44d04a15839227ec263866b0b5e19d41dc8ccd09a61f5470a4a039ada300a4fdc1c910c206543358505250a2e1c4c192df1265260e8f885050c1a04cc3b549339266197632e8b7d26da2e2a32ec941046a424c32e8ad292832f749b68c22926726c44d5898312f11f563d48d6d0fa907260e4888e880326b44bc853508e20b746eb41c9880213ec0e444018392491444d81c9032a218420088948a93204c7ab8abe88e708d42d244018c963d4c25c840108e2123c2a4917b063a20ba200c9af11f10da68f880fb235d0726430819508e60da45ec8935080213cc28281c918151006613840115a60b745f8893317ca26c466684710c9225045fd49338c26183427886871266308a200cad305ba19ac22e840108aa00444d89225184524d65c58cf115a524ce2dc83ef226d17fe2ff86569253141449445ff8bfe18f49208ac286d311cc1b48b3f17dd24a67a987a10b23186c63b436988e616441b48c270e0a4c74874436986d21dde5f08c6318151646239859117be4db4613459188e616440ca8be10f524bbc60e864f1ea612e49b545918b224cc432ed36d1585139e8f8864f0dea0fd2263cc031ada3052239cb8717d110068f8860d0c261414200845d07e90656263864b0cc6131c0ca877708e62fa42d6862d0cd6488c4fd4473898e18b40ca87770b5a19ac91190a309ce197450a8473124e36348f88473127a26ac4bc82db2495249e8f8893d1476280c16e9257107919765c28a3915960b6c19b8ed089cf47c45a28b41142e24f42398b470a662a0454d44e397423012193d285179613cc19a832709c5131e263876524662fc2263c4e7170206543bb85ad0cd6488c2638bf717fe28d44d2892917e9131e0ca866b0eee16b49118a3309ce2e0432e9237098e36343efc7df18051976499866b0b5a488c32e87af948236344d8465da5021ebc32e89268f5f19ac2d69223146e1ebc51d49338b5a30543f5c9311742303a273cb8114661ddc0ca893517aa1d1c2738bff146a2fd43f5893289cf333427347478cd6428c30682c51dbe499c0dd829984961bdc14c868889cf11cc3a3839709ce2b4416d92031619139e5d583ef09cd1ebe3d7851e926b16b460a8c0317aa28e43f5893501260b141398bfd845e433a5eac66b171316b49114b878f8230525c0c19508b61dda586c939212e1da42a4848e95a311cc52084e309e64a049428a3a94672d2425f909b1535285651a8d8d13491dde60c9107183218b40ca866b0eee2fa44b789fb9466428c50a89a28eef30640ca877710c2226c4b78895112219ac31692890972428c43b87470a9245ec4b391fb066e280a3bbcc19032a1ddc43049af8b7217b24cac62d21451dde7a4877717fa2e044d28ac7066e47ea3bbc9fb0eee2e244d78ad1260230823bbcbd505ba11cc3bb8995161a2e1a3bbc2dd08e60cdc8fd877713592f56335862d155e2f5463c85b9271613cc8ff49fb98262e144fd89a89e9318b45f24d8f85823b7a6b2ce39113932962c8889a98570c6416081e51f3530665ec889c97f7308c586c535161a0c9430585b924a92f962da90d497b3225444d876521b12f4e8f88bd297ab428c4bc4bd383424a3c05980c10a120fd25dac63321452cfe5f88b3d8b22344a514cbff0b224cc456342758b6a024c13a4955976a17ba3e3cad10b222b4a1b4cccd21b106561b4910706d206543e38bd5167a2f4c2398bdd14522cf4325862d0cd62b0c4aa8bdb0b9e30ac6c7857d089e1afa514c473250a2f6c561895585ba495a3e3c3690f8e2f945f48ca517d91f1e1b481950f8e244e23883a31452123a3e3cbf708e61f1c94284f3214e30423e3cbf708e6303c60885370f8e35949c547c787e64d621b4c36917a62f542398bd9167a2f845ee85351eda182c16e8ac286d30da45fb8f8917c90da64898195167e0da45f68bf107e614d42d4823513463ff42d78ba117d50da63e3928509e611cc1d190a718460da43a347c788e625543e392fd17c525561d189551c7e306259fcbe908e642846084913968a) (q (ReplayFast.packedGroup 6 0x1fda15fc2b505860312135cdcd0d1902be2a88608802336142f04003815e00440ca800304d64ac431882bf172a3914098850708ba1a4215fc195015e004400182bf11a1012e02591c284d704e413542bf82720afc135c1a1032e055c251861b167d000e05780110b9602bc00883490cd60654318867504d62e540e481a1000610b451c877b01fa4f12135c66b032a18c433a85b7002202bc13582bf85824ac2135c0af0342136a0acc26b02b24ac2008c0af220e02bc0ca8011094a0424366861b08f60afa366c195015e004425281090d9a19ac31886750852296a366c66b0c6219d43ec8a9102921b3428485508fb3141420f91268d9b2a440a480bf01821a0e28486098bc21a32272ca910292142434544a58cd618c433a84a5268e19ac3188675094a11ec23f8b43085e29aa252c42d0ef500460088462857f2a443ec868a802319ac0ca86310cea16dc057801103421b344948e4506ee09b6283850906960afa008c895032a02bc33586310cea129430d864f04da139468e81090016052489387230882102400882b7004e02d4125826f039a2d6a272c5070a121a0c15b91d284db06843bd84a7253e09b41358adb0c120dda252c4a50cd618c4272849b02b62f4c28288f7224e111c9468ad39e2e1022272c1a10cd618c433a877b011a09ac1bb834d17222e2c25344a5834219ac318867502221dec5b5826d04d649b477c837718f6154c5488507224d02be5698195015e12943188b95111a139409c889089cb13948aa8c0695a72e14252490d8c960a92252c0af094a2432535c4db095124360ca8631121a072444a400385c204443ee911702be06ec0014a3d82223cbc2548a3d094528a60888a96921b0654468c6310f8f16dc86a44a5894a226a356d177245e073407e890c894b1ab405781950c6229f40578139112a234425c84a51ede2f82252c1391452065425287c714d63b22252c4a508de186c2f685b90d0e13cc8538898894b128c25280fd245e2b4a468d0d918462ffc5358ad28d5b02bc0ca882f05c23b8a2a4d17b03a2204a28fc235229902be5c386ad015e218428f8549105d147e468864b0a3e3d0a468c64b032a19ac31890a3105e0ca407e8bd711a1147e279819508f618c433590a30a3e2f525ebc7d90c62129c65483bd02f6005c0a44bd58c62128c250810f171732a41de4b87815e2e1632582a503292e0e3258a8527151ab605781950c6219ac33a86ad11a213cc3ec81110946147e25c851f1125234632588d10e591ab608884d10d5a3cbc254847d00a210a41de40af9aca02ba5c0cca5113902be05787850ed12dfe4e49126921b46f44868ede8ed31da444e4b7d840e4a9a5add277184e3d3460e4b478a8e081c3ab4b4184522d041124b4584523ae41124b4181be1c62376ce750d7d02be0ca86ed015e1414284810902911bb60ca80af0a12141433586ec926b18943148d5c8ddb37545c88934815f02bc37685510d1a002c9048321208e40e425991d51ecd1bb60bc80af0dd928760cc8de301891bb61908a1d06a502be44a81950c6219ac08886750dda02bc2828509148a24d625184a70a52057c217804b19560522057c1950aa21a2c00580ae8ddb0654376893511351bb633585050a1218c433a811106a602d45a08a450946129c29486ed02bd2d0608881e523da0c1a49ac66b032a18c433a8111112a291449a8b4525062d042db49358222129c1cb8c690766249c0e691fd126a2d225a2c6811a3a14525a0c1e5060e18743438515054203042f045cb863e172a342c6b5060d0b4e16986848fdb111434646858d0a067c3f64b3f8692345c66b44c7898e1fda031c31900c6362c7bb813d059a069a366ce450d9a141c599c0b508cd1b3672285090d992c3603187f98a0a1fe2031ce0105c20c646c58f7723460aec031493da50a142449e4ae181b2026a568d1f11cad1e268f88788943747c450d4ac9a3e23b4a562d1f11c612a6e8f88e2a950b47c47124a81a3e231fa522d1f11b39076e8f881da8b9747c42e54a37a3e230da4ffd1f113fd28d68f88c46946747c45ad46e3a3e21b8a510d1f118b90c3e8f8830e868747c41a14283a3e20a0a1b8d1f106e11a568f886948f9b47c43e6459ba3e2166a001d1f1000528568f8917c942347c47ac49fba3e2313207dd1f101f5017e8f8805e93a347c459949b1a3e244aa348d1f10d21265e8f88996935347c457049a7a3e237b2481d1f11205268e8f891c6856f47c415b4553a3e2154a3e1d1f10f8523f68f888fc930747c4622419fa3e2067a4bdd1f118b125768f88a448f3b47c43ce4941a3e22a1249fd1f112b908e68f88238923747c448d493da3e2274249cd1f1142124ce8f8897a8f7b47c43de492fa3e22882493d1f1127d0afe8f882be922747c45eb47eba3e23e8a3efd1f11a5d1f568f891ee8f8347c47bc47b9a3e2387a0ccd1f103311ebe8f891188eef47c4859476ba3e236b23a3d1f11b6d1b368f886cc8d0b47c487a45ffa3e242a2062d1f1018900a68f880288a8f47c484c44e38b5e2e821fad2df01750656447819507ea1fdc41780ff245e2122263c0ff105d0fd64b783f4832b0fd40ca862d112a0724489888c88030e8c44643f58f8222720e4ca7d003d06560e483f50c9621840ca86630cd639cc4d18b7f17da08d48498ac4832b0fd4883866b0392) (ReplayFast.packedGroup 6 0x81c84d8aef1636425c87481cd072e01ea169c58f0b2a426c587420b84660832103c20712d2309c5d782070ca60b4c2d7934f1355081e5d78c270ca619541698207041607b459e420b89862ebc3298c27040e195416988490c7a196c25c8bfb076e0ebc48d83c3105e193c37a85cb03a6301c284849d04162872103cbaf184e194c32a82d31216245c31d84e90cb612e432c864f1252172c28482070626259a32ccbaf142e245c424863b0cb612e443b8659113d259e2518b01158e0012103cc27175e19544858653040e0b4a48bcbaf0caa194c61382d309d2268448b44c983c6151a1e1c655175e194c61382d309d2132450b8baf0caa266450f8a3f0786290a264c9a5099226ca48bcacf12f2245c4b38ac2967b24cc3d14a17984e2ebc329865505a6315450b4ac788fe17fa50bc4c318ca18f450b8c27175e195432982d30cb612e44178bfb03a6127434c44c398ca18f45d784c30cb5285e6138baf0ca619541698c55121526b619a833292172ebc32a8c2718ca18f432982d30cb612e45fd8baf0caa309c32982d309d20e5c4858999984e2ebc329865505a60ebc1db8539168e074a4b3c07f082e47341f98397158e45c407e81528cab195417a81ed0caa265c5d78c2709d20bd40e69305072e16ac3189287133245dc41e89671486494450b49998ca600844bc8917239a2b0a32acc59133212e432a89ad175e000c42488770cb22cf24d6c9ad18ba31624d6cbaf112a2ebc6328c27135627b4001882f167a4eb44d284c9899226b2632cbaf1091317616789db063230640cd892e98b3108c4cccbaf13312fde2da8dd4924f141462c42078a7207b45fb83b7075e249c49c8ad5040e072c8529165048d2d1e30d8b4698b3384c3454c5597ee37d48888c4d875e0b8c56a4c47a53e08b232cc33f0cb131163298ccd0cb5310631785b121a930de27281330a0a1452614c1ed1d052b2608c80008d3327843bd4347817e0d1c34c46e38dc62b243e186fc984f0964919477d8efa1c62610c39d18a930764898004983302d41048a0a945b49445b34a1f943e165c5164ab98c4a141455c88f6982f384444d4c15816e0b52609c3ad1969303e078811698170124026815e980f14e495583830ead2fde0f68bf697f72fec250847d08fe07ba602c2c1235d07be0f781df0051300e8f98b290ab52fee2ad862509412fde2ad821517eb14ec29e8ad4946337cc6a7434395aa0d0a4f2c9e50945242e4b38a31239a242a540c4f70c5e155c312861f0c322a025f7c7650cb52fae4008189119d2ac6558801493ff0ec48cb8bc483674b345d989ff03652fa622f845701892f9e33783f497bf1ffc453807f10392f764548e6f11c52f6e3378b8897b316546654bd7861e089a5eac01701312f4e60b858f19d12e466609170971711ec6c44b878c6219b423d862a970b08fc1384b81890630ea56ac11315a92dae0bd8516956f1184062457b8afa15ec2278ab696b7042c3e64a5994b2128a5a5cd53044d2a0654084a6967f014497444bf897e20ca59ec8e10b2a227a596c3ef224d2abe23d8aae961b110c35f4ad5821600a2557c6310cda0bbc6b54a8588e21d520d1c1a30df9297617090df063228ee0f58a97147303bc08b4a3385c20c648d14a03a2d216b469249ab90921c2c8b588608cb30d940c186588987130c4494999a276000c52e495589fa30022a4c1110a911c2e001889e8cb3319429745f7846a3102169ce3905a5152652284a285a70d5c0018ad505a64cc2290c5bd12a911260d08a331c890b4e0018c170e1630a20cac195155e06542248b2c832b2d2c19b899915a9000e001864b0cc606520e3c1c70491065651c82d30006192c0ca82a5002621dc4499289097214843fb442199762b42169ca3900060b4c44a42318b5a08c2169c86112de152441742318c9608cc21040638a1a05e43964003913a08c432c800306922f2c51c85f700c63ff44d58a3a80c7000c11881950cb20b4c335832700c517de0018231032a196450182d393da0d2431887f90bee0b4c8e98289a13a050c18982888bef0d24335850902de1a342fb8376947b18c41fa84b9147928ee7fe8acc9473000c49b8194934b259c4d2847b03a526ae51d93ad135519664248659134318f43c2865a8cb3225443081950c62000c612866b1b7a196440989a105ba18c46128a39102526865678ac7046a14149bc91268cb318c4612865913420b7451cd225113126865619229159d19664d09227135908c644e823110ed0c9e5de801284630c9c1188a39000606544498937002619643fb4a39940608c644a8003064e18ec49e8231112d108622f89d0864f0c9c001819510c2108440989378cd62ef2210c82f1eae45ea193c421064e000c43b88951126196687c8ffd066a2f2c44b4327832a2254001863b10c2196c32c84b90b0e129444b8327112110860ca87f7022248cc52284208007226c424819500061b3451c8a85112a20bc44982d922aa224423d882f05e603f478884a7126e225a542c195121a1b3251cc003129e1b3249bc39725dd23461cb80fd126d1da6399868880c72c34031400380064a24366c89b0d9a22521a2c13d0a0a0d12366cb3d11391a462a384a28b972a1434344a5a2e614146f3400390ee065425284d10972000c449852183121482252c4b9112a2e043b440038006)))) (q (q (ReplayFast.packedGroup 6 0x2d1c52e81e69333164c46f41e7938e22ea057c319015e049c4cc84d903ce07b46fa8db50036013c02083d3188e40ba3e2c8f1024f049c3e2831b248631c46158a31912e204c4ce88948f8b253c3e28126938f271c6b08852938f35844708a8310d51f1618d8f1118e2271c3e24a258b1a23623e2c5dd1166164c3e2904a938f358460b4987969e08d44e34127913622e47888c7111ca261c46e40af863202bc09392e50316135447a85bd14624112093d2e511e102be63d812706ea434c07181a7017e05d4057412789aa062c1a6918d1ec631a40938443144931ee1bc90d318d131e611a89cc98d336bc98b837883b3337c27e81d898cb13d40ec4c5d9e9a236a62ad03b1fde159c8254baf8f062eba623ce9907ba40d21a0c885068223b425c8d78868322141a088ec988b308c6808ec90b1a31545a38cf88e97013c3a58025022d0d06475831b068219a25b0d0d3262d0d06615831b21fe18741808c450606127c30b922318e2042c30c861b248a490c1a085b7068e050c3f48403224e36a41ca43418636311c1a0837906ea2704347434183060d02047d175093e023a583c49b0c5507ce8ba81f315732ae418443418a4a2c1c6688b610682336a62cc3a118a3152c302848e988f0c6c33484d1188b22dc18d86630c3a0c0c07e9302960311c424783a111311cde3368a2e83c31cdc1d885b1160236fc0248ad103c234c24b8c1310a3217444b84c27804a050260bc8dd020623623dcc4db22e51d163a288d68b1f0a7c3444341868249ca1abc1d306ad07d639b83b103c207d4568433d9bde163a18bc7b91ba60312091c33d02460c5a609c9270c553046282928298170ec48b8408f83e6023c8b68b01076e24e25fdcf1906252e1601382c503b616bc5c245ff96b617fc3ef4bf5947e0c0a262c4c511191fde26287f697df0ebc49c4be3a1960052087d29910f50426087810913612f666758ce325e233ba5e9c1ed15fe14ec2d590ad17b60eec0024bb19b9e22e25d7c5dd20892e8e319928692bb16cc2ac862712b92e7e2d590ac938b16ac4aec9c512b929165228efe8fe34ec43f841f783da07da1b8cba317ea1cda058c5af03ca0b1413b86311baa30c486a83551be201c2047d26d06e202c4313808e868716cc27b89850abe0edc1a14b918ffe4d4c4404b7d87a60e342504a3f8c5228fa193c66f064d2d9e31d8ca69267185466344cf8192133a3efcb5b0fbd07de49981f6924f1874493414582f205125adc53b1825016623e8c68806301640184b57819e3502553c3e31ab50fde2d883f68d2b006434a479785161e5a49fce0f194511be49f846e934b04446fa8319154e369c4d24b47863214e40f680bd1bea2ae60278db494671a8c09582e50605088e18c925b022628cc16082231c5a2ae20b6c5b5011605b2054d04d204202a47d04b3d872a186c2bf49739e3225ca587d06f20f20f747614ad7a0ae3a8c1ee9050959f09d476f82b50495088e8d181e504464a7c38c925d016a3322566cb8b0812030408f4acb8dee15f2563c04f078122861d0839f11412b0e0608b9095730794623925c954f2914634835a8d2307740f582ff0d212a06327893109b20b8404f8b87027e1f32521cad512260c2251fc2e315aa084c49c45ef8b7a2ec42f743318c9e18cc3ee855106621a2251dca3b1569287e1a8817b0aa1285e327866b141a0c6431990df060618ac0f58b5a941b0c64314847f13ff11f43f449e583a6344a4e7c0ef0ef5270e5b7858716cd132664c8b57173e4c044e741f782223be425381f7099126ce18c8448934b0c648d7915106b60b0401285b72252488a4d0cc0b04cf099c8e0499986321b8a4bcc7cd170d259e01284088dc7193c37a86e292bf1414893423f847e151a498c64f1ea524a62d889fe9237426c414490b93860dda3d6c445088e39aa3d2c5bd19d108fe11f8b7c8bc7111c2f146af8b5e17f2342c5af0f72067c2fe465b954e1eb232ac321190907c627e81f08c7b0b3c116822b0bbe0a741b946399c2605e42c7c11f06050d6e23781eb03ba0d6a237c3010612043449c435b944624e418142d386b609661708ab5219a0cca103c2e30d09074e103825903a611ba12cc59703a6163c10388e483a7081c0e982d304b216ac4da81ed15fe189429d88970c7218f456a89e48c7b194c5f7425985a6081c0e980031356096444b85870a6e2f4c2e292190f4a1692169c20703a61334169890b0b5607b44ae8aff0c4e2712266c5af162e079416289f509972b5c13b42d38996081c16992328997132c0e984cd08b6246a266c5ad0762160403d810b1501132e2c781d3040e132c2d590ad072e195432d90e924b1132e266858f0b2a081c6418c5109962602266c45b099a18f462244cd8b5a246c2c781d3040e194c2668aef0d5e42b248dc58f0b2a081c587895f17b1074e5d781d3040e11be3298c1683a7074c5d7882e84b3081c5f18c1083a711bc12c8c6503a6189448bd177039a2bfa237c9170b0e2ebc12c8c1115960b6492b846f03a5245e5d78207112d242e2c78595040e23621e1c5af076235ca169c58f07ca200445491cd103d02362d9808c837f16bc69c408d9dbe09dc04681be84b3096416983c28cb3186455c42d3840e163c1698655899622d2261cba700410f0e84d820712622b32169c58f040e0b4c506858f0b2e) (q (ReplayFast.packedGroup 6 0xd1e05782e105a62ad405a8c2b057a07741a3878b04550d9e05783670cd2279416ec87310b60b744f2805d104a21cc19288ec86cf051c6d284db12b2040419e4147815e051c55a8a9705a607740f6810b15aa02fc061814306ce100c2db8af286cf145c89343478cde11bc1a3414793420d9c0ee81eb0f8a051c0ee81eb0a8e0bf654184a0828f0d9c0ee81eb0f8a00942a382fd028e45c44a08cb285fb0d9c0f681dd03d61f142a38633093e0bf430b861908de19d451885b688df193426d42fd893e0d9c17e80af03da07740f588930f8a151c0e683550c6611bc3d986bb071e4a5c5c589c102ba1dc4750904f07ba41523d9caa50cb61ecc8d6446f8c66271c2374367815e0c0430e890b06cd26963148c4d09410d9e332805d13ca209440388f111aa22240c483669217242c4d0c0e107b1242e18082e324da242c521492f816a0832449c8771092224c488889e92170c24180822d0c52127c31383ff88c630041ff8dae86df18cc1ec929f01be02d41b748f9832a409a3d9c65b0b122a923d2c0bf01660b523b7cbeb11051c5e47688c910e6237c455922910491c56335863313bd1bf646a88bb11be318c45546e39a0a319c64f8e6f19e91b762dd87a48d9307c427a8cbc8d7b07c466a468f874622ea237cd750c550ffe1ff8394855f0abc27a8a50889327f46808b79164e494468343d980861c64020830886df3f34137431b93d20c6c58943419842321a18dccf3145a33aa0d3c1a716450c6644788951cde2232148c16322461b7211cc52f01ce370c222846683471ecc364906d07b102be0578319034629fc18440af8632068c057810d23921bf438c41a3815e0a441a081a3063608e426a8369a35e4544149826982f21ef211ccb4f1db9068e05783410636068c1348c71047109a68d781a1061226843bd4239815e04341a081a3063645448d781a1047218cc1b4826702f22b9413485b686d30c6c8a891af156a0c040bc91ed0d1e0da447c41a3815e0d0418d829109aa068c76e434186820a466bc836f015e0a4418c844908461c5423745ff82222d1a237c42924450dbe1b780af04720c64224846f004a17fa29ec55b042a14f429d8a2286df02bc4d980af052218cc5ca8ee10eca08e418c8c6908862972148c0af1366118c11cc291015e08e41a0836f0636068a11ccd79052202bc26186bd02223cbc11c84a28d7b02bc26182910eca0ee438a8b8885230a44057834106363b741b7cda709a90d0605784d9134a136a148c291015e35e418c8edd0eca1c5491186330892370c22185f514060de2148c0af063211246bc8edd0eca06cc00984c314b902be18c80ae8473188423e80511e720ef2111cd1d062505a62a9890a815f02bc0b48c2b059a03741bc41e38ca228420d1d0ff0cd2187424f830282d302bc11181a306020c2431182e30226488c3e281690756313475785b682d3068c0b48228834f34148b58b7482d302bc0b481a3060218a425084d10c46488c11182e3156a09241af86330a5a0de41ba8dc305221c9c3d18c7b13ca1b8c2db89ab03aa107c1a041a382d2068c167822b13b6066c3b7829d125d068e05781a700a2078c11180af02d2069c028823903ba068c51f87c5012e16dc1c292230d7a01c401b8b0906de1b9211cc49f0606188c49c8b4f0e2e488a0d3c0af034e283425041a7815e28cc0b48edb09a2088c17e852d0a4e0de41ba820f21ca07b40d385c100163b2a0d3c16906f2039c1ba8293015e0d7c4f28a17034e178c22a86ef047226ac1a0c3411333266447843419d4e0d02580c8c909fa23d2541c3ab08c505a605781691602136c21187151e722a0c4ed4b01995605a2541d0d31a4928c62e0841f07291e16518889882d302bc0b48a828847108c3c241e383c60ebc3e24223844602ba0b4c4db02d202ba3e2c9390f89108e2118b0694ff087453f837894bb1ecc4d5456794ba15942b3903a94bb3f942b18fee8e4b2c0473d85631d01069e2338d1d0e4a111c2be40af815e29740d389db063247241844c5d809e0efa52ec0af034e087c53f9134834f0c6462e80af0ede0b3c52e822b053a069a660c5752411069e0b980e5034e11642a9835c9957490c31e4c5d93b602ba622c027079d2c062b28e3485cf325c1ce8c60815f02bc18c82e7188a13645804c45815e0c6487f924318e2187418081cd18b92c066229042916f0b9c45b8b0111b531764758c5d11c531160e98c44815f02bc329876509b2074c18c9042994f009400d8116994b36d41844ca3816a02fc0d345ff8bfe118a63fc63305c22b1263dc675181b1ef42db4c01888636ba4aac955180213d46064c65805e00b40004a319462226a0c9c0cf03250f6636483d8988f11142974c2b80861c64089830897eb23d45d7c5bd0bd92d3e24f8b4787562fd2583c4c111a92a0e2318a3f941a128425183ab02161fa651f87e88c7316c46ea41698c7205a24a7ce1d11351e3e259903a8c7313446bc4169863619a44a78168868f18cc1708a97138e2c1a0eccc6503b105a618d81690f1e0dcc15dd0d301c60aec50d4169844631c418d90ff0c72186c30b8619156a2a5c1a381dd093e2b541898d870b6e100c27881690729271e313853f0a821f1656a830283cf36a4904938a824f46544f840af815e12e46bc8764815f049c44e8319015e1f1409384d9175e) (ReplayFast.packedGroup 6 0x75459d930b09e2083a05ec6271c6e023c057811106360e0c05e829793561d9426c829686371dd4742829f0bc50a5e1aa805d014e417a107c2e5029102c604780b105c2468c009412781864d22058c08f06b6049c05891a3162e24cc26640b1815e023c093838b004226ac05889e514da009c1aa8249052e0e5c1c2838307120cf41ff8449041e0c6c29985890a951126832858906362dc21d5d06520b20f8c752433d8af211bc583833d11d90e2e87f92e50c3a247214bc027049202bc4f283551dba2e7c97289ab14da0ffc66684d3209a0a5c808431b93e633e467f925116390a5e1d08492841f24ac5bd4127804e02c4057808f08c6083c2248b5b024e0e5c2ff831b0aca0a5c4a784d70b26162467b89f116de2c6c9288cfc8637196c552838b0b12065214bc48b0635049e0588463011e0eac10780af06aa2d6c0138449024e0c6c245902a824f3b740138449052e02bc1aa856d129e11441d09051201e16242c9812719ed15b6057856586aa40aa281c5330ad9135e4a7845103163162249cc9718f22d52245c6dd176e2f6458844518d92323c962444983ca2b3a1c5caa51c7e196a107c0b108c630a404780af13ca0d5471b89ab14da083c0d8838317563b7466684d308920ffc2c9905e841f15f43ba8301041e2c1c26d901d20c2417c2f58502845b15942b18ff08163023c1ad80b1011e08b422883d507063b7426a8666845b023c05883831dba0e340d880af06aa279453686350e3d06c61c5835a816302bc1aa80b1045a01c45c481b087ff2da467a8b150cca27aa1b8c4970916123a0d8c1b11c6e17720d8c0af06aa27940ea8a6d0362023c116835b004a0e1c31a81488363023c76e84d7036108b6058822d06e2256430b90fe86e3023c05780b106b627941c28edd14da08b42d6835509ba33347049222845b023c1ad8403004a07540a440b18b7202bc1aa808f06e202c433490ff0972186c30e861923460c0418181dd01fa0444124835b072a0e5c116863507fe124c2ca463589e2114c5b544938c6a43243b8867d202608d4477422d845a11c424945e5816a02dc2f240b1815e02c2264c53f16790dc61b8808f06b6009c37b8b1723461874946844d21c217721b8c08f06b60e1476e844d251a02bc319837106020c0c0f680fd0ebe13243348635039a16e437144c98c6a16e425c87990cfa4c0c2648af68f334c0c11646e393ca1b8c536867c8ebf006c0138ac508150dc6047835b06e20e1476e844d015e062c3af846501c2068a3afc35511f10dc630e808f06b60e1476e83708d9332746bb8c988d7b1b2435e471f89a6333428782af20b91b0e361871f19111d2e6d8874a845b3aec3af8339067e2a7a114c22d1a6e08a23c2c9e50f0633fc5e1933316391d2e64b936b18c10b9e826901105ce1b0c4c3871f873a0e8462b46c3873e0e8461c4665a4a233b231bc8ed10e623c4412901511e9165641391cb1035140e56f8cdc898b161447843ff90d2472c43a4371a1fe135a0d8cccd204d069e16285af0f75051e46a8189111102c64f28a6d11aa23d45b386c2811f268404740a781622662047c0a70cd2051c053808f152e2ad40f584d11471029e0478a97156a07ac51c808f156a077417091a3015e0dc40478a9702162ad431981dd05c2051c0d381eb0a8e128456a8f3d03da07348d180af014e36140d840a78d9a0e5c3378d1d02862dfc2818cd308ce295405388251156473440340a787fe029c3cc888087ff444c26291cd0fed069e26c808f156a077417091a3015e0dc40a38527011e2ad40f68a9702160b848d1866f015e18cc33a81a70286449c20f85b686e30b4c15e82df845630643c541a7817e0b4a047c1a706e20c0c30e8665034e023c057835505bd0dc60d3808f015e0d541b88c7103da2ae403d87a313ca177453687830eca41821b8c08f194e31744d5808f194e069c163433da0b640442d0906085bf01743b29026858f2d7c0d141a7834e468c31182c7176a0cf20d3c37106120c0c31486230c3a189c16f81a686e3023c0d38c710e96051c1b8845b034e38dc6388785034e38dc638808f116e305c1ff81cd18dd0ffe5c9892311690eae057805c86e3069c71b8c71015e12e404790ff0c3a0c040e681eb274e045c01283d306e2223c44a936b11190dc61aa805d15ae0dbc46c8bdf07963c221b7c58917ba22d21b3ca6d0f0640aa0d3c08f09b102c62cb859511b9023e0d381e5011e1c7c05781a70162023c92d91a30c5212844d2839713562794621408f834e051c04789ab015e02c4268808f13ca0ace15988ec834f069c78381a702160dc4250836f07560d9c33483468757313488443718c5227fa1b7c3ab0fd10d1e4f28716834f051c26880af06aa069c4f28a6d068e1aec6584347828e279440388251356116c46f8efd1155069e0d381ed06e20cf668e833c85fb170464541a7828e13444d589e5034e0ace478899917e9051e05789e5028e468c30e82e105fa0d1c33282b2868f135417ec1472346188c0f2862905c218741b782c705c6496c56a83470c520bf21b3c9c917150d1e0a3925b23460b8c56a849f2346188c0f2862905c218741b782c70c4e0ffc1164147828e28ec0a38347015e279433482b3999a0d54813863705650d1e26a8147815e27940a38367152e03f41a38669100e1ece46a8d431111))) (q (ReplayFast.packedGroup 6 0xa0e4f2831d015e0f620e5c1cb093e0a0a0aac8251156201c0aa88d4842b048431982150f8d02c68b885050161135e4f2831d0e2d1296002813f122512769d38ae1236a026c04e8227016a0064106421583da08541699114892722ac45d91eb11bd122e5e68bbb0aca2f0a058c0b1224d11be46a841f91562324200d23b11d90fd644488d5100e0dbc87c43d990e6209442d8889260223b21d7c36f23f50e560bd868a86df21cc19b885a86cf34cc6df435b82f21a3216ecdcb1e410ace6948692855f127c2e08394840f2d8c4e141cb868a1292090c1cb0242023c18e857113ca081c0f285af10e6229442d4207811e0c744f281cb015e0b720f1c9e510e5072e0e581210cde3b620e5c2e10242078c0e581ed1389072e0f181cb05c219bc047831d0c66081c0888a450802152a103c12103c618cc33780af011e0c740e5820705131d941fa420793ca33b46738b1519ea2eec2e2933283c7072c1708121011e02bc14481e303da16ac4da82ae83c7023c090828903960b84337831d0c662f6c10381cd05fe07740f585c10566078c56842b393ca22741dc81a30d8612e44f2841f1175081e09081cb05c219bc05782af040e0acc6ea85fb044d0ace4fa84d6855f1e2c1ad81d517ad0a2610f8366847f462c6d491268413075418941cb8cde048431992df024218cc94385f5024202bc17082090afa072c009808f063a3ab44f2823f05fe07ac2a580a314e21d940af80bb0306124a11fc01305c2001488b815709b214bc09c897083970484170866f0c66072c14481e5058a16bc13b8005253e011c11385730dce15bc11f8c0e851302bc17081210396174c4b9866f219a091410385f51ba9072e090863318620484170866f015e18cc104857d0dde072c5ed82af1baa16ac1ec82b306de0a24293912686df030462281d48567128452c8d48855f04845ed89e5011e0c745e9825f8eca07de44e86c321d222ea0eac0bf048a3c620e5c0af05c20824047831d0396136c348808f063a136c37781210afa02bc4f2800524da044c0ea9127232605ec227830f1695075626d8423035247540a1850f055e02cc800907f210a3ebc7eb8f7f0e320a2c03b84391a223af20e5c0af011e0c7417082090afa2794666889d0396073445d81ed06de107a0e5c2e1000a081c653835b079d0486047831d13ca23c4057812106aa023c18e89e514da072c2ee878303aa22742c6906483970484159808f063a02bc4b489e514da11bc24581cb23f626446fe8988839727941c54121815e023c18e82b303da072c1d7853d13ca1e0c2ee878503da097c002810703ee0b844f2831d0fbe1a541dd85ed0f1604e44a083830b1a04846118be107e62ffa1d7c2b303da07dc170808f063a02bc61487a312d24bb4009835b027204c426c85190f41072e047831d13ca072c47a41d593ca239a0e5c9e5011e0c740e585710ada239a0e5c2b303da001417080af18521e8c4b4804f15c608241d7926d03aa12748ac857d016e1c640e54571815e023c4f2831d111115b6978885a8acb2f244ce899e8a9700140f581dd0f39135e1028972899b38b45654493962a33d49328bba891727945e48ac1133e494459c446f93ca2dec5e88b2b1402424a14bc6c706c9075614b81d526162cec8938142841308243a9897288a304cc06244498c36129a20fc37111bd10063288d2883c732ec0f143ff885216da159c9e5011e0c7415986cc86b7030c093890e83970e0c05786330cde0d6c2b887cd079e072c1208c15044d0b1e26c82c687b3189430d89350886160a1dbc6750a4e107c278438b91da23c42de88f4871323c48fd888886df237c1d088ba828f051c40343679dce00121adcad518390cf626d8548863307b457f86270609010e230804285f3223c200889482e305c407b42df81c2010a169c3b717dd083e7788304838f347408f41b196d208d44f540bda6aa10c2058d20115861ec2047c0af0c6602f40478c3105a60b8455a82bd016a07741ec82de811f02c405e845b011d02e647688ab11be39bc45d408f8162023c31980bd038e07b40f28aa3039a02bc1aa82f9041e43fc38d861b0c2e187433a830300ba02e40d883b90bea3b9c18c8ad707560dbc46c88db0b8a238218cc319113102e605780b1011e071c0f681e503d62a8c17c820f0e3643fc30e8303020e186430d81dd01720ee417e420f86aa279410742f9838e07b40f2808f154602bc1aa89e51c6e083e536820f02220c0c16b887311da489441242e7867a2d0a0e3c08f017a02bc31989e506aa0c043118dbd1962187487f8a6d124a4b7c31481c7041f0ee44d584d90eca0b9a05ec0bd05f20b8455a808f015e07b40e691a3145219bc31989e505a604e409880c3041e361c1ea85190b6e07242ee88951182236c46e88e111b21b7483d42f9811e0be41ad41b1836236a427842f986ce0be41b38c71015e0d5405e8ee70712468c02e86bb1b0e16dc87f861b0c3210a45184389a11e0d9e05e85dd015e27941aa8366867b02640598148863708a45a0892f07b102f60478e37017a0b8451491a3221227943b280bb11bd0a5e0618105150d083e47888df1176277436640bd815e38dc4f28a6d017a0c048d18aa322120d5431b85b911da21cc46f85f7104902f6047835b1c6e02bc05e830903da083c0518296841f18a43ba8e85053e) (q (ReplayFast.packedGroup 6 0x289a0a7c633017219bc04781210c9e0b8400281e503ba075484e862b0a6227940f681eb039a2b441cb854f11bd04362c98c588173023c71b814f011e04843358bb513ca02bc08680b8829f27941a18121015e023c086896911be23c44d5859311560e7c089d27b11d9043632792851796173c6dc408f811e0c749228120811f023c0fb8633149a07dc047810d0b6a2e8a086c1f7021a09644f2808f003e237a086c1130c6604340904113855e048408980af03ee0b840a7828309b20d120a7c259022602bc4f2812103ee00140e6814f17762f0c7a68bcc829f001447881c70fba08bc866829b0d1a13cc282820f23fe2322089c0af13ca0964104848b02260cd44f18296822702bc10489e5011e07dc090825902260a2407e81f70fba08bc05789e50446053c0aa8904841304840fb82e1011e09040ee82c715aa0824201895e858f096412081eb03ba04842a3863321aa0ffc25342418c6604840fb808f21aa1f640028121011e0b845fd820904820b1c1a887bc858f0c4c060817b0c1102c666680b0855f02bc4f28825100e222447889e711a90a260028059094e11fc4894259811e3104090420f9922325c29b820e84471b1c5f5914d1005083e6488c9b2266325a0fbc121011e18cc5f28342823f252c8d9895282270f4400581a90006136c211811305fe41da089c4db08463ec2086cbe5011d02e64788825075e2222058d3031175023e05c808f023e02e404789e50172043417091a3156a07b40588a290cde18cc86a88df051216da086c0b9011e02c405c811324b604348d181e505c507ce53285e08227047c0f981ed039a044c4f288df0162279421184db0a92069c3a541f3816202e4184810d05c60c02089c0b10172279405781f303da07dc0888aa3039a0ee43b281a709b2405c173811283ef0c0c30e82e5067907ce05c80b1015e0c241808107061505560a7869b12c902c605c808f02aa02e451d80b082ab25bc05c80b1152e0b848d180fd13ca02bc0aa80b901620b848d18ab503da2a5c0f581dd0f8a07cc54d80af0c660d1486a86590a0a0abc09e85b7080a07dc1a78ab683ef09642eb868c83e702c405c8ab503ba0b848d18209152d071e19a89e283630f2c28140b1817202c404741a78d861ea208fc0b92489044e0d88cec816325bc05880b913ca02bc08f811303e6071c0f281a683e7279405c80af038e07cc11141c781fa0552089c0b1041e047c23d8acd004e042c0898b8b1282296a08fc0b1041e18cc0e3811f21a902c64b7820f13ca02c43dc8ccd03ee02e48b040b18172083c0578927060a07b4058830c841f02e4107924513ca11ba107c0b9248a2794163820f01720b4c35a871703ca0c1c65242d393ca083c05c925b0e2d0b1e05c82c703ca468c92d811305c50b1e05c82fb068e083e05c81ed041e0b1c18c8ae300f50b1e10780b922c203f44f28c71058d083e05c820f0216044c4d891090c52313417e8938841f07b405c830505a6083a171c2e306350c1e020822885ff22241e58bea85f7134485d42838d6a08220d1c9cd187201fc4a540b9850602e40d1811105fe0c744f2863305f62574618822285f70c1c090863301720a0c0d181110cd60c744f282fb0512237a17dc2fb060f0a0c05c81390172068c141811117a603f418e89e5058f1d94478930318e6325c61c8c7d19210a0e18e80b9034604444f280fd05fe0a0c4ae8492834702e418e89e5034607944ae8307058e1bf2183c0b90346079418382e50c3a001409080af067b0cf427241a38172068c09c8282868702bc4f283d8867b04dc185c61d186d0b9e2a78db10a6633e20d1c31d13ca068c23742c7863a0cf20d1c121063a0b1c00281ed043e0b9c26c8003077217040d142fb8e2a0482173c0b9058e00140f681210c664354335831d13ca16dc51e88de858f02e4090831d05f607740f681eb043e0b9c012842107820b1a17dc121060e187417284e4842b100446a40b98242279418e80b9000622ac473898d11bd02e605c821503ca16cc1a190ad009e28e210ac0b903ca048418e89e5060e189c63a8215124e1ee437e4215863a02e40f289e5060e189c63a82d711be216c47388c90c8e3cea0e5c20d0e4e163a05cc121063a085405c81cb194e2b1c51c8041058f0b1c00141cb86b60c2c05c82fb05fe03f44f2831d039602bc090815515e614148938ee70bf61e3411380270f150d6e05c82fb0616279418e8215093a0484104800315b6209445588e711be201c03f85891d9d0c2e05c80fd13ca0c7410a81cb024202bc185835b061a333446f88ab175a22ea1adc0fd15e6055408fc505023e17d41ad430b842a135a05cc215063a27941858005039a02e418e89e5070a0fd645588c9244e23b21c2c121063a45c48b984a5070a257c26d430b93ca0c7410a80af02420c2c1a383f5061b0c3429ec4d91e9d0c362828d85170213c44b38c3a8617279418e8215024202bc444880706de43e446a80b1068d08560908ba70397072c10a86b50d460bec18e89e5093a02bc478882510b6222445588e7117623b440383d9054e14dc238925700fe1e2c1b1830d06163b9210ac9e5063a072c10a822391e222ac47388bb185e237a10ac31d13ca02bc0f6800507b1072e09086330f8e279418e82150226042c17f80fd015e04840e5815582aa22220e5c1cb0445) (ReplayFast.packedGroup 6 0x1d1c7ed84cf1fb903b606884ab0a5614b43328fea810700e46a98fe2807300e40648ee71ced00e606880391fd203b47a88ee70296146c73b852d1f0e020c37d40ed80723fa4068814b0a3617ec07691db1fd6292473b852d1f0e059c0c7808380d61b4a01cc60f0072052c068851b095e12b47f28feb02ae3e1c37d86d12376020c2088413216a3f9a262c27902a912ae3588f5080d737440358fec81a312ac068818b1fd112ae06884d481af035c7f4437d86fa386c46f437d8b0e1312104c6a31ea103462fd80d104120df46c9846513b2111c7f5912709563b9c93089552716136a255cfeb1fca12ac7f4437d81a217ec2208464841303442fd849f1b263fa47f280d7895e12ac7a891df1fd5034606880d71fca36646e28dc70942186c3148b0c81af03441048fe901ae464c2f840d781a23fa41d880d71aa639dc1f08003095616747f540d781a23fa42578f5081a310442438dc71dce127c73b8fe30066199c3488fe524c20df438186a90e7601a477980d101ae3f72348c4431e724c5a333cfe31dce39dc3338f868be32d7c7f284af09563d447f5817f0be11a0e1ef8fec8ccf17fc067803300d21a8436c837d074a3f941bd8b5e8893112453584dc889314b426a844921fd19962568fe88ca317ec09580170e3101160228b41043a282a323c005023118de6e8873a8c6b058c307d1d51ea118261f18fec8bff0fa47f645fb81c2039c11545ed8c964e2c6e086888bc7177482545a59e2206cc66c85dd001116760bf815c8b37193426c446f8faa1e2471343ad81c211aa1c8c75b15290a4614886e4868b0d148de80ef03d21f7a1a2c0930b6618bc1a2800508de009400d83ad0efe2eac33a852d072219bc9508b4288df0d1404985b30c5e115433a860f14e90d16237834525364c5a237c4c308de39ca2cac66f2642443a2c7cd1f221a46f22c1cb250ce915ce11e827283b72d4499681da800f1074289800708c62b6c1dc8cbb252a46422b8c0cf1b0115b6824878f1ed115ae4f28cfa898f131c4474565843619a22a5c92101fe2bd21ffc3ff1dad1526282860d11ee1a2c0bc82a10f7914fe002883c8a0700fc6af867489cb4b7c68e42a9893e2ca2102c83910860aa441f41c3840a070c4b944e3897620da26bd1fb10150efe24c83be86131fc462543018602135a16ec30905b9020600c808089af001441c4217878a135c10b821d0ace3f2c7f68b992095135e74e85631d35132626f850e894b19ac77741b3863e06ca18ac6430629127602d8077086a469224ac15f01de3282249ca37094d122e002832087a70f4c1ed83e91cc106ee0dd800503f11216517846f8c3e31d2228c35500e1108e37683ce846b209411a887284fb034413e8aa6880b0f8c2ce432d865a0baa201c32d23d906f65cd81bc8803235c428833f10fd0ffe6c88e4e87b343dc34e938a87a73e7c1f18e5e878319bc335835500e20fbc35d8195166d0ed62c4801c875f17e44d4438fa52e1e321c2c0b51b910dd614990f683af0f541e980b703ad0d7618383d286b705844d44347888e4e2a1a2c2c103d23b7a1a1ce0510490cf6011801703f10cc65d88f050b8615da0f9c1f327150c760ed826e863736a48c583d3071a13c218cc8251156046467d809b1d56201a18bc5ab136a0ed45ad8028861b094c80242e985d20f442ab430b944a225205ec0bd08c50c260008dcb04aa3ca2183c20301450c16101805886070e8487441b18b1206c2180ca950b0a2a32024c0491a610bfe54e8d9908610bf65c2802885f7252441a42e383a24b544a682e285f305ec0ae42e7817e03042f342bf857e46f2172c0cb1b650b8e93f854c85c346fc1ae42d3a2960dd2163c42908561f8433a42bf81de2ca2159c90317650abe30b8dda84db0b040d08e4523a63d3c958826c85371b6c59741c7838e052214bd0570ad63fd2144c04d1afa0452141c63108f6196460942678a662a2212cc8a711660e7444a424191420be2111c0e108cd083e3358dd4841311f479e41f7800a1c320f6c0051ad500c601d8030828b2bf40a241eb984e1e320f2c15f01de2a420f0c5e10e661134229912483bb31dc22841d99cea4a5a0eacdff0d0d04263128109094d071e5ea89cf02910026160800881bf037c13b4195832a0f2c32d415582f603120a7c1f10b860762098cb9b0389048624a88c8823f111c3f64111846a0c946d585a48217012413341078b5e0c5a05cc6490c8a2c72054cc0b03c1027e1a68140811f02fc060834d0d050016090896f0172027c09c8633017219bc04781210c9e0b84002809f0b3618ac083811113ca02bc1598485252e042c0f28bab0152138c23140a992d20934098814b0c9e146c37a82bf0fa203140cc80c7010e09bc8e8868b0a4e1d940d380a8821702e4009863301720b84047864f026224f486a87d1021607b4606410b81720b84047864f0fa218cc86a893d02621e8c606409f815e279404781210c9e00140a7809f021603f43d9811e8217023c54080b8813f02e4170808f013e042c4bc414f817200140478121143e0c4a002c08f0242193c05c82e10cde18cc54b800503ba08440aa814f026a244c508838f252e13220aac0b9000a07ac0ee808f18fe14fc252414f815e27940a78155199a201c44488d5262223220aac9e501720014047812103ca02bc49e8331066a))))) (q (q (q (ReplayFast.packedGroup 6 0x13d427e8059250a3202035c045007e3f8c0648fe7001e10dc0b380770106028406b80ed015639dc02a806b234902ae05580f3a53e3bca076c0d3030a061c7ee82cf172d035e041803f01421fea055c045007e3f8c0648fe7001e10dc0b3807700723c9c065814d08261cc407640a180723b542534083830600e4041929f02bd020e02280391e4e00fc7f1803d01923f9c007843702ce01dc73b80cf1a7d01160228e770bf601343be8fe4809b003c2598312808b00fc7f185ff007e019402680a100723c9c7f1803d001e17ec03486a50daa01147f2844316be0e340418193094e052c00284c68107119402c84d4808b028413c80c91fce10dc1e28e17096615847a880451fba380c2b38fec809b39dc7f180391e4e3fa424683e70952223a022c5fb04fe0a047f086b71fdd00fe01f8d531cee0c447f6403f807e01140bb808301923f9c007843702ce00e479385fb00aa00bc06780690d3e1a948ab870f04021b5413c818f018a111c2218fef1fca0e0469184f50b8e0ff2022c00f1ea212cc17f403f80723c9c0a5814d1c5e3bca007c0c91fce3fac00784351fca00fc6d08fe2807f3fac02280c91fce003c21a8fe508723fbc01f8fe900723c9c0268e77005e0a1c35286d50d421b6434f8e29015610cc2fd848d06fe0e94208841307e23bcc0bd8789018a03ec7ed80d71fba052c8f1938f1f6d01367f5804501923f9c00784351fca36847f1804d02fe2d7c0128128809b00e47938fe9091a03247f38f5101d64a7c07a8ef2807f3fa46d0804d1fc5003e0228fe9001e3fac01f823b1fc500fe0228fe9009a003e0078fef01e63f840b28feb01923f9c03b80391e4e17ec01f8e77005e033c10b8124807f003c7f780f31fc23fac2fd8117031a00fc10bc28502f61e220c6c0451fd6016c7f28fe900723c9c6d08b5f1fc64a74246879a822f37146e380cb01a63bcc068c5031fb900fe7f5800f1fde114c0798fe102ca03247f380770bf6473c4c7872123761be436781171de600fc068814b012a09340bd80c5052a0fe47ee40d182ca03247f380770e421b3c6c080d10a3605847ee411782ca00e4793814d14ee03440c6824d1fba0d7c006400f81e63f840b28feb01923f9c03b80391e4e16e4146800f1fc6045c77980350196053413081251b423f9402d8381087a421c10b86cf01a23f72092c055024909860078fe3008a3fa47f5823b9b421a0c7f24125a23a0a1a08bc00f1fc63fac2fd8dc51b8e11144f081ab0ce9003e0228fe900723c9c1cb848d001e045c254879a822f011408b40f588261d0a007c0451fd2013400740ed9c86473a007c0c91fce01dc0228fe901e63f840b2828d01da39dc01c8f27091a0e5c00780cb01a63bcc7ee803f1abe3fb410e8fb70abe12a475f400f81923f9c03b8165051a03b473b837f00723c9c246803d234a473c84386c50e0246c436783a50822104c779803f1aa203540a5824d01a235bc7ee800f04c208ec7ed40ed80aa0f9c067911d01d903ce7f585fb01e61dac7f740f381e63fac0c085fb088a1f540228fdb01923f9c2d080391e4e3fa47f1848d1fda0f942548bec81e73fac0c085fb088a1f547ed80451fd203247f38da11fca0e047f683df0ed61d1c7f7925f166a159c7ee91e10bd61732022c0f31fd603d47f28045024a3f8a022cfeb0bf603cc07a8fe5008a182473b40f39fd600e479385fb06c20eec73b802f019e01a435091bb088a149c2328411085603ca1ddc5fb008a0d860648fe701ea3f941c084351fc60eec1e6852706c2033c0698fdd02c2085a1b0c44501923f9c07a8fe5086a0e047f1852706c2016c03b85fb0c6a13148e743bb81923f9c07a8fe5070210d4383852706c31b6438880391e4e00f40648fe70bf61114232841107f60e9c26f85450006143a07ac0390147113c29383cf1b52028c92184d28193032407a43138ca23d420dcc52d089104961ed8fec81eb03d4779812506263faa092c4ed03f903d67f480391e4e01e401a81251f0e032c0a683131fd613b42898fe3091a03d47a8876d0a3606e207ac15f01e9049618981251fd50c4e7f484ad0c1d0c461f182ff9b323f920c9c52d03263e1a104c5fb1b2627645f940c9953a03240bd84ed121103267f280c91fd5064e28d8527031e059c7f540f38e7e3bca06bc29505423f747f080d181a62d92064c4b30c1d00e6307803901a2035c07984a10191045e7f4804d87ca3fb201cc0391fd60344332403981ae034401c87b71a5a128408c8117009a2ad2076c033050d035e6cc8fe501ae0346076820901a23f8c027849f070634d41dd85b105fd034618885fb01a2292473b82091de6146c29685271f0e3fac0b383e11fce10dc1bf84130956064c18984050e250c4e1af8fe7007237146e383fb09be0c4c0bc8fe106c23f746e187a489571b4c202cdd11b350f8654e80ec862317ec01c80ed1b8a110c0d59287153a2d7c077838d0dbd08262fd80391b8a371c88d90a3062103b606885271fd63f9425982088193191c01cc03902b63bca041cd531ced00e60768f87010639dc06480391fc603440a5851b0bf637146e383e11fd2127c29386751fd610a40b38d990772063c7f2854519621b4c2338fed03a61c74223856708090f86064814b0a3617ec6cc8fe507c21cec35086a523761b540c78c3302ca3fac7f08445146a) (ReplayFast.packedGroup 6 0x20b42f982a7101629f44158177108612240bfcb19107505de4f29289108105d6152883281572794420864b0cc220dc4f288410c9612e450240a382ca20ec48680ab0146173c41f4165905e2634418412b931a20ea04ac12b0b1a164c04a412b966220ec4b48839073e49ec41e41298b2e20ba08bc64b09b101560f58de48087416c80e8e9f20a63fcc21a827c806f16ac01b862f0fb500de0948117006e010c268852e8087059422d812b02fe061422d8165240200dc021805502ee0f8c1e588e3118622a437083f302e905de01b805508b605fc0c28177112e226429b85630b4505fe0c2845b02ca480401b812900aa05fc6d1812b031a05dc7669080831b0f2c47188c311521b841f98ecc8257439c0954187898e0f2c2bb405588b616ac02a41858b5600dc22d818500ab2c642688054830b16ac2e080430de234ea0bfc1650252116c08b80050e5214ba0bbc89111320fcc4464175896639420b2c5ab1a95056e4189177109500de26189e508b604842d5845b273e27940028037012f33ec3b28174806f010c2d5845b273e059408b8e631d2e056c23089e5000a13dc5478b5f012e3ac471d889d07b63aa401b832082cb116c4f2816502b505d608c84d91e8d059644e88ed115623241f4895682b7010c35c8cb082430484476412d93ca20f48bd8b7480f72acc2ac40438086354c03d4129825214242d582330eed04a629385ab1bf204b4010866922f22c6410d8128825b116c23a85ab1bf206040388527022e18bc09682e7047217f2096c94308b606fc2d58527000a11d458c89e51bf206040388dd5063104a617385fc824b152c50941178b56116c9cf85ab0c5e19d408b8aad1a2a17f208bc62f0b561f6c22d84590b0503d64558cc3100d022e2b38de88093012422d8457022e2daa024c0f5011619b42d69223024a016400a8deb0b5a24ec0248430824b04fc18b40f581ea0af409240f5811616b409c80f50bfa04f45f4829f044e46d45a58430824b04f45f440f58b5a03d208bc5ad0a1a08cc5f440918b5a024407ac66d09da19d43198014812316b433686750c2613c409e860d0c2a116c5f487d102b9022e2d6866d0cea04f404880f5058a18542d682730666022c3b585fc81eb08f45f4409181ea04fc27886130902045c04882fc822f04f42d6866d1b8615cc5f440f5800a0052079c173194631ac64240ed999e0ec408440eb99f62b2206bce6b038e034630d81dc819b4a7c24a40cb819603347c840c9819220fa023c04701de056c08a40c9814219ac4ac40ab906620f46b0882e80db20b4036882a8147192c3b38839105e20cc25e80a311ee20d4086883f08b63dac41840a389aa2c62050c9e51081025641c89691075020e41b914f108501b641b883300da2ddc27d884280db40fc035c91b1081016e5fe827480b3009c00d81f880af162c18040558c9a1724937404d8a6e1714239403d8a0a23dc150868a807301546248c54801f00f40078f87007201641e7838d00ae016c7f5852b0146013202bc0571fc601542ff8e7680b700e479380551cee00bc03680c91fce10dc02d80571fc60dfc01c8f2700aa39dc017869f0d421c3c36c83a707f6151427e870a80b700f402c83cf0036015c7f180c91fce17ec6e28dc70826016c7794059888600f202bcd99007901560078f870072015454c81b880ab00f46cc80391e4e3fa47f1848d1fda19a41f284a903a62fc2026cfe90072128c0c5403d801e3e1c0968fe51ea200f42578fe9001e3e1c54c8039037101161978a7a807b013473b803d1ea23f9425984af1fd63fa43048fe5001e3e1c0648fe707ae011426f842b0c223bcc31b8712809b00e47938e77005e00f47a880c91fce3f940078f8724c212cc7f583d709be18443898dd100d901160078f870a5205d47f280c91fce17ec22283d702ba11a426f8fed0c221c4c0cf919f0ace348a01ecf51082200f47f2403f8a56276201ec03d001e3e1c2968208807b12bc7f4400f807e3f8c007816701923f9c01c8f2700aa00f477984f5010500f601f806b1fca00f494f9260807b011401c8f27007e3f8c01e800f02ce03247f38059093a3744026405580aa01140648fe7007e3f8c1bf80391e4e00f4007843702ce0254779806b1fca016424e80571ba21c441fd839d009b01a40268e7680d717ec6e28dc700d502561bf84130e7e1aac1fd406b96be006c02dc4430cea10b40d5918080af01140648fe7001e10dc0b3807700b601648e74055807e3f8c007816701923f9c01c8f271b8a371c02b851b01063bcc02a80cf01a6034473b405580723c9c0648fe7001e059c01f8fe300ae146c0418ef300d63d4494f80548107104c1f640558a36011401c8f27007e3f8c01e80c91fce003c21b816709e601dc73b80550ae246940a58dd1263201a4278926109022d7a035c0570a3600e4793803f1fc600f40648fe7001e17ec6e280eb0eda03d40a58ef309663f945af802500360e3436f809714fa025202bc04501923f9c01f8fe306fe00e4793803d001e10dc0b380770bf6015c231846b0822110c7f2805b00b246948e7870123760e9439f80f324c1016606580cf1de64a7c73b40579b8a371c03580c102ee04047a8805701a6370c7ee40578072015c208804501923f9c01f8fe306fe003c21b816709e601dc8e784b30e223f941fd8b5f07aa)) (q (ReplayFast.packedGroup 6 0xb202ac5050c3613c4002803984061e32016c5050d1600f447b8179156e1782012c00f1e9e3b9c00585050cda009430d860d027213c40998441076e0abc20480391c4200b401b84668073141430d84f1088204cc34087af16660782016c005001614143468e2106a60a4c14e81ab00b2089a012c5050d16002c0bc81390a2900464f2889c801f1414007852d1705003e005801113ca141400288e7004a05cc01c88f7005a186c278801523160d4c14e83211892003a01cc02502e6001400580110baa0a840cf87c101ba1952016c0050016141447b861b09e2462c8ea83210ad9009600280110a0a1a2c346861b0baa175c2788199002a30ec0128af8802300440058505005a1cb4345868d0c3616e427883ef23aa05bc072806113ca239c01c837d13ca239c6f0885723f2168a01cc72d091500b60168505007202d405b80dd03e601a201cc173001600e4150805506a500e60b98011005a023c14e834f0a0a002c9c58005064208ac282938b000a002c19088f70c364754278918b044a00e476581cd11ce015c8bd8206811f1414005808f018900b600580e3005a481c0b98054805b038c282868b0d1a186c14a84f1089a286a008c0370016141401684f102de186c28a803d11ee04e4008402d8a0a00b4346938b13ca239c01b866d13060d3c517882510e623b428f88f0811f030c6c2813904d500b601b844d005a1782034c00500161952016c44d016a00f42828a650016186405f85b907de3104629802d00ab04e40d2402d93ca239c002855b039a49a4096400b813e141400581a10ff2066c6f287c30d1630ec01284090c1a19b43a7400b813e14143fc800b005a1a341a680550aa500b600587f90a0a00b4059805588ba0152016c02d013e154c1bb402d8a0a17e407380fb09ce023a005c5050016474c345868d052a039c068400b8c02052c7a7809f001614143fc835f0a3619b41a6855306962874063845d01ce038406d8659015e475c39480d7022e4e2c60888f70a7a0c6c30684870812091c63d802706f61c9c2a2855b039a047c094811b005a01a435086d9075241c483587971fed04a60e988e7025245ec54a90f3148104a65a4858d16f1047e08f81d30e4a239a08fcec31d6e3a3c7628e3d1d1239fc0b5843b00e606da08dc02d16ae3bdc7d4402d805a00cc787411781ae027c2a980af08ba19643fc8681022e14f40b48b86822f027c2a980db01ae13bc057845d0cb204dc336862d1eaa251c31580190659035e04f85531e9e141407391af224e02b618f84d8813f002c28287f9018602dc060844108aa047c22380d71bc9002e28287f90016027c278844100160504095400b8cda28bc12685050ff20d7c33b851b09be052c13681a10c0204cc094834b0f7a02bc0018165143a0adc2a98ee723aa031c394811b0c96193c08b823f00162c3c0b580ad032205d67d48fa507ba399a056c6d70d9e1be40d78501139602b4156411b8a0a046c278813302520d2c3fc8165143a1c8c05787bd0cb204dc3368ad30ce618c40ed41699cea102208dc505026604a41a587f902ca287415b8723015e18040d081370cda184c30d847b08460a6c08d81d504de006426641658b221eb20a0c54917c904ae28287f9013e13c42048025028230ec05984e702d1027e30d8483013e1a2a094d1d3023e0ada086c85b000a48bc03640c981222f8a051c0a3002602ae43692d11089028e40092d10fe50286002806d814201b4035866b105e028c6048838814701ac03680c90b2602aa036c06b021a20e4036883f12ea02aa036c06b021a20e44f28841220e028c41b8829106220b441e806d0a6a20bc184839f126e0c9c2a7880b160620aa086c12b00d6043441f8997107604a43978840825704a40e988408253043441f8037106e16ac418883d00da48ec5798834821b01ac2f489e51082192c08682a508c5043641888330f9220ba041d17105de4cf2035c84300d620dc7b2914e80d7020c050812b00d60254102883a812b1934152408380d60284095883f02ee210a035c12b10860434035883913ca21040b2808280d701ac25c8095234e028204ac82d025620fc4218829067e135c4168843105204ac41f896925e220ea035c10d1062210c095883f00d604a44178095101605d441d8f11212a20b20bac84302562cc441f412980d604ac41f882f0b1a05d2086c843025620fc320810d108204a425f8656821b04ac41f882f030a20e441984bd02190616417817f10760f2c095883f0b1a210c2e185b105d2177483e412b90860614095845b031906160c2812b825620c20c2c8430b5a2bcc17d412b882204ac41b803713ca0594420412b908620bc208812b10722794420817f030901b6036818d108501b63168837220e20b40368c1b06110636419883709c6453a0c2c83b039e20f20bac17f1075020e2a28677040a020c41d412b9062151409589e5108205d44f2884101072c6425c8677010505960ba883b02ca20e20bac8390c9a20bc0ba8831073e43aa0bfc82f0c9a05fc4188185054a1f2441941858a7219340c2883f15fe4c146038211248506160bf85e908c505fe5ad85b10f9505de268817f0c8205dc5e2847b0f4e4b220bbc6410bd24b2427987a70f4211ec63b40ab93ca210488380ab014627944208177097213444178c59106505de4f288410c5a) (q (ReplayFast.packedGroup 6 0x128a0bbc44f0e5505d68bd800e82e702d48ee416b845e0caa0b4c06d0652003a0b2c42908c5050618383ce827f47242534137852a0dd2096c7ef1022062440d412b80a207b2094c39f024739342a7411f8982000a055c27b036a47da007c0ab0972003c4348061229e21d2055c1e30156469c42f40ab908a003c4348061122221d2007c1e30c5a02ac091800f0b621f6a007c00500da02ac4378123023e2194001800f24fa21aa08fc1e309a2464c8c883b101fa21ac97a811e8247219c437800300c221d4007812310ca49f4435803712c221c2091c00500da02ac0f1800f09a224a443582e3023f078c008805910e102ae001886300c221d4007886f015621ac01b8baf10e102ae0078d0280c3018443481e30c9602ac438811f054a219208fc06110d2000c01b886b001e49f443740ab800602ac432811f0f92218a08fcb5321d621ac1cb85b124de21b4081886e81570184434800b10ce078c00784d1000a2e0c23c806d09e602ac431811f10d60b8c02c411f89a224a2055c867214e21ba04ac18918950186437809500c221b204ac09510d6265c05585b3094a49bc5b68864815721c4055880e812b078c007809510c63d24407922d000a046e0e8806c8157003c0f190951e22217a04ac535001e0fac0014061812a003c620886300c23314438409583c619ac4358095101e39cc43885bb02f90256002886b001e23ec036400f801e02544358003015621b42c68871006e16ac4348d5715e6219a055c09510d6003c0f1864d09d20a944318869015621c44cb8875023621ba055c1e3012a21ac29c8561000a01b439c8c751e22203c42f884500d221d43cf8766812b025443880a38b26000a04ac00f03c6000c2c4886d0c9a0254788884510d2192408f80a30b9e4a141ec857a814721d402e867e801f0014036886f10ca11c40f1800f072e43a425c86610c9a02aa007c003001e21c4091886b10ca16343e4886d0fae218a007c86508e2048c435886f006e21a425d8005001e01b424787551202028a030c03710d216ac03081e2824721bc432800500da2bac422411f89e613e4942887482370d5c43985ab00c348ec636886680b301642da80611e92046c2d28d86823718b453e8f4906a9018602c8cd90c5a29f42da80030b2619d4335805d1c19016600180111046016440b8d611041016600180111046025440f880d05b21914299859304ce209c005935f10310046001801100b2207c22d898d1029016600880030c9a2c6415284b90606205a008c5af00220abc15240118b5e18b496f845b0a8a000c45083b91bee1bac94f92c680072264008862d0006046c44f866b00b2226c2d589a7132e01842dc8897102614dc239928710c1016608d889f0006004402c85b90b761d9c44b405990920014036938d0022000c08d889f0c96047c02c881312d226140e5411f823e204c02cc059133621da08fc11f00b221dc2f480110236227c325800312d216cc26582b5137a1da208fc0110006046c44f864b00b221dc31682a3054e089c409929f0b66261413792870531046e02c88771092046c60f889a8237046c001884900b221dc2d593330b7217142fe889704360bd208dc003000a01b4424805910ee004460f889b21fe186448b40598022000c002806d0cc60c7c78880590c3a192c44b88131092227c29b85c505b211cc43087910bba046c2e0808a823707ec4fa89ad0629000e0088003112a227c08d811f063e3c440d98897113618fc2c285ee823f000c44f8877023e226c60f8848823f000c44f8877023639b49da884882372254002806d1026074455f411784824a2a034c33f122a0d94155806881c70f4c0ba40c981922ac206ec66d0b29035e1c383be811f0304047403f81ca00fa05cc63b017103460118b84813f05e4201408f81861eb2046c6490245003e0f4800e80d30b6499990fb22ee43b421f816725c101860f48bbd001d016616087d303d2313a02ad2450bc500f633d84f3165a168a01cc1d1054e097417b814d0d3500b619d83d10a764b3a012c64d21fe16ac9828b7307061f2a007c1bf058a0232005c66d0a0a00e4005800f0c62449c9069170801f00b400784d91261002e02a8039005a0014282800f0aa20cd460885db0dea193c942800b0cda0a0c0bc91d113ca031428a80e7027e016427886130902036c18e8c7b03de009401e82dc80b3003c28285510c9e015400581790a2a279433682830cb2249c01c802d000a1dcc67d8d671ad1015600780391822176c28285510dea05e450e4039807214140778005001e193c005912700aa046201cc005001e30442ed85050aa2193c00581790a2a1ef409c803880af007416e928b0b262ec2016c00f0c9e002c016813700ab04e461b402d801e4914016866d0c5a193c60885db0f7a196437a8505018a036c0738f550aa20cd42dc92850016249c31591d1000a191c574821104de31ec02a805705ba2ec40bf91fb021d015e0bf880d0eb2205a02ac26f0fde0b745d8899b0fe900b6007850502f21542007c505001e192c3968a65005a11840bc89d0805b1414007802d03e500964c48977139a1d64482400f801e00947a7850509b2449c5039170807b24b48fd8390805b141422084470cb900960078f4f0cda009422d8455005a186c30683b6805b00f42f088f6804b009402a88f7088e) (ReplayFast.packedGroup 6 0x1b4029817481970014036801f039a00f40e680ce812f42ac46f4021904a23b401081cd012e08d412d4097839a014e002806d003e00f60098cfb05ed0086002806d104a007c476803d002608d406e8f7311be3104010838b0b4d0086002806d11da209400f8013046a3dcc46f8c41004100f6412800519f60464075803d00a60c6404e8ae1016e006c2048f25049e3cb2029c00519f6014c21280cb120e0d0a01ec00501d6209401e8053084e109412d88ed000a34f41a14053800a025a01ec005023233ec18c809d016a02dc00c801b048a1024795401f8152007c02980f5007a048406ec4171155014e00f803d024222ac08980dd00a6237c711800280a716cc517840d0c3e1bcc02980de81bb02a4403800500da22ec3ac885a807b02a400f80050cda00f4478803701ba0d0c1cc92df19f604641dc81a71ae1037601e88f1006e237c00f88ab11da26fc001403d801623d4336801f115602a4403800500da23b42de80dd145e237c29a8b6726e200f445d40dd8152007c07a88251156201c002806d21de054c45d80fd08f6129c1cb91cc815302a406e8737104a001403688ed02722a2c00740dd815200dc478801f022623b409080dd24d61e8c47340dd803e04840c288aa815302a401c888911da001403680dd08f631dc0998139001e2a2c41282b71a12474a06ec01f07e902a646f801f115622ec1d180a901fa431a054c8ed11be14d400f88ab0152037408a88bb028e4bf44644147801e002c47a88bb000a01b42388641177d045601c88890ef601e400f88ab022a051c005839911e20e2c7298002828f22ac090841881bb00e4444877b003e22ac476866f0272232497e88bb1baa056406e40a9807222243bd807911da237c00f88ab000a01b44128a8b03c604e405d81210972106434c84a90d1d007e08980391112001403680a91b1e20940a388df003e04320a3c0391112044c05481a10c5e1f3c2d8861f058e1572054c00500da02a4917885a8153001403680fd19f602a446f8147001e36344128da517ed051e47680fd000a33ec05488df0a6a18c453e89ed0686029c2a64115873e2272089c005022601b2065c00505ee01b201cc0cb119223b401c88df0a6a00140368479192a216a01cc115007223c4002806d06be00dc46a814711560d1440381a9078622ec08c84dd199a343a0a3c0cb119200e447880370429045606581471156048408a80f5082d045608a80cb028e22ac4768825007223c4464800500da004c01b88df068614d462d80bb05ee153c46888ba822b032c0a3812111da00e4478800500da003c11a811522f61d8446f81cd05ea239a0a3c8ed104a00e4478800500da16b40a388df0c5e4a1c00782db06de0c920a3c8ed104a00e4478800500da14d40e88115003e201c78e82f70a9e22ec07e839708b629aa08ac825000a01b4086cd8d001d00e6476800500da045446f8147021a20941a182a700722c2c403801f03c5051e08a88df0bd223b406588c91156048489b85b9071616ec4738d2725050436086800511da16d408a88df0bd2051c67d8631014e148486a88f4828f00140cd806c822b001408a8147031205a4002806d022a051c476818905e6180c16b86070b6618bc86a88f514a647148ce4189868a03f40fa8cfa828f045447680cb024249ac0cc411591da045400782352126216a08ac825054e17a4002806d06be051c45581890712095c19a822f022a0bc20c4c5b111da073497b8b8f11cd051e41288ed019623241f9926b11ce051c0e687a3030b0e5c20a4147800a01b42f4835f07120cd41789089045e045616b8332822707340c440cf801e00140c640cb828e23d406580cf022a22ec08981e3000a01b40d78a85100d033e0a388f50196033c46f800b08f6136c5e240cb828e23d40c2800b000a032a0c2c00500da051c47a800b0226078c06788df10b61cdc0c2411580163332089c0cf11be23b408987371049044e0028a8b00d9033e089814711ea002c002806d0a8a033a089c14711ea002c002806d022a044c00782db09c21ee2089c00b09b602442a29193014e0e5c08941158a8a00140368115035e003c53981cd00b60d0a0d7c14711ea002c002806d0026066e356885a822b00140a388f500160d7c2458114828f051c47888ed183e216a0ccc96911cd051e0a381e3012222ac0cc803711aa066c41281a51376201a0d2c0370025066e0cc8677004206fa0ccc14703c60244455866d000a01b446f8199104a04e44039371177a22ea0ccc8df000a01b40e88189a2ee216a0a3c339000a2fe40364115823206a40a3818881bb23b445588c916021b82067c8d51156237c0678c631175033e17680cb91aa136c20f847b22e6296407e80ef022a020e09c816880ef033c0658eea80eb0ec42d8855f01da2d6c041836680e710bc0af80ef055101164f28751008a36940cc40458ea2066c0cc807700e601d4337866d008a351c06e8d54808b08dc336866f01260694022824b00e2030c20541a5a24601dc03a8d831bba1c242258dde833701dc039807503321b046ca8d46833300140cc40dda67603720ccc7351b0d065e7738d53094d064e33784508323024c05e418fa3b209da067c0cf0e91037e94f80df0e3106368bd806c831333ec78d40a7814e000a0c2c01319f648ba0bfc19706ed05f63db8a59267a)))) (q (q (ReplayFast.packedGroup 6 0x63fe8153114601fc010887d13ca042400f81251182009446382a7049a001408c8d0d00022b8404d9263274e027405a80b70f46231400c801b048a101c2f08f3082a72794084801f024a230412687fd000a054c4578d0d0f6a1ff4002810913ca007c09288c1049a054c68685b100da48548bc415389a20ec45e28d59095211fc0408a20824b0014036884f275a049446389e50212004400f4125800a0084036887d109e2794084801f01ba0492098c3a10005049602288ca80f701ec0a341098212008443e4109917e1ff444884c1203103660468a7c8043279401091a701b213444578471234e12e405087550ff9036606f88bf0cee143c8d384d509f2000c0028f11063e230c1e5835d206d034e2ba8e79004e0cea058c69504510236316809681130cfc876808d06c643ec999828b01a613fc0a9407b8c7e14cc25a8a6f00eb12c487d4045a5e20112037c64b012d01a6335813103950126883809680870674044928e8063342c345402d869225ea015c0050cd607642074025890a00ac883928909720094024402b805600dc0ae817b005718bc015866d0d6600b42d58031005600dc0b584d4805700b416780b100560d542d58031006e4d3c26a402b816216ac01285c1005626d401682bd041a0b3c2428037001a010c317928700b9010e82c9055024a1af2015c5ab0c5e00ac8c18afe805716ac636802d0b5600c410d90ff0c3200dc0158ccf09a900ae016821b248a08742d589b5057a009410682cf090a194c01b85450bd203640158355032a01a2015c02d090a00ac1678037034a06a2018c56522f100ae015802d059e02c40bc89d4805712142d589b5005a010c10d855f22f2088439682bd004a083416882cf0ca600dc2a285e909aa2b9c24f83b10132262c893806923aa000c0068771078e00ac7ec8f811e9600c4801402b878a0f8c39286bd1c9239f4732802b1ca901a61e2806e808701a4021406f80ea00341d581250d7a01ba03ac95502e901a601690ff0c322bfc10e85ab00f61cb416882cf090a194c2a285e9199e0264034934f00b901be75083e320c501a68148e911e2a3c02021c0690cd100b602185ab0bfa111c6cc93050059010e2d5806f0fc61e34021806f006e107426a85ab136a00142428ae70a8e01d4253406f8b563a1c0c08ba90aae010c2fe8485006e13540aa8a0f021201bc4fc4181808616ac2fe8447006e06041c285e702aa13520c0c043006e0ec426a40438b5617f401b8b190cc24a2430d8a0f008627e45e2818a808716ac2fe8b19251200dc8d3866922f208442238a47043e198430c92cf140e0f44021861b09e2000c3b88401098219e20bacf0b1d42167c83140438086417a0b5c98b224d059e2fe86890e8e1a1a0a8c3972705051e99990fb087e0cfc16c836306ca45dc87680d302ce051a092c22d052d02e6831851d1f39012602480b1a5120554034c03709a901264f28005006e0554473804915ea284c5918537017211c49818bbf024a004c55540498b56012487483970abe0734002917700d901260aa800513ca00dc458806914c2273464b8b9d15fe0b6429b92570c3202c452f8b55002601244a581a302a1042e58f80c5033e17f4149868881b3042c06c921b0abd05661a489a282ab16ac1074069839a001453c8a60808b01140344153808a3602018c0450061051e02292e0826701141584129808a4482089c50708dd029609380a481bb0014036811314ce044c06e917712fd037633b889101ba04cc9d6823102522b62099c67701ba224409081330b12230a099c67701ba04840898005026629a465b88fb13a504ce09990f70b72224432281b0826719dc06e8121022600140c08351271616e409985331032051c5048d8d1541051e9d6883d08e62862099cb59196e17dc4e94121851e4a1208ac17902f61cb2089c67701ba18b461241119f9a2e6c12540fb88ca276495740f58c961984293928481d703ec4d440dfa20e232a06ec8c701ba22bc448859324fa231206ec891118e232c06e89ef117d037648688ca819f07441b840cb82de4ac2058c2db0221029e2eb82b90bf9025e4f280208107094412a8fba80f309940dd40538b5e31b201cc44502a9008600f80050042014c01c83ef224e136c8b9817d01fa020a01cc01f007222ac0108053082a0e5c26d919280a7007c52b88d4807323b4002806d004200e4444805313da003c16d8a8b104a45ec16481cd02d616fa029c8ed11e2014c47a801f191a2352029c021003e014c00280210c622f9446f807900da209447680a711f501e6010866b1e71014e26d8928804300140108cfb003e02c201ec5890005008601088ed003e004c11a800f000a433c0364021804200f41a28737024100f612f8005012600841f78dfb057e060c00f88d5199a1492010c03d045e0084476805311e201e40df809680f3008401e822f117623b404b801f11aa1cdc1a288c9115623fc44e4053807a08bc01088ed215645340cc88de807b00e44448021117600f40e6805311be0b042df826f115601e420d4053807222243e98020807b008401e80390fa6222201ec0391112008446f82c111da22ec002806d1cde22ac17b926719f5008600f88ed000a01b4412802100a608d4129803c80a723b4002801f1176032c02983430b52181429b88e70f46333461f4053800a) (q (ReplayFast.packedGroup 6 0xe1408b84450c9e0484002866b0bd208443a98353002604a458c81370eea062402c8e33025a396472e8e631cb647d473440598c9e19ac08285cf02221dd40c4928501ea276406d80c7007e000c00285e900b204b406b83e31f6a3e347d685a11041035e7c78f831f163eac8fa8fa680b3000c2b085e9003a0fa41f18059026631941e4806d0d4e074437f80d6826f050426a41339f763bb41288fc080b32c6436582031b3e016480f41298916045e921809682270e1461a411197961d1c94241058b5a2e8207ac00b012d03b603d806c81af27942cc40bd8b6a024c76f816d058a02f2054c47b0001027e8b88000810f124c06e405f89e20002010c39d000500260048671058209c485b8edf00420894336836d16090086160914106ed0026010821d043e0de41b98b8d0012111c02f40219aea19b4043807103fa0b040bf837700e219b4338866f011a063c1398aa92676030c4fd840b05660082043c66d0cde09341af836d03ca0dac108918f0522021c04982630dd234648b79185179e1dac3bc809f0bd21d7409984370de5027e68c866b06be04142198128811b301418f89e5015101a625e800280af008c210402d960645ea015c1390001003659f822701ae0602005c02d0222002c006928909a2001499690c30a4e4e2c2238a650c961a2c015866b06a24b9c3de809f01ba07cc29c85b6805b003494484d10c96149c29680ef000a0464345800b0e820792006c0570c964a24293938b005a00ac345800d0a5a13440af808d01aa2b740344057a512192c293868b14ca09a2016c05701da4a243258527271616e4268800500da00b40888bb11336198c087402da5121344002802b00da192c293868b271600342dc8a65245e05a417b802d039a211c034899b10b103b6002802b2512134479180ed039a002c25c800108f203d2088d2890a4e4e2c33585f51b0d03d617b849112d503b6015928909a2001479185272716111c25c80ed103a00940f987a3072e125c40b40ed800a4a24268802b1e46015c32585270d16463c9c5800d000601a41138cc11046164c6954057a48a4a24015864b0a4e1a2c9c5800d088e299400184d1001600143358d53253e038410f8719018a00641a8824901be17d411183f700ae068a006c44701ce154c00640599f9e0954786402ba51203d4015821f248900ae07a81e909a2001407a852d0cd603b4597800b0c96063401580050cd60ee46bd818501b20baa015c64b0a4e1a2c00584d10226000c126800500564a2c02c85930b122ec4942857680b30014268928b0c96149c345918f00062c3c0088059022e3dd4259906a8057134400281190016149c325868b0226000c0158e4b1e7e0f747a2402b8a4e4e2c223802b08c20454342402b8c96149c345800b01ea12e426881132716111c33580ed022203640154111a48a084432581370afe14c400181cd022205144598341092d0516382854e826f4e2c22381f2822719ac325809f033104460008593243a22ca07ac0f5058603d408880c101d5044609b80c50a120442015c00b0c9600ac6fd41118cd6037c1a381aa81eb192c07a826f028a044c9c5844701ea192c13781450226172c2688a650d16002c33581a506a20442089c00b0a12044a0a2c0f5251209bc005864b0a4e14b40a2868a834b03143ea8a2a81eb4a24268929f034a0234034c00b0c9603d40348226834f192c002866b03150696944824d08b6036476f848503470014036800f0652016603684d1251601645d8408d8a4e036c1a3846680b7073402d402b811a00aa034c08d00d1067604681d882230234088412b811a04aa0cdc08d09c906660468b0c832302343a7418d811a06f20c5c08d08450626046838e830b02343d54183811a1d7a0c0c08d03d905e60468be682eb023496f416b811a1afa0aac08d03ed054e0468ca882a3023485140f1811a03c20a7c08d1861049604687ea824702349434109811a0712081c08d1b8503b604686da81bf023433a40dd811a18aa04ec08d1729026e22181408087023403e81ec8003010c000887c809b0c9c23140018002013404b80031e22230c4c688c10cc6026c32588ca809b025c8d384d10002000c3e488ae80030134451808d012e000406f8677013a072448f88c0813b068418f915102f20b4a03fc2af0cc5013604b804d09aa469a026c08d000201345ca88a2809b025c0008003114603b4788831f171a02740848995009a03744638caf020632b2026c8cb118201fc5ae8cbf197201344eb407f919602bc03f812325962bec4e98cb716b20b649274123919607c45338f4c82130004310866b225e232c28785dd0e321de40a78792813b198c30b895880ff01fc504409b812e009445f88c7191a231203fc96d107a494450c404380860282030c58d0005010e04b804300fe232c448884f2512231425c809701ba230440c800126020184009891f09a2228c4c088ae80ff010c40c807f03a245dc427407f918a025c460884f004a307c4634043812e010c465866b01ba28bc46040438086025c67092e7001d010e2d788c7008a213a010c1911382010a00fc1d102450006002802100da21f4000881913ca042400f81251182009446387fd109e0114465928909a222bc0a88ba48003008443e89e50212007c09288c1004a231c153800109a22c6400187e71185) (ReplayFast.packedGroup 6 0xc9c1c28101248d01fe04b807f21fe186c25392451326118c4e0809d02ae0b4a01bc07f0c42129c5c6803680ff025c03f8097063e025c4c99243171a3ad431e816480e720340e888528097057c039804a81b7233c27c88e881ab13f427a88d6806314540188d631bb1033633480968167025c0128462815b03440ba40a7897604c40518c508063376401884c881330084247408d854e0232038c0710a5d02363df908880e3311c07d4061889a038a02bc0ef0f2900de5248d748013002404b4017814e0962004c9931e220c7c0028009002e198c30c802701de300a00bc01713260c7c0028037034202340668d7501be0da42db405580063e543a68f60806f264c788831f000a0024014c119004f3cdc0138f3307a23cd408a8d531c81009e08585c11e69005e4c98f11063e0014004803706b2046422d863d1e6e0ee40eb8f3302163cd2004c009002e00143f28027006e02cc945806d275a3c8a013c017000a00242b5800b1e2215dc18f83311762018402a401781fa1dec00b8df100334504038401781fa1dec00b80db011a037c216809900322b7406a8009004e025c7888228804f02b47224017812e149c8d340099326025a003c007012e19341528009004a27da004c0970226005c09c80070c9a354c1528d990012030c05b80c1088e4b6c30f87cd146e015c78881350856115c0d68763237a0b540144009812e044c00b8139000e19346a982a50012187c2a087cd146e015c215802701a64c5c2358daf016a46f40148135048500a602180831046028c40e4027825e1f32004c0970226005c09c80070c9a354c15285790afe16e414f8027000a00a487f8009007219842fc82110f3a092c1de849f059610ac06e80839c66045404140dd9036317c41340bf9d42045482a40299506270405f80dd01f200a2013c0270212383c55e8af08273001c04b864d0a8e36644b141139b4a025c003864d054a044c0b28dd4823b2e440518ce48227025c003864d054a00e44a88a0702260be402f4113800e3664089879501a632ea089c007012e19346d282a512b20402069c42915262fa200bc097000e193415283b308c6254401c810102ba281c02f80170f2a0c9c06940bf8cde19ac50382e100e1002622385f5140e4d3c0a980bf15762ab400489e10fc1001e0038096801b00140764007800e009401c813d0226354c0a0800d11c2220407bc9111199003601e803911d2233c08f84f9001a1dbc291400d80720c9c32d91ca800f044c0b2807f022627041e88145001a050c003815d01ed001e09e8139022627dc08e8643000e270424c815d00be12dc469400d822627dc00380bf08c62704325928901d612646a981111e9200320a2c139022627dc0a2813d000e02fc23189c1067e0cdc08e864b251203ac24c8d530222003406c800e828b2f0401e8bb882872954093846a827b04e409e885882830c7c31e413d804a04da09cc5e90226018405184630762236207bc0f707fd044e04b8da301fa002c0028113006e04dc917806a826f214c01e88548227025c0028da30016044c07e806b245e2152089c0971326368c268846d00c200f409b811301ca3d0209bc3b111b9044e623803d00c23b9c00584670bca237409b81130ac60454760413798ea27840308ee7000a0f446238467016a039c09b8555044e08340e08083104504de8bc89b501de2882099c4d90b3643fa094c4451bb10486054805e80070f74001411587c6000a089c3df0005042e1ed8002820b0f2c00140fb89be1462071c4df0815034e26f8148800304f400040d18cda0002065c1c10385031601c81f2817f19ac0c940b38366025a053c545048102461c9818281130cfc0448364810704cc0418ef5049e3bea041c0830619018e52484a680b3354c07080591492134438c929f22e2005c00d80630b5a36fa031c1011d1a050a02ccd531dd1012682f84af1ee100e601c804880a7038c001403fa1fe025a01cc091007200fc07a89f5002601bc4db81cb02220064013805902b2018c02983510729014e01f81cb02ce17e458f80191a6201642ef89f501ea042c5f488fd01c2000c0698adb00a6038a031c0f5002600fc33585f5018a1a1c2758062812300e401f80910c3a03443c540918b5e029c01c803f02ce17e44fa85df04e100e60a78091022a024401c80fb0196122c1154039812217e41a8868d016602fc01c40fb81220d4405980f5002646d404b864b0cc243dc39685f50a1a30b438c8d531a3503161a8817b0f0d024607a80c50186175c1a7868d0a2202441c240c5829e031404b83af004a192c330800501ea004c07d8001044e2abc26a40fb800a137c07d40638286427407c806281f7089c19e8142818b03d45f480e101f6025a029cb910ede0ed40964049812e014c07a80490e5a435c06240c7a512025a024c0970092365c07a80c58cd6256407d40638a860372029c0970c96198404b864b018e03d402990f701f6198c6cb4053807e025c32580d708f6044403185d70a16009406280530cd6010c1878104822319ac08481ca820b038411340d781ea1352031c063012d031e22f8097018e018c0cf40c78b5a025c325816680a7014c04b4059807e16ac4da820a807f025c01f864f0cc500fe2e781111d161abc2e7864f250a15ec2e78111020a4a1407a89d901b6031c5e58113007e))) (q (ReplayFast.packedGroup 6 0x41e483780031d85005e00b80310a3606140ff81ab00ba00dc0a283d5003613d44c18120803701e482a90631532042c82740178062146c0a2805f002e3b9c6a980e10e32027c00d8b5f00ba0354831904f0216415200bc05f009201540a2805d002e382c03a8078802f00c428d80d5002d01e605f906280eb001403a4017800a034403f8121033a060c00b405f8062146c17c404982d20564050861b094200c428d814505f2001c0248195023e41da024c0b920bd00c602e803110d20514002806d0092015402f832901fa027c26480d5209e418c0858e0b20aa01d6221818a80bf3664003905705f2418c25991d51ee101260b4861b02b2128425180a1000e0122018c14501de01d4297803100be001c07780950093415c351804880bf03bc02f84a0806303bc6cc803102ed01d607780370a5605c405083fe80cf2c84046406580ca171442b406580ca171429f406580ce0192035c13100d243a2032c0650b8a170c2dc81031cda03ca032d3ad0b8a019c0a980670b861714032406785b218fc9d4856914de01d43054065804a040a027c04f0946017e30d8168801b0864006405582ce0032028c2110019013e07281928097013c0028157267900fe311803f00310076041801c807f024453a403781c605bc0b640358bb2113c0bf403382fe111c062402f888e05fa006d1d50019005e0c88462801b045c006802f03d2009400b803502e600ca01ac2df005f003408b8035136a157c114802f168900d60068017004a16c42314033804e3212017c20d016a3ad2006c017006600bc006802980522142006c0cd097200d4006914f025d00ce019802f022e005c01f803710b221548b38850807f03ec09a9167025d00de00b8033022e02bc0178677067e43ec81480db09fa049c6bf80a900be032c0454033805e005c0198853006b03dc09e4033805e19dc08b8017006604dc01e80fb01b643ea019c033005e045c00b8035119e041401b40359f3219dc01f8da9014a00d481c9029035e0c9c0ca403f89f2411a01acda9020a40e2019c017030a06ac0728a1a805f019c017810511c200f401b402f80ce045c474402992322132013c0e70285008604982bf165e02f200bc1330b8203340778005002e00a407a8f05004e146c010803300d6061c74a9025005e06240d68f950e9a03fc04e40338052005c06680ef000a061c7b04021819a03bc00280170052009c0c38017019a03bc07a851b1ec24a7c03290251e06062401a81ad03623e540a681630ff600841724029800a033407780170051009e00280cd01de005c08c80f5004e3c143f2833f021e01b200bc017036604cc06680ef016206cc00b8033019a14b4077803f023a012a01fc01700a204cc06681b30066009c296803f0c3a052c07a851b00aa017409183330aaa01e2025c133019a03d40028189028a1c9c091804b141501567488f5d07363e4a019c0cd000a03d4035813301de03f423b92150451005e09980cd0366068c0a580ef000a06d42e0803f0c32054400b8cb50ab62b745974017819a0154077803308b6005a02ad033205a04547494033819a149c28d81b7015e3a6c019805482a303342e0852701de28bc0a88017036f3d7c81684b3206106d629680cc8267033407781328367033494f80ef000a14b424a40cb828a032c39341b1a05a3ad474a405f953a36a402f407180e200aa08ec1df1d6500c623e84a08013002401840978012047202cc059012d069e0d38096832b00240ca41af80121dba012c025012d03ae0758096835b00246dd40a5801202920d5c009169905de0bb80968023004404b412d801204b2065c009019506a600485ed012d03160628096834b00241ec8096834700241e041278012049a0d0c1e7012d043e004810e833f0024401419980122e420c9c0091e81063e0048ce480bb002402e418d854a025a0c4c00914a90616004929a830724fc04b418192a2025a0bfd38b012d05b6004869682d3198404b41678cbe025a0acc64d012d054e0048bb68293002443d414580120d520a1c00905a9050600481a8827f002443c413d8012220209cc0090fe904d60048886825f002443f411380122212084c0091115040e0048bc681f7002444140f98012211a079c009102103be268809681c72c6404b40c38016251205bc00b0ff501fe06080b70186111403f40dd82624e02050c3d116f902566d180968017002c04a800910f622c4488884c812b002404b800b117a21ec04a88b08017025c005809d15ee001453182d91e0a0bca04ec009012e21ec04e80250142213403d88b2813b001403688b9109a0024022887a811f025c325808f1879019e922809680c7495c4774037812e490c2e090388013025c01b91a70012135201bc097063e018c03380371c5d019e08b809700c6469c6a98007093e00dc4c9835f013a2d844e0918d004e481474d8f991ece3b1c03340af815e237401e88e4815f028c185409d812e3c440a0408186b6025a03fca150241018e04b831f013a0de404b86630c360b3403180970cc6186c25380970cc601fc30b831f1e2200dc0578993010208a414486390165027604b803713260aec04b80371326328c331861b1e220c7c09f8c8480ff025c788831f006e264c16091ab01e6430201bc097063e00da026c09d009900de04b8037248a264c03f89590206) (q (ReplayFast.packedGroup 6 0x8c453400d800e002c056801b006e39b400b8061003205d2001c01b000e038c25c8001006e002c00180ad1cda005c2e885d300c200640cd8a4b020e07340ad40038022000c00d80e309720004098806d019e01b400681471019000e00d800701c612e400580bb007201b408688268003000c00d800b004e001c0ac8169097201b4008800d003e00840008025017600740a381d122f60052012c9b901590076036800d028e0072010c15902d212e40038179028a04340108e6d08b605d42e8803e804301ec00e401f802201b40068147003d006e0148003001a006c010801100da01ec0124029801a00a446c803901ea19dc00688e5014e1d12014c00d11b2003442a802901da0042014c00d11d1000600088b0804f000445e402580022bba010c0011905007e0008aec803b00044be401b8002324a00ac001153d002e000801b00da007400a800a803b001c01c801b002201b4404807b0fe5006e3ff8001018601b407f800d260612e407188d8802f000422d80208023000409e8011029204c48744011801a12e407180fa801b01b4006801100d600040038039117a000429991771a8a074423c80ad102d0046006800700720024470813d00ca4cca006c00910a60034000884c801b04c40038017049a0044003800d1232214200bc06d003e2032006c03910b9002601280078002001400180070012003445e8471002e217403682d912d2018c4744017800222f4413885d11de4c04007891f004622b2006c0050012003400b806d003616f44cd801c804711c40348098803b0114406401b808a215a00bc485000d003600188f3001200140368859067e23ac90c81468013001c001800d0b66048c08480f900ba25a4321800901f5003600280030212001c03680f9000203cc0a487590272044c928800f0cde1f3c0158e47027d001e002806d001a04f400380f303a245dc07c4007802e001c002806d0036003c02d917a801b003400b800700060014036801d001e01742c7401d801a006e06c8016801b0034001800500da006c007801d004623849d6885c804701140398066803b2074413807b1019006e036917b00e601140168826802f00340038003000a01b400b801b003a008c02288528047146c0a5802310961cf416c808880470004022884d00d24daa00ec001117a2174470864908e21e04477401b8006006c47088d7000222f463188ac80370004002806d001a005c0228028802f04f409f800102920e8c051927b02250036001800500da23cc42c88dd00f604d2003c005001a001c03680ff002e48bc4294017800e005607f80dc801b201400188090272001403680450fe50026032867c800f000405b40038002035c0634001800e006c00b800102b200140018009001a0c1410984a702760492006c001000e05640c68100800f0024003800102b2063401c815d000a0054090801b0062005c00184a7001a32ec3ca400d802e000c00d84a70002001404d80d3000f006c0008159031a00c400b8005001a000c004866f0646118c0b9841101b20c1410984a7013604ac0138d311aa6001c03b81250046091400e812d1e3e3e447c28eeb1f1a00ec04280aa8037005c0008159031a00243378033006a015c00d815d005e048200dc035001a00040ac8169093e005c002933d0082006c029800300fa011c0c68009007203ac231822701b21d4c00e812c806b005c000800502b205a424f8047040606340048101138216b406484308067005c060805700fd006e002801704062a741e78d9f0242030402b4017800200240ac818d009900060068009000203d4077852f002e05ec0384017801a0004077852f000a05f2000c0010006065a000c017000227040948033002e118c20889c1000204a4004804d001a000c24380570f2a129c07480071c5e03547898fb30e863d2a00bc009064e00d400080390992003400b801b000e03547d94035800a0d7200dc001007213240048327004a06bc0cc80d5020a00f483c401780120c9c01c80250002003400d8053035e00f40cc40018002048400480170cde01fc017c191005e00141018408805f000c50384a6800301fc00480010a2e00e40638e19000601bc08880090cde036431c80430102089a00bc02b00110036004800d009e03bc026400d80060034250804b0945003607781408007002430d818d000601340a040038c3605a424d8005031a02a40c08009001a132400b802f013600c400d80530332025c01e814f01aa06bc096895b00a2046c001402f8c3606340268008802f186c00b8009031a27040a78058802f186c0b4929f0936057c76a400d8c3606340548035002e01240068129005d012630d8039031a2702006c6250c3600d4006857f031a02a46ec80c4806b186c31480090cde068401a816a802f186c0b48039093602a40c681810012014c01889c1009a04a404b818f135e05fa001cfd11ce2000c7e94009802e002407a804909d202ca004c0170cd6002401c80f502ca037a004c049002e00e407a866b00de270400480550152027c0d281550ade03c202ac01701ea00e402f8049000a01d401b80530cd601bc02a895b0afa058411381cd010e025c0cc922d033d01d600b8035034d017e00b803901ea023c1d640558c4e39d43ab4049802e00e407a808f02e617840d440318b0202ca00dc4c901aa) (ReplayFast.packedGroup 1 0xa002403680110016001c01c8003001a000400988e111b62074527800e8003001c22d80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38262 : (runProg 6 (evenMask 217) (s38262,get4 s38262 0) p38262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s38262 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4746 u12 12) u76 76),Z7627,(R u1 Z4 1)⟩,⟨(R Z942 u20 20),Z5312,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R Z5686 u100 100),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z268,(R (R Z4832 u12 12) u76 76),(R Z7840 u116 116),Z268⟩,⟨(R u7 Z1139 7),(R Z5404 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z6817,Z3255,Z3255⟩⟩,⟨⟨Z460,(R Z4933 u117 117),Z460,Z460⟩,⟨(R Z1336 u94 94),(R Z5486 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2425,(R Z5869 u117 117),Z2425,Z2425⟩,⟨Z3635,(R Z6992 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R Z5215 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5590 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),Z6184,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4362 u91 91),(R Z7290 u116 116),(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4780 u12 12) u76 76) u117 117),Z7708,(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z5342,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1954 104),(R (R Z5702 u100 100) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2959 121),(R Z6646 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4849 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z5423 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u110 110),Z5817,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3352,Z6853,Z3352,Z3352⟩⟩,⟨⟨(R u43 Z509 43),(R Z4964 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5503 u91 91) u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z5994,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3800,Z7083,Z3800,Z3800⟩⟩,⟨⟨Z800,(R Z5247 u100 100),Z800,Z800⟩,⟨Z1726,Z5625,Z1726,Z1726⟩,⟨Z2735,(R Z6312 u28 28),Z2735,Z2735⟩,⟨(R Z4494 u100 100),Z7464,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4797 u12 12) u76 76),(R Z7763 u28 28),(R u65 Z63 65)⟩,⟨Z1060,(R Z5361 u100 100),Z1060,Z1060⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5728 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6738 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4877 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),(R Z5441 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2247 43),(R Z5833 u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3412,Z6880,Z3412,Z3412⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5010,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1566,(R Z5524 u100 100),Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z6048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7154,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z5267,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5644,Z1763,Z1763⟩,⟨Z2829,Z6404,Z2829,Z2829⟩,⟨Z4586,Z7515,Z4586,Z4586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4814 u12 12) u76 76) u100 100),Z7793,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u104 Z2076 104),(R Z5748 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6786,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4893 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1268 121),(R (R Z5460 u91 91) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5852,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3501,(R Z6899 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨Z1614,(R Z5568 u117 117),Z1614,Z1614⟩,⟨Z2613,Z6118,Z2613,Z2613⟩,⟨Z4211,(R Z7250 u28 28),Z4211,Z4211⟩⟩,⟨⟨Z897,Z5296,Z897,Z897⟩,⟨Z1827,(R Z5661 u100 100),Z1827,Z1827⟩,⟨(R Z2874 u117 117),(R Z6488 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4691,(R Z7588 u28 28),Z4691,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4750 u12 12) u76 76),(R Z7641 u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z950 84),(R Z5319 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5690 u100 100),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),Z6588,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R (R Z4836 u12 12) u76 76),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5408 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨(R Z3259 u128 128),(R Z6827 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z473,(R Z4937 u91 91),Z473,Z473⟩,⟨(R Z1340 u94 94),(R Z5491 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2437,Z5956,Z2437,Z2437⟩,⟨Z3645,Z7002,Z3645,Z3645⟩⟩,⟨⟨Z774,(R Z5220 u91 91),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5595 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z6200,Z2669,Z2669⟩,⟨Z4399,Z7416,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4784 u12 12) u76 76) u91 91),(R (R Z7739 u28 28) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5347,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1962 104),(R Z5706 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2963 121),(R Z6668 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4854 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,(R (R Z5427 u91 91) u117 117),Z1198,Z1198⟩,⟨(R Z2188 u110 110),Z5821,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4985,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R Z5507 u91 91),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2487,Z6004,Z2487,Z2487⟩,⟨Z3854,Z7107,Z3854,Z3854⟩⟩,⟨⟨(R Z807 u76 76),(R Z5252 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1736,Z5630,Z1736,Z1736⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6328,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4514,(R Z7472 u116 116),Z4514,Z4514⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R Z7767 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5366,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5734 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6745,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4881 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,(R (R Z5447 u91 91) u100 100),Z1223,Z1223⟩,⟨Z2254,Z5837,Z2254,Z2254⟩,⟨Z3425,Z6886,Z3425,Z3425⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5017 u117 117),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1583,(R Z5530 u100 100),Z1583,Z1583⟩,⟨Z2576,Z6060,Z2576,Z2576⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7168 u116 116),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z856 65),Z5272,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5648 u117 117),Z1771,Z1771⟩,⟨Z2839,Z6416,Z2839,Z2839⟩,⟨Z4643,(R Z7527 u28 28),Z4643,Z4643⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4819 u12 12) u76 76),Z7800,(R Z163 u12 12)⟩,⟨Z1115,Z5392,Z1115,Z1115⟩,⟨(R u104 Z2080 104),Z5761,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6792,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4897 u12 12) u76 76),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5465 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2321 u13 13) u61 61) u173 173),Z5856,(R (R (R Z2321 u13 13) u61 61) u173 173),(R (R (R Z2321 u13 13) u61 61) u173 173)⟩,⟨Z3517,Z6939,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z5197,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5575,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,(R Z6130 u28 28),Z2626,Z2626⟩,⟨(R Z4239 u117 117),(R Z7256 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u84 Z903 84),Z5300,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z5666 u100 100),Z1834,Z1834⟩,⟨Z2878,Z6504,Z2878,Z2878⟩,⟨(R Z4714 u117 117),(R Z7593 u28 28),(R Z4714 u117 117),(R Z4714 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4771 u12 12) u76 76),Z7656,(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R (R Z5323 u91 91) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R (R Z5694 u100 100) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6602,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R (R (R Z4841 u12 12) u76 76) u100 100),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5413 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5781,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z485,Z4945,Z485,Z485⟩,⟨Z1358,(R (R Z5495 u91 91) u117 117),Z1358,Z1358⟩,⟨(R Z2449 u107 107),Z5964,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3663,(R Z7020 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z782,Z5233,Z782,Z782⟩,⟨(R u65 Z1703 65),Z5600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6212,Z2677,Z2677⟩,⟨Z4447,(R Z7442 u116 116),Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4788 u12 12) u76 76),(R Z7745 u28 28),(R u1 Z38 1)⟩,⟨Z1025,(R Z5352 u100 100),Z1025,Z1025⟩,⟨(R Z1975 u110 110),Z5711,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4861 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5432 u91 91),Z1206,Z1206⟩,⟨(R u43 Z2202 43),Z5825,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3376,Z6863,Z3376,Z3376⟩⟩,⟨⟨(R u77 Z628 77),(R Z4992 u100 100),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u77 Z1490 77),Z5513,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2507,Z6020,Z2507,Z2507⟩,⟨(R (R Z3973 u12 12) u76 76),Z7127,(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨Z811,(R Z5256 u100 100),Z811,Z811⟩,⟨Z1755,Z5635,Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6356,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4543,(R Z7484 u116 116),Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4806 u12 12) u76 76) u91 91),(R Z7774 u116 116),(R u65 Z71 65)⟩,⟨Z1079,Z5371,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5738,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6758,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R (R Z5451 u91 91) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2280,(R Z5843 u117 117),Z2280,Z2280⟩,⟨Z3470,Z6890,Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5038 u117 117),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1595,(R Z5547 u117 117),Z1595,Z1595⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6074,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4043 u12 12) u76 76),(R Z7217 u28 28),(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨Z882,Z5285,Z882,Z882⟩,⟨(R Z1814 u100 100),Z5652,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2857,(R Z6444 u116 116),Z2857,Z2857⟩,⟨(R Z4658 u117 117),Z7543,(R Z4658 u117 117),(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4823 u12 12) u76 76),(R Z7817 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u94 94),Z5396,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5765,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3197 126),Z6803,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4901 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5469 u91 91) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),Z5860,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3545,(R Z6957 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z736 71),Z5202,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5579,Z1649,Z1649⟩,⟨Z2655,Z6138,Z2655,Z2655⟩,⟨Z4274,(R Z7263 u116 116),Z4274,Z4274⟩⟩,⟨⟨Z907,Z5304,Z907,Z907⟩,⟨Z1874,(R Z5670 u100 100),Z1874,Z1874⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6528 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4735 u12 12) u76 76),Z7598,(R (R Z4735 u12 12) u76 76),(R (R Z4735 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4776 u12 12) u76 76),(R Z7671 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),Z5332,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5698 u100 100) u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z6628,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5418 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5785 u117 117),Z2164,Z2164⟩,⟨Z3324,(R Z6844 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z489 u76 76),(R Z4955 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5499 u91 91) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2453 u107 107),Z5980,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3750,(R Z7051 u116 116),Z3750,Z3750⟩⟩,⟨⟨Z788,Z5239,Z788,Z788⟩,⟨Z1713,Z5612,Z1713,Z1713⟩,⟨(R Z2688 u20 20),Z6296,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4470 u100 100),(R (R Z7451 u28 28) u116 116),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4793 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z1044,(R Z5357 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6724,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4865 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R Z5437 u91 91),Z1212,Z1212⟩,⟨Z2242,Z5829,Z2242,Z2242⟩,⟨Z3385,Z6868,Z3385,Z3385⟩⟩,⟨⟨(R u77 Z635 77),(R Z5000 u100 100),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1557,Z5519,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6032,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7138,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z5640,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6376,Z2825,Z2825⟩,⟨Z4562,(R Z7502 u28 28),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4810 u12 12) u76 76) u91 91),Z7781,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2064 104),Z5742,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6779,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4889 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R Z5456 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5848 u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3489,Z6894,Z3489,Z3489⟩⟩,⟨⟨(R u77 Z680 77),Z5045,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1603,Z5561,Z1603,Z1603⟩,⟨(R Z2608 u116 116),(R Z6096 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4098,Z7244,Z4098,Z4098⟩⟩,⟨⟨(R Z888 u20 20),Z5290,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1820,(R Z5657 u100 100),Z1820,Z1820⟩,⟨Z2868,Z6460,Z2868,Z2868⟩,⟨(R Z4679 u117 117),(R Z7564 u116 116),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4827 u12 12) u76 76),(R Z7830 u116 116),Z247⟩,⟨Z1129,Z5400,Z1129,Z1129⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5769,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4926,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1316,(R Z5481 u91 91),Z1316,Z1316⟩,⟨(R u43 Z2407 43),(R Z5864 u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3550,(R Z6980 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5210 u91 91) u100 100),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5584,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),Z6166,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4319 u91 91),Z7275,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩,⟨⟨Z915,(R Z5308 u117 117),Z915,Z915⟩,⟨Z1888,(R Z5682 u100 100),Z1888,Z1888⟩,⟨(R u104 Z2914 104),(R Z6544 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4740 u12 12) u76 76),Z7612,(R (R Z4740 u12 12) u76 76),(R (R Z4740 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7630 u116 116),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5315 u91 91) u100 100),Z943,Z943⟩,⟨Z1902,(R Z5687 u100 100),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z269,(R (R Z4833 u12 12) u76 76),(R Z7849 u116 116),Z269⟩,⟨(R u7 Z1141 7),Z5405,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z6818,Z3256,Z3256⟩⟩,⟨⟨(R Z461 u12 12),Z4934,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1337 u94 94),(R Z5487 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2429,(R Z5870 u117 117),Z2429,Z2429⟩,⟨Z3641,(R Z6994 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z758,(R Z5216 u91 91),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5591 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6188,Z2665,Z2665⟩,⟨(R Z4367 u91 91),Z7404,(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4781 u12 12) u76 76),(R Z7716 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z5344,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1956,(R (R Z5703 u100 100) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2960 121),(R Z6648 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4851 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R Z5424 u91 91),Z1182,Z1182⟩,⟨(R Z2185 u110 110),Z5818,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,(R Z6854 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u43 Z512 43),Z4973,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1447,(R (R Z5504 u91 91) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z5996,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z3823,Z7084,Z3823,Z3823⟩⟩,⟨⟨Z804,(R Z5248 u100 100),Z804,Z804⟩,⟨Z1729,Z5627,Z1729,Z1729⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6316,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4498 u100 100) u117 117),Z7465,(R (R Z4498 u100 100) u117 117),(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4798 u12 12) u76 76),(R (R Z7764 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),(R Z5362 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5729,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3031 57),Z6739,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4878 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R (R Z5443 u91 91) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2248 43),(R Z5834 u117 117),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3413,(R Z6881 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5011,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1577,(R Z5525 u100 100),Z1577,Z1577⟩,⟨(R Z2556 u117 117),Z6050,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4018 u12 12) u76 76),Z7155,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z851 65),Z5269,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),Z5645,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2830,Z6408,Z2830,Z2830⟩,⟨Z4638,Z7518,Z4638,Z4638⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4815 u12 12) u76 76),(R Z7794 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5749 u117 117),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6787,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5461 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z5853 u117 117),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z5053 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5572,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,Z6120,Z2619,Z2619⟩,⟨Z4221,(R Z7253 u28 28),Z4221,Z4221⟩⟩,⟨⟨Z899,Z5297,Z899,Z899⟩,⟨Z1828,(R Z5662 u100 100),Z1828,Z1828⟩,⟨(R Z2875 u117 117),Z6492,(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨(R Z4694 u117 117),(R Z7589 u28 28),(R Z4694 u117 117),(R Z4694 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4768 u12 12) u76 76),(R Z7648 u28 28),(R u1 Z13 1)⟩,⟨Z956,(R Z5320 u91 91),Z956,Z956⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5691 u100 100),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6592,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z289,(R (R Z4837 u12 12) u76 76),Z289,Z289⟩,⟨(R u7 Z1148 7),Z5409,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z5778,Z2145,Z2145⟩,⟨(R Z3260 u128 128),Z6832,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z476,(R Z4940 u100 100),Z476,Z476⟩,⟨Z1352,(R Z5492 u91 91),Z1352,Z1352⟩,⟨Z2441,Z5958,Z2441,Z2441⟩,⟨Z3649,Z7006,Z3649,Z3649⟩⟩,⟨⟨Z778,(R Z5221 u91 91),Z778,Z778⟩,⟨(R u65 Z1698 65),(R Z5596 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6204,Z2671,Z2671⟩,⟨(R Z4422 u100 100),Z7427,(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4785 u12 12) u76 76),(R Z7740 u28 28),Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5348 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1963 104),(R Z5707 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2964 121),Z6672,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4857 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1202,(R Z5429 u91 91),Z1202,Z1202⟩,⟨(R u43 Z2194 43),Z5822,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3372,Z6859,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4987 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5508 u91 91),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),Z6008,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3866,Z7112,Z3866,Z3866⟩⟩,⟨⟨Z808,(R Z5253 u100 100),Z808,Z808⟩,⟨Z1743,Z5631,Z1743,Z1743⟩,⟨(R u126 Z2809 126),Z6340,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4530,Z7473,Z4530,Z4530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4802 u12 12) u76 76) u91 91),(R (R Z7768 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5367,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),Z5735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3045 121),(R Z6746 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4882 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,(R (R Z5448 u91 91) u100 100),Z1224,Z1224⟩,⟨Z2256,Z5838,Z2256,Z2256⟩,⟨Z3427,Z6887,Z3427,Z3427⟩⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1588,(R Z5531 u100 100),Z1588,Z1588⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6064 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7170 u116 116),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨Z859,(R Z5273 u117 117),Z859,Z859⟩,⟨(R u43 Z1773 43),(R Z5649 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2840,Z6424,Z2840,Z2840⟩,⟨Z4646,(R (R Z7529 u28 28) u116 116),Z4646,Z4646⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4820 u12 12) u76 76),(R Z7801 u116 116),(R Z164 u20 20)⟩,⟨Z1118,(R Z5393 u117 117),Z1118,Z1118⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5762,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6794,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z5466 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u77 Z2334 77),(R Z5857 u117 117),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3519,(R Z6944 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z5198,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5576,Z1637,Z1637⟩,⟨Z2632,(R Z6132 u28 28),Z2632,Z2632⟩,⟨Z4246,Z7258,Z4246,Z4246⟩⟩,⟨⟨(R u84 Z904 84),Z5301,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,(R Z5667 u100 100),Z1838,Z1838⟩,⟨Z2885,Z6508,Z2885,Z2885⟩,⟨(R Z4718 u117 117),(R Z7594 u28 28),(R Z4718 u117 117),(R Z4718 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4772 u12 12) u76 76) u100 100),Z7657,(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R Z5325 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R Z5695 u100 100),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6604,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R (R Z4842 u12 12) u76 76) u100 100),Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z5414 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2160 u58 58) u170 170),Z5782,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨Z1360,(R Z5496 u91 91),Z1360,Z1360⟩,⟨(R Z2450 u107 107),Z5972,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3665,(R Z7034 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R Z783 u12 12),Z5234,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5607,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z6224,Z2678,Z2678⟩,⟨(R Z4453 u117 117),(R Z7444 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4789 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z1027,(R Z5353 u100 100),Z1027,Z1027⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6717,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4862 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R Z5433 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2207 43),Z5826,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3378,Z6865,Z3378,Z3378⟩⟩,⟨⟨(R u77 Z629 77),(R Z4994 u100 100),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1495 u94 94),Z5515,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6024 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7129 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5257 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6360,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4546,(R Z7486 u116 116),Z4546,Z4546⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4807 u12 12) u76 76) u91 91),Z7778,Z88⟩,⟨Z1082,Z5372,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z5739 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4886 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R (R Z5452 u91 91) u100 100),Z1228,Z1228⟩,⟨(R (R Z2289 u100 100) u107 107),Z5844,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3471,(R Z6891 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5040,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),Z5548,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2596,Z6076,Z2596,Z2596⟩,⟨(R (R Z4046 u12 12) u76 76),Z7231,(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨Z883,Z5287,Z883,Z883⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5653 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2858,Z6448,Z2858,Z2858⟩,⟨Z4666,Z7549,Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4824 u12 12) u76 76),Z7822,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5397,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z5766,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z6804 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4902 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5470 u91 91),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z5861,Z2401,Z2401⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),Z5203,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5580,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2657,Z6142,Z2657,Z2657⟩,⟨Z4290,Z7265,Z4290,Z4290⟩⟩,⟨⟨Z908,Z5305,Z908,Z908⟩,⟨Z1879,(R Z5671 u100 100),Z1879,Z1879⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6532,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R (R Z4736 u12 12) u76 76) u91 91),Z7601,(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4777 u12 12) u76 76),(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5334,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5699 u100 100),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z6632,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z5419 u91 91) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5786,Z2166,Z2166⟩,⟨Z3325,(R (R Z6846 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z490 u76 76),(R Z4956 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1433,(R Z5500 u91 91),Z1433,Z1433⟩,⟨Z2454,Z5984,Z2454,Z2454⟩,⟨Z3756,(R Z7072 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z794,(R Z5243 u117 117),Z794,Z794⟩,⟨Z1715,(R Z5613 u117 117),Z1715,Z1715⟩,⟨(R Z2689 u20 20),Z6300,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4473 u100 100),Z7454,(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4794 u12 12) u76 76),(R Z7753 u28 28),(R u1 Z43 1)⟩,⟨Z1046,(R Z5358 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6725,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4866 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R Z5438 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2243 43),Z5830,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3386,Z6870,Z3386,Z3386⟩⟩,⟨⟨(R u77 Z637 77),Z5006,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1558,Z5520,Z1558,Z1558⟩,⟨(R u121 Z2541 121),Z6034,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7143 u116 116),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R u65 Z843 65),Z5263,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z5641,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,Z6380,Z2826,Z2826⟩,⟨Z4566,Z7505,Z4566,Z4566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4811 u12 12) u76 76) u91 91),Z7783,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),Z5745,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6781,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5457 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5849 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3491,Z6895,Z3491,Z3491⟩⟩,⟨⟨(R u77 Z683 77),Z5046,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R Z1604 u91 91),(R Z5562 u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2610 u116 116),Z6100,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4106 u117 117),(R Z7246 u116 116),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u84 Z891 84),Z5291,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z5658 u100 100),Z1821,Z1821⟩,⟨Z2869,Z6468,Z2869,Z2869⟩,⟨Z4682,(R Z7568 u28 28),Z4682,Z4682⟩⟩⟩,⟨⟨⟨Z263,(R (R Z4828 u12 12) u76 76),Z7831,Z263⟩,⟨(R u7 Z1132 7),Z5401,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z5770 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6811,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4927,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1317,(R Z5483 u91 91),Z1317,Z1317⟩,⟨Z2411,Z5866,Z2411,Z2411⟩,⟨Z3606,Z6985,Z3606,Z3606⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5211 u91 91),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1659,Z5586,Z1659,Z1659⟩,⟨(R Z2661 u116 116),Z6168,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4322 u91 91) u100 100),(R Z7276 u116 116),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨Z917,(R Z5309 u117 117),Z917,Z917⟩,⟨Z1893,(R (R Z5683 u100 100) u117 117),Z1893,Z1893⟩,⟨(R u104 Z2920 104),(R Z6548 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4741 u12 12) u76 76),Z7615,(R (R Z4741 u12 12) u76 76),(R (R Z4741 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4748 u12 12) u76 76),Z7636,(R u1 Z6 1)⟩,⟨(R u84 Z944 84),(R Z5316 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1908,(R Z5688 u100 100),Z1908,Z1908⟩,⟨(R u57 Z2945 57),Z6576,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R (R Z4834 u12 12) u76 76) u117 117),Z7850,Z270⟩,⟨(R u7 Z1143 7),Z5406,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z5775 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3257,Z6822,Z3257,Z3257⟩⟩,⟨⟨(R Z462 u12 12),Z4935,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1338,(R Z5489 u91 91),Z1338,Z1338⟩,⟨Z2430,(R Z5871 u117 117),Z2430,Z2430⟩,⟨Z3642,(R Z6997 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z772,(R Z5217 u91 91),Z772,Z772⟩,⟨(R u65 Z1692 65),(R Z5592 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6192,Z2667,Z2667⟩,⟨Z4371,(R Z7409 u116 116),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4782 u12 12) u76 76),(R Z7734 u28 28),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5345,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,(R (R Z5704 u100 100) u117 117),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6652,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4852 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1186,(R Z5425 u91 91),Z1186,Z1186⟩,⟨Z2186,(R Z5819 u117 117),Z2186,Z2186⟩,⟨Z3355,Z6855,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u12 12),(R Z4975 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5505 u91 91) u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6000,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3824,Z7089,Z3824,Z3824⟩⟩,⟨⟨(R Z805 u76 76),(R Z5250 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,(R Z5628 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6322,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4502 u100 100),(R Z7466 u116 116),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4799 u12 12) u76 76) u91 91),(R Z7765 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5363,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5730,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6741,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1221 84),(R (R Z5444 u91 91) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2250 43),Z5835,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3415,(R Z6883 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5015,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1581,(R Z5526 u100 100),Z1581,Z1581⟩,⟨Z2560,Z6052,Z2560,Z2560⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7156 u116 116),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z853 65),Z5270,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨Z2836,(R Z6410 u28 28),Z2836,Z2836⟩,⟨Z4639,(R Z7520 u116 116),Z4639,Z4639⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4816 u12 12) u76 76),(R Z7796 u116 116),Z141⟩,⟨Z1109,Z5390,Z1109,Z1109⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5751,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R Z3120 u128 128),Z6790,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4895 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1271 121),(R Z5462 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z5854,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5573 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z6124,Z2620,Z2620⟩,⟨Z4222,(R Z7254 u28 28),Z4222,Z4222⟩⟩,⟨⟨(R u84 Z901 84),Z5298,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,(R Z5664 u100 100),Z1832,Z1832⟩,⟨Z2876,(R Z6496 u28 28),Z2876,Z2876⟩,⟨Z4702,(R Z7590 u28 28),Z4702,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4769 u12 12) u76 76) u91 91),(R (R Z7650 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z5321 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5692 u100 100),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6596 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R (R Z4838 u12 12) u76 76) u100 100),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5410,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z5779 u117 117),Z2151,Z2151⟩,⟨(R Z3261 u128 128),Z6835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z483,Z4941,Z483,Z483⟩,⟨Z1353,(R Z5493 u91 91),Z1353,Z1353⟩,⟨Z2443,Z5960,Z2443,Z2443⟩,⟨Z3651,Z7009,Z3651,Z3651⟩⟩,⟨⟨(R Z779 u12 12),Z5227,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5597 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,Z6206,Z2672,Z2672⟩,⟨Z4427,(R Z7432 u116 116),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4786 u12 12) u76 76),(R Z7741 u28 28),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5349,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1966 104),Z5709,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4858 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5430 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2196 43),Z5823,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3373,Z6860,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4989,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u77 Z1485 77),(R Z5509 u100 100),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u104 Z2498 104),Z6014,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3868,Z7122,Z3868,Z3868⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5254 u100 100) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,Z5632,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R Z6344 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4531,(R Z7477 u116 116),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4803 u12 12) u76 76) u91 91),Z7772,(R u65 Z69 65)⟩,⟨Z1076,Z5368,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4883 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),(R (R Z5449 u91 91) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,(R Z5839 u117 117),Z2259,Z2259⟩,⟨Z3428,Z6888,Z3428,Z3428⟩⟩,⟨⟨Z663,Z5020,Z663,Z663⟩,⟨Z1589,Z5544,Z1589,Z1589⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6066,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4038 u12 12) u76 76),Z7195,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨Z864,Z5275,Z864,Z864⟩,⟨Z1788,Z5650,Z1788,Z1788⟩,⟨Z2848,Z6428,Z2848,Z2848⟩,⟨Z4650,(R Z7530 u28 28),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4821 u12 12) u76 76),(R Z7813 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1121,Z5394,Z1121,Z1121⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5763,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5467 u91 91),Z1288,Z1288⟩,⟨(R u77 Z2336 77),(R Z5858 u117 117),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3521,Z6952,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z5200,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5577 u117 117),Z1638,Z1638⟩,⟨(R Z2634 u179 179),Z6134,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z4249,Z7261,Z4249,Z4249⟩⟩,⟨⟨(R u84 Z905 84),Z5302,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1840 u40 40) u164 164),(R (R Z5668 u100 100) u117 117),(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6512,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4722,(R (R Z7595 u28 28) u116 116),Z4722,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4773 u12 12) u76 76),Z7659,(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R Z5326 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5696 u100 100),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),Z6614,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1165 71),Z5415,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5783 u117 117),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3321,(R Z6841 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z487 u76 76),(R Z4948 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5497 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2451,Z5976,Z2451,Z2451⟩,⟨Z3670,Z7046,Z3670,Z3670⟩⟩,⟨⟨(R Z784 u12 12),(R Z5235 u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1706,Z5609,Z1706,Z1706⟩,⟨Z2680,(R Z6228 u116 116),Z2680,Z2680⟩,⟨Z4462,(R Z7446 u28 28),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4791 u12 12) u76 76),(R Z7750 u28 28),(R u1 Z40 1)⟩,⟨Z1032,(R Z5355 u100 100),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5713 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4863 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R Z5435 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2209 43),Z5827,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3382,Z6866,Z3382,Z3382⟩⟩,⟨⟨(R u77 Z631 77),(R Z4996 u100 100),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3987 u12 12) u76 76),(R Z7130 u28 28),(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z817 1),Z5258,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5637,Z1757,Z1757⟩,⟨(R u126 Z2818 126),(R Z6364 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4550,(R Z7488 u116 116),Z4550,Z4550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4808 u12 12) u76 76) u91 91),Z7779,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z5374,Z1088,Z1088⟩,⟨(R u104 Z2058 104),Z5740,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3079,Z6761,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4887 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R (R Z5453 u91 91) u100 100),Z1232,Z1232⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5846,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3472,Z6892,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5042,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u91 91),Z5549,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2605,Z6080,Z2605,Z2605⟩,⟨(R Z4062 u91 91),Z7234,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5288 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5655 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2859,Z6452,Z2859,Z2859⟩,⟨Z4669,(R Z7550 u116 116),Z4669,Z4669⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4825 u12 12) u76 76),Z7827,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z5398,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z5767,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6805,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4903 u12 12) u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5471 u91 91),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2402 43),Z5862,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3547,Z6975,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z5204 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5582 u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨(R Z4298 u117 117),(R Z7270 u116 116),(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨Z909,Z5306,Z909,Z909⟩,⟨Z1883,(R Z5680 u100 100),Z1883,Z1883⟩,⟨(R u104 Z2907 104),(R Z6536 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4738 u12 12) u76 76),(R Z7603 u116 116),(R (R Z4738 u12 12) u76 76),(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4778 u12 12) u76 76),Z7701,(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5336 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1951 104),(R Z5700 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2957 121),Z6638,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5420 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z5787,Z2171,Z2171⟩,⟨Z3326,(R Z6847 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z491,(R Z4960 u91 91),Z491,Z491⟩,⟨(R u84 Z1435 84),(R Z5501 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2461,Z5988,Z2461,Z2461⟩,⟨Z3795,Z7078,Z3795,Z3795⟩⟩,⟨⟨Z798,Z5244,Z798,Z798⟩,⟨Z1723,Z5615,Z1723,Z1723⟩,⟨(R Z2690 u20 20),Z6304,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4474 u100 100),(R Z7459 u116 116),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z7755 u28 28),(R u1 Z44 1)⟩,⟨Z1051,(R (R Z5359 u100 100) u117 117),Z1051,Z1051⟩,⟨(R u7 Z1996 7),Z5725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z6729 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4867 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1215 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2244 43),Z5831,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩,⟨⟨(R u77 Z641 77),Z5007,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1559,(R Z5521 u100 100),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6036,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4005 u12 12) u76 76),Z7145,(R (R Z4005 u12 12) u76 76),(R (R Z4005 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5264 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),Z5642,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2827,Z6392,Z2827,Z2827⟩,⟨(R Z4574 u117 117),Z7508,(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4812 u12 12) u76 76) u91 91),Z7791,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5378 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),Z5746,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6782,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4891 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R Z5458 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5850,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z5047 u117 117),Z689,Z689⟩,⟨(R Z1605 u91 91),Z5563,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2611,Z6104,Z2611,Z2611⟩,⟨Z4114,(R Z7248 u28 28),Z4114,Z4114⟩⟩,⟨⟨(R u84 Z892 84),(R Z5294 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R (R Z5659 u100 100) u117 117),Z1822,Z1822⟩,⟨(R Z2872 u117 117),Z6472,(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z4683,(R Z7578 u28 28),Z4683,Z4683⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4830 u12 12) u76 76),(R Z7832 u116 116),Z265⟩,⟨(R u7 Z1135 7),Z5402,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6815,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨Z1322,(R (R Z5484 u91 91) u117 117),Z1322,Z1322⟩,⟨(R u43 Z2413 43),Z5867,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z5212 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5587 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),Z6176,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4338 u91 91),(R Z7281 u116 116),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨(R Z938 u20 20),Z5310,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5684 u100 100),Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6556 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4743 u12 12) u76 76),(R Z7616 u116 116),(R (R Z4743 u12 12) u76 76),(R (R Z4743 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4749 u12 12) u76 76),Z7639,(R u1 Z7 1)⟩,⟨(R u84 Z947 84),(R Z5317 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1919 u69 69),(R (R Z5689 u100 100) u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R (R Z4835 u12 12) u76 76),(R Z7852 u116 116),Z287⟩,⟨(R u7 Z1145 7),Z5407,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨(R Z3258 u128 128),Z6825,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z472,Z4936,Z472,Z472⟩,⟨(R Z1339 u94 94),(R (R Z5490 u91 91) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2435,Z5872,Z2435,Z2435⟩,⟨Z3644,(R (R Z6999 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z773,(R (R Z5218 u91 91) u117 117),Z773,Z773⟩,⟨(R u65 Z1694 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R Z6196 u28 28),Z2668,Z2668⟩,⟨Z4379,(R Z7413 u28 28),Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4783 u12 12) u76 76),(R Z7737 u28 28),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5346,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1960,(R Z5705 u100 100),Z1960,Z1960⟩,⟨(R u121 Z2962 121),Z6664,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4853 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1197,(R Z5426 u91 91),Z1197,Z1197⟩,⟨(R Z2187 u110 110),Z5820,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4981,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z5506 u91 91),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2485 104),Z6002,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3825,(R Z7097 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R Z806 u76 76),(R Z5251 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z5629,Z1735,Z1735⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6324,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4506 u100 100),Z7468,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z7766 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5365,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5731,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3033 57),Z6744,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R Z4880 u12 12) u76 76),Z334,Z334⟩,⟨Z1222,(R (R Z5446 u91 91) u100 100),Z1222,Z1222⟩,⟨Z2253,Z5836,Z2253,Z2253⟩,⟨Z3422,Z6884,Z3422,Z3422⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5016,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1582,(R Z5527 u100 100),Z1582,Z1582⟩,⟨Z2563,Z6056,Z2563,Z2563⟩,⟨(R (R Z4026 u12 12) u76 76),Z7159,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z854 65),Z5271,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1767 43),(R Z5647 u117 117),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2838,(R Z6412 u28 28),Z2838,Z2838⟩,⟨Z4641,(R Z7525 u28 28),Z4641,Z4641⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4818 u12 12) u76 76),Z7799,(R (R Z162 u12 12) u20 20)⟩,⟨Z1114,Z5391,Z1114,Z1114⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5752,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R Z3121 u116 116),(R Z6791 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4896 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1279 121),(R Z5463 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z5855,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3506,Z6910,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z5196 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5574,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2623,Z6128,Z2623,Z2623⟩,⟨Z4231,(R (R Z7255 u28 28) u116 116),Z4231,Z4231⟩⟩,⟨⟨(R u84 Z902 84),(R Z5299 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R Z5665 u100 100),Z1833,Z1833⟩,⟨(R Z2877 u117 117),Z6500,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R Z4710 u117 117),(R Z7591 u28 28),(R Z4710 u117 117),(R Z4710 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4770 u12 12) u76 76),Z7652,(R u1 Z15 1)⟩,⟨(R u84 Z997 84),(R Z5322 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5693 u100 100),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),Z6600,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R (R Z4839 u12 12) u76 76) u100 100),Z291,Z291⟩,⟨(R u71 Z1158 71),(R Z5412 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5780,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3317,(R Z6837 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z484,Z4942,Z484,Z484⟩,⟨Z1355,(R Z5494 u91 91),Z1355,Z1355⟩,⟨(R Z2448 u107 107),Z5962,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3661,(R Z7014 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z780 u12 12),(R Z5231 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5598,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,Z6208,Z2674,Z2674⟩,⟨Z4438,Z7437,Z4438,Z4438⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z7744 u28 28),(R u1 Z37 1)⟩,⟨Z1023,Z5350,Z1023,Z1023⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4860 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u20 20),(R (R Z5431 u91 91) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2198 43),(R Z5824 u117 117),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3375,(R Z6861 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z626 77),(R Z4991 u100 100),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u77 Z1487 77),Z5511,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6016,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7126 u116 116),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5255 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,(R Z5634 u117 117),Z1746,Z1746⟩,⟨(R u126 Z2813 126),Z6348,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4539 u117 117),Z7483,(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4805 u12 12) u76 76) u91 91),Z7773,(R u65 Z70 65)⟩,⟨Z1077,(R Z5369 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z6757,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4884 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2268 u12 12),Z5841,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3469,Z6889,Z3469,Z3469⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5036,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1594,Z5545,Z1594,Z1594⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6068,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7200 u116 116),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨Z869,Z5276,Z869,Z869⟩,⟨(R (R Z1813 u100 100) u107 107),Z5651,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2856,Z6440,Z2856,Z2856⟩,⟨Z4654,Z7539,Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z7815 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1123 u94 94),Z5395,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z5764 u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6799,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1296,(R Z5468 u91 91),Z1296,Z1296⟩,⟨(R u77 Z2339 77),(R Z5859 u117 117),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3524,Z6955,Z3524,Z3524⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5201,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1640,Z5578,Z1640,Z1640⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,⟨(R Z4266 u100 100),Z7262,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u84 Z906 84),(R Z5303 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z5669 u100 100),Z1871,Z1871⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6524,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R (R Z4734 u12 12) u76 76),(R Z7596 u28 28),(R (R Z4734 u12 12) u76 76),(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4774 u12 12) u76 76),Z7663,(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R Z5328 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5697 u100 100),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),Z6620,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1167 71),Z5417,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5784 u117 117),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3322,(R Z6842 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4954 u91 91) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5498 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2452 u107 107),Z5978,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3727,Z7050,Z3727,Z3727⟩⟩,⟨⟨Z787,Z5237,Z787,Z787⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨Z2683,Z6232,Z2683,Z2683⟩,⟨Z4467,(R Z7449 u28 28),Z4467,Z4467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4792 u12 12) u76 76),(R Z7751 u28 28),(R u1 Z41 1)⟩,⟨Z1038,(R Z5356 u100 100),Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z5714,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6720,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z5436 u91 91),Z1210,Z1210⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z5828 u117 117),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3384,(R Z6867 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u77 Z632 77),(R (R Z4998 u100 100) u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1554,(R Z5517 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R Z7135 u28 28) u116 116),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R u1 Z823 1),Z5260,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5639 u117 117),Z1758,Z1758⟩,⟨(R Z2821 u117 117),Z6368,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4551,(R Z7491 u28 28),Z4551,Z4551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R Z7780 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5375,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),Z5741,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6762 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4888 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5454 u91 91),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5847 u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3473,Z6893,Z3473,Z3473⟩⟩,⟨⟨(R u77 Z679 77),(R Z5043 u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1602 u91 91),Z5550,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2607 u116 116),Z6092,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4082,Z7241,Z4082,Z4082⟩⟩,⟨⟨(R Z887 u20 20),Z5289,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),(R Z5656 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2860,(R Z6456 u28 28),Z2860,Z2860⟩,⟨(R Z4678 u117 117),Z7561,(R Z4678 u117 117),(R Z4678 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7828 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5399 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2093 57),Z5768,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4921,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5472 u91 91),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2404,(R Z5863 u117 117),Z2404,Z2404⟩,⟨Z3548,Z6978,Z3548,Z3548⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5206,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5583 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,Z6158,Z2659,Z2659⟩,⟨Z4306,Z7274,Z4306,Z4306⟩⟩,⟨⟨Z910,(R Z5307 u117 117),Z910,Z910⟩,⟨Z1885,(R Z5681 u100 100),Z1885,Z1885⟩,⟨Z2908,(R Z6540 u28 28),Z2908,Z2908⟩,⟨(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7610 u116 116),(R (R (R Z4739 u12 12) u76 76) u100 100),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4779 u12 12) u76 76),Z7705,(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5340 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1953 104),(R Z5701 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2958 121),Z6644,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5421 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5788,Z2177,Z2177⟩,⟨Z3351,Z6852,Z3351,Z3351⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4962 u91 91) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1438 84),(R Z5502 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z5992 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3799,(R Z7080 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z799,Z5245,Z799,Z799⟩,⟨Z1724,Z5616,Z1724,Z1724⟩,⟨(R Z2692 u20 20),Z6308,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4490 u100 100),Z7461,(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4796 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1054,(R Z5360 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5727,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4876 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,(R Z5440 u91 91),Z1217,Z1217⟩,⟨(R u43 Z2245 43),(R Z5832 u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3390,(R Z6879 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u77 Z644 77),(R Z5008 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1560,(R Z5522 u100 100),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7150 u116 116),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R Z5643 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2828,Z6400,Z2828,Z2828⟩,⟨Z4582,(R Z7510 u116 116),Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4813 u12 12) u76 76),(R Z7792 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u104 Z2072 104),(R Z5747 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3107,Z6785,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4892 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),(R Z5459 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,⟨Z3500,Z6898,Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5051 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1606,Z5565,Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z6112,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4206 u100 100),(R Z7249 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R u84 Z894 84),Z5295,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1826,(R Z5660 u100 100),Z1826,Z1826⟩,⟨(R Z2873 u117 117),Z6484,(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z4690,Z7587,Z4690,Z4690⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4831 u12 12) u76 76),Z7837,Z267⟩,⟨(R u7 Z1137 7),Z5403,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6816 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨Z1328,(R Z5485 u91 91),Z1328,Z1328⟩,⟨(R u43 Z2418 43),Z5868,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3633,(R Z6990 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),(R Z5214 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5588 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),Z6180,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4350 u91 91),Z7287,(R Z4350 u91 91),(R Z4350 u91 91)⟩⟩,⟨⟨(R Z940 u20 20),Z5311,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R Z5685 u100 100),Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z6560 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4745 u12 12) u76 76),Z7622,(R (R Z4745 u12 12) u76 76),(R (R Z4745 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38262 ok38262)
