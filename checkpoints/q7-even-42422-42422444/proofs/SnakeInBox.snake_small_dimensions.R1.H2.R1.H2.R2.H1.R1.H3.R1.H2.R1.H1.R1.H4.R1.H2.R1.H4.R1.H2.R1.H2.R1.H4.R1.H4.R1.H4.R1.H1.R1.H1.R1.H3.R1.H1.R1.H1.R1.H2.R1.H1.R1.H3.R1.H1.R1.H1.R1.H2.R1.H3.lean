import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25398 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 109962706206764) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 58827831877675) (lf 131954818023510) (lf 58827831877675) (lf 58827831877675)) (node (lf 136904298930389) (lf 675614716265152520) (lf 136904298930389) (lf 136904298930389)) (lf 3178841)) (node (node (lf 663561) (lf 9150503893848021368884) (lf 663561) (lf 663561)) (node (lf 3691405335) (lf 1035953265466703958) (lf 3691405335) (lf 3691405335)) (node (lf 1035953273856082082) (lf 909828289194442764) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 100064886734902)) (node (node (lf 14563942537) (lf 918834386655871030) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 62129856913457) (lf 101166210678822) (lf 62129856913457) (lf 62129856913457)) (lf 981901276328181844)) (node (node (lf 1335331) (lf 15033253946) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 137999850209318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105595) (lf 9150404801462079504412))) (node (node (node (lf 4630585349) (lf 123156845740076) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 126457259835494) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033282596890) (lf 828752500516749320) (lf 50033282596890) (lf 50033282596890)) (lf 810733704162213916)) (node (node (lf 14161207443) (lf 123157382774836) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1080983764853407834) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 7453277320681902964756) (lf 1892455) (lf 1892455)) (lf 13422878778)) (node (node (lf 120407060603027) (lf 9150566945342316298294) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 1130500273425743892) (lf 125907840311491) (lf 125907840311491)) (node (lf 811091) (lf 1071950177185366058) (lf 811091) (lf 811091)) (lf 123159933182042)) (node (node (lf 8338730055520019054755) (lf 1035937878343729216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970472097464460) (lf 1130525564072607792) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974943) (lf 9150503880653881835548))) (node (node (node (lf 1630343) (lf 8412535051706494795828) (lf 1630343) (lf 1630343)) (node (lf 12953460909) (lf 8855464088253328293964) (lf 12953460909) (lf 12953460909)) (node (lf 14832804045) (lf 882806691161735176) (lf 14832804045) (lf 14832804045)) (lf 819749699509993516)) (node (node (lf 10537312389) (lf 100061329965110) (lf 10537312389) (lf 10537312389)) (node (lf 3959840795) (lf 9150666049822886068324) (lf 3959840795) (lf 3959840795)) (node (lf 66527500755045) (lf 8781415875692177211418) (lf 66527500755045) (lf 66527500755045)) (lf 918839886428602432)) (node (node (lf 86322065875085) (lf 109964048203834) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 1130500273828397082) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859763) (lf 118759604682840) (lf 1859763) (lf 1859763)) (lf 1080989264223535204)) (node (node (lf 125906229502117) (lf 9150566950839874437184) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107586579) (lf 138001997496390) (lf 6107586579) (lf 6107586579)) (lf 3326217) (lf 8855464061865049227292))) (node (node (node (lf 918820095354028164) (lf 864790091615698996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 1117015867118256212) (lf 12282388627) (lf 12282388627)) (node (lf 123709890961569) (lf 828747003226963980) (lf 123709890961569) (lf 123709890961569)) (lf 864790093830291508)) (node (node (lf 100615985488019) (lf 9150449851752004452406) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362469408) (lf 1130500272620437512) (lf 4362469408) (lf 4362469408)) (node (lf 15906676941) (lf 8191327234213792120864) (lf 15906676941) (lf 15906676941)) (lf 15034024071)) (node (node (lf 14966579355) (lf 1035940071326974010) (lf 14966579355) (lf 14966579355)) (node (lf 119310502125705) (lf 1130525562998865952) (lf 119310502125705) (lf 119310502125705)) (lf 16712130791) (lf 6715425576528734748700)) (node (node (lf 12416508069) (lf 1026932878649098316) (lf 12416508069) (lf 12416508069)) (node (lf 9003002018649834406084) (lf 1130534363252768862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260711) (lf 1008906383632285740)))) (node (node (node (node (lf 1335429) (lf 7822338316140471222316) (lf 1335429) (lf 1335429)) (node (lf 11544125578) (lf 1035947774485250138) (lf 11544125578) (lf 11544125578)) (node (lf 136904298930377) (lf 7231817306008113594376) (lf 136904298930377) (lf 136904298930377)) (lf 3211615)) (node (node (lf 1204243) (lf 954862084163272756) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1117019159478976598) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731139018789) (lf 1071957875780075532) (lf 57731139018789) (lf 57731139018789)) (lf 918834388870463542)) (node (node (lf 972865490509791368) (lf 8486457137089800208438) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 62129789796400) (lf 8191327237512327004198) (lf 62129789796400) (lf 62129789796400)) (lf 1035944471856726100)) (node (node (lf 3422871587) (lf 1080989262411497530) (lf 3422871587) (lf 3422871587)) (node (lf 981897982089117834) (lf 1130512369530224682) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105589) (lf 1116978477548388380))) (node (node (node (lf 9463472261) (lf 1026915280154820652) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 136352864600170) (lf 130304007577741) (lf 130304007577741)) (node (lf 9224371956933029675210) (lf 7305658325498614562824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 109961632899100)) (node (node (lf 1220629) (lf 1026919678201331764) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 125359358820452) (lf 16711622839) (lf 16711622839)) (node (lf 61029808136231) (lf 828753600967917590) (lf 61029808136231) (lf 61029808136231)) (lf 9328836666)) (node (node (lf 981870491076804746) (lf 1080987068085960758) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 112713432342661) (lf 1130496975025029142) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023669) (lf 999906881764573252) (lf 2023669) (lf 2023669)) (lf 1080983766665396314)) (node (node (lf 55528894341157) (lf 9150503900445091135552) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972619) (lf 1130534360165761072) (lf 14966972619) (lf 14966972619)) (lf 17249018081) (lf 9150539909450900865052))) (node (node (node (lf 1646729) (lf 864790088797077556) (lf 1646729) (lf 1646729)) (node (lf 131954281685164) (lf 9150621000632472748108) (lf 131954281685164) (lf 131954281685164)) (node (lf 6376087639) (lf 101164197412872) (lf 6376087639) (lf 6376087639)) (lf 918828891043889196)) (node (node (lf 14295408773) (lf 100062672142390) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 1621361843598311524) (lf 1071957876719599642) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 123158188318784)) (node (node (lf 121506840682645) (lf 123158187737146) (lf 121506840682645) (lf 121506840682645)) (node (lf 179227241136199) (lf 137999044706330) (lf 179227241136199) (lf 179227241136199)) (node (lf 2007269) (lf 130854232637544) (lf 2007269) (lf 2007269)) (lf 1080990363735162982)) (node (node (lf 1368103) (lf 8486529200181396406336) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 1130534361642156102) (lf 14698569923) (lf 14698569923)) (lf 3162391) (lf 1080949679992946716))) (node (node (node (lf 1302667) (lf 109963243077684) (lf 1302667) (lf 1302667)) (node (lf 3557179428) (lf 1035944469642133588) (lf 3557179428) (lf 3557179428)) (node (lf 1153045214564941984) (lf 6493974566855176880140) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 954862086377865268)) (node (node (lf 12416376981) (lf 981894682144096310) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620096901296) (lf 1103490769484300296) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1957999) (lf 101166076461092) (lf 1957999) (lf 1957999)) (lf 13422911594)) (node (node (lf 158333969637404) (lf 1117009263874179130) (lf 158333969637404) (lf 158333969637404)) (node (lf 972888033719779464) (lf 138001058660388) (lf 972888033719779464) (lf 972888033719779464)) (lf 2039929) (lf 9150395794262824747036)) (node (node (lf 12416508041) (lf 981901280421822548) (lf 12416508041) (lf 12416508041)) (node (lf 9003002018649834291348) (lf 5682227753418909384712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244331) (lf 954857684640153644)))) (node (node (node (node (lf 1204363) (lf 8486421102795223040044) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 126458871218278) (lf 26941055131685) (lf 26941055131685)) (node (lf 1117015867454554312) (lf 8191047997842755108872) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211625)) (node (node (lf 5570207763) (lf 1026919677798563892) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277846) (lf 1026943874973335642) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 57181383196708) (lf 7453178241490100633620) (lf 57181383196708) (lf 57181383196708)) (lf 123157517230134)) (node (node (lf 972878685320413320) (lf 981884780365398070) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 46734412128323) (lf 1130512367516958732) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153054011731837104) (lf 891813892698193962) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1117009265149542484)) (node (node (lf 11476967587) (lf 1117019159478976570) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1130525563669954602) (lf 42336231399437) (lf 42336231399437)) (lf 2007277) (lf 954873082634993692))) (node (node (node (lf 11074117765) (lf 1080958476085968940) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 8855392030659290234956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224371956382669815962) (lf 6494019600652427411464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 981870490002604060)) (node (node (lf 46732801187861) (lf 9150620987438333214772) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515701) (lf 1080990369439416422) (lf 1515701) (lf 1515701)) (node (lf 135805189808295) (lf 1071957876451164182) (lf 135805189808295) (lf 135805189808295)) (lf 125353654517818)) (node (node (lf 18143888236557) (lf 8855464076158700388406) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 1130514567211335702) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 108864000032838) (lf 2007219) (lf 2007219)) (lf 126458870685798)) (node (node (lf 15369281699) (lf 954868681233039424) (lf 15369281699) (lf 15369281699)) (node (lf 16040845519) (lf 16845832272) (lf 16040845519) (lf 16040845519)) (lf 17248821441) (lf 1116978477548617756))) (node (node (node (lf 1663115) (lf 98963160514612) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 1080980466318360660) (lf 3557187619) (lf 3557187619)) (node (lf 123160269373646) (lf 8781541966586139164680) (lf 123160269373646) (lf 123160269373646)) (lf 981879286095626284)) (node (node (lf 7822230220957683957892) (lf 7527136373262611120182) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992669) (lf 1103469878763061256) (lf 12684992669) (lf 12684992669)) (node (lf 58830516477995) (lf 828753601639006240) (lf 58830516477995) (lf 58830516477995)) (lf 105562445267008)) (node (node (lf 8117414157133615939732) (lf 116561655005242) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486189767) (lf 1130493677161185312) (lf 127007486189767) (lf 127007486189767)) (node (lf 991351) (lf 1071978764487688286) (lf 991351) (lf 991351)) (lf 136348770959466)) (node (node (lf 161635054829607) (lf 1035933474525855808) (lf 161635054829607) (lf 161635054829607)) (node (lf 48933972254741) (lf 138003608223824) (lf 48933972254741) (lf 48933972254741)) (lf 3326231) (lf 7084360466799689891884))) (node (node (node (lf 1695903) (lf 109963243241524) (lf 1695903) (lf 1695903)) (node (lf 99517816152213) (lf 1117009263874359380) (lf 99517816152213) (lf 99517816152213)) (node (lf 6913040483) (lf 7453223273088327909388) (lf 6913040483) (lf 6913040483)) (lf 123157383045172)) (node (node (lf 14563942551) (lf 109963377459254) (lf 14563942551) (lf 14563942551)) (node (lf 9445602263833815416992) (lf 134699301863432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960551) (lf 8781415882289246978086) (lf 7449960551) (lf 7449960551)) (lf 954875280517398604)) (node (node (lf 12953329823) (lf 131948912230458) (lf 12953329823) (lf 12953329823)) (node (lf 58829040083011) (lf 1130496976098770982) (lf 58829040083011) (lf 58829040083011)) (lf 8121139288) (lf 7527091322972686172188)) (node (node (lf 12416589961) (lf 116561655185492) (lf 12416589961) (lf 12416589961)) (node (lf 52232641372183) (lf 6493884492663606050824) (lf 52232641372183) (lf 52232641372183)) (lf 3178821) (lf 900825490133614636)))) (node (node (node (node (lf 1597587) (lf 8412670155297269645356) (lf 1597587) (lf 1597587)) (node (lf 26391299309604) (lf 1035953272043389028) (lf 26391299309604) (lf 26391299309604)) (node (lf 52232909840411) (lf 828750301493461000) (lf 52232909840411) (lf 52232909840411)) (lf 3252619)) (node (node (lf 12013707411) (lf 1116991671688151092) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1117015867520909402) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099008066820260004) (lf 7453205263087864905748) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 100064887128118)) (node (node (lf 1270064574820999186) (lf 1080963973643943990) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 11953868503918561476612) (lf 134699570495500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140753663525040) (lf 891806190077001770) (lf 140753663525040) (lf 140753663525040)) (lf 9329000534)) (node (node (lf 12013854883) (lf 954873085050912832) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 138001058758704) (lf 112713566560397) (lf 112713566560397)) (lf 1941693) (lf 1035937875927810076))) (node (node (node (lf 13221798021) (lf 7527091336166825705524) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 9150566957436944203852) (lf 4362477613) (lf 4362477613)) (node (lf 14832853149) (lf 7453250292487068925960) (lf 14832853149) (lf 14832853149)) (lf 85771235967004)) (node (node (lf 12147925139) (lf 864791188308705334) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 1035953265735155812) (lf 16711688377) (lf 16711688377)) (node (lf 1108012517094375590) (lf 7453205266386399789082) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136348502523962)) (node (node (lf 15944663597068) (lf 9150620988537844842550) (lf 15944663597068) (lf 15944663597068)) (node (lf 7822338331541218279556) (lf 1130491477735243802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 111063023288394) (lf 2023603) (lf 2023603)) (lf 136354475335800)) (node (node (lf 15369347237) (lf 1026926274868330560) (lf 15369347237) (lf 15369347237)) (node (lf 5839167571) (lf 16845832296) (lf 5839167571) (lf 5839167571)) (lf 3260675) (lf 1035951070067343388))) (node (node (node (lf 42334217805837) (lf 864790090273521716) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 9150566961834990714964) (lf 12282405043) (lf 12282405043)) (node (lf 122610177917086) (lf 828743704692031500) (lf 122610177917086) (lf 122610177917086)) (lf 94567328989228)) (node (node (lf 1252047979033059346) (lf 8412580088802280210486) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 532535) (lf 1103473177297993736) (lf 532535) (lf 532535)) (node (lf 58830449360938) (lf 101165807829024) (lf 58830449360938) (lf 58830449360938)) (lf 116561655423060)) (node (node (lf 10805829787) (lf 126457259802682) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 138001058627616) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974951) (lf 7084324429206577840156)) (node (node (lf 15503646887) (lf 1116998268758081600) (lf 15503646887) (lf 15503646887)) (node (lf 48384216432660) (lf 138004682096720) (lf 48384216432660) (lf 48384216432660)) (lf 3277083) (lf 7084369473998944649260))) (node (node (node (lf 401421) (lf 918833285802065972) (lf 401421) (lf 401421)) (node (lf 9002839869819446395028) (lf 125359358771286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15369789635) (lf 7305676342096147333132) (lf 15369789635) (lf 15369789635)) (lf 98965375500340)) (node (node (lf 14563942549) (lf 918834385313693750) (lf 14563942549) (lf 14563942549)) (node (lf 3615931174303144902723) (lf 134699302060040) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 16108085454) (lf 909828290939273254) (lf 16108085454) (lf 16108085454)) (lf 1035940073810214988)) (node (node (lf 15100813469) (lf 119853881704506) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 1130514568285077542) (lf 113813212455107) (lf 113813212455107)) (lf 9445854497302812229816) (lf 8412535038512355262492)) (node (node (lf 101166211170440) (lf 15034024022) (lf 101166211170440) (lf 101166211170440)) (node (lf 66526426882133) (lf 8191020976244990836744) (lf 66526426882133) (lf 66526426882133)) (lf 3211591) (lf 864785693569187884))))) (node (node (node (node (node (lf 1106053) (lf 123158725492780) (lf 1106053) (lf 1106053)) (node (lf 1342104577746755618) (lf 136352864600150) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 15101272277) (lf 5903651732698609958920) (lf 15101272277) (lf 15101272277)) (lf 3211609)) (node (node (lf 401441) (lf 1008922876843819060) (lf 401441) (lf 401441)) (node (lf 3691307031) (lf 1080989262411497558) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 972878683977744396) (lf 1876069) (lf 1876069)) (lf 864791193341919286)) (node (node (lf 14564139169) (lf 954863182332723254) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 62129856716849) (lf 1071957877524906022) (lf 62129856716849) (lf 62129856716849)) (lf 123159530496084)) (node (node (lf 2617548835) (lf 136354475212858) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 1130534359494672422) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056429) (lf 864776894657544220))) (node (node (node (lf 2483200005) (lf 9150566939844758159404) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1080990367828803686) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610245066955) (lf 7453223270889304653832) (lf 122610245066955) (lf 122610245066955)) (lf 819740903416971292)) (node (node (lf 12013756563) (lf 1080987067951743028) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1117012562409242714) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616135) (lf 8781442893991406600212) (lf 61029942616135) (lf 61029942616135)) (lf 13422911546)) (node (node (lf 711654513434574986) (lf 1026943872557416502) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 137998642053140) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 972878686393663536) (lf 811059) (lf 811059)) (lf 1026940571136852058)) (node (node (lf 1351717) (lf 109964048547904) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 134701986414640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909407) (lf 1008922875233206300))) (node (node (node (lf 1122313) (lf 819754095341912116) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9150611993433217990732) (lf 16174686381) (lf 16174686381)) (node (lf 14832803997) (lf 891813890416492552) (lf 14832803997) (lf 14832803997)) (lf 94567328596012)) (node (node (lf 12147990677) (lf 981884780365168694) (lf 12147990677) (lf 12147990677)) (node (lf 3959775259) (lf 1117019159479009382) (lf 3959775259) (lf 3959775259)) (node (lf 66528037642343) (lf 8781442897289941483546) (lf 66528037642343) (lf 66528037642343)) (lf 954868683447631936)) (node (node (lf 103914386186389) (lf 954868679756480570) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 138001058578458) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 1071975470918910040) (lf 1728691) (lf 1728691)) (lf 1117018060974129252)) (node (node (lf 125905692565637) (lf 1026943873228505152) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 1130525565549002822) (lf 14698586323) (lf 14698586323)) (lf 3178773) (lf 9150611967044938924060))) (node (node (node (lf 918828891447050372) (lf 8855301945472603127860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 819754100241744018) (lf 8486529211176512684116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1153045214564942040) (lf 7453178237092054122508) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 109963243479092)) (node (node (lf 819742003734659206) (lf 918844287360794678) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288670369) (lf 134702523547656) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676909) (lf 828753601907441700) (lf 15906676909) (lf 15906676909)) (lf 15034024075)) (node (node (lf 14966579351) (lf 112157300195386) (lf 14966579351) (lf 14966579351)) (node (lf 118760746303684) (lf 1130534359092019232) (lf 118760746303684) (lf 118760746303684)) (lf 16712130743) (lf 810733698726395932)) (node (node (lf 11208532105) (lf 1035940077903855692) (lf 11208532105) (lf 11208532105)) (node (lf 9003002018649834406036) (lf 134706147213416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309863) (lf 8412535047308448284716)))) (node (node (node (node (lf 1597573) (lf 918828887755554860) (lf 1597573) (lf 1597573)) (node (lf 94569476931722) (lf 1080983770759037018) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101272265) (lf 7305604282303086018568) (lf 15101272265) (lf 15101272265)) (lf 3318163)) (node (node (lf 1543675923) (lf 8855392017465150701620) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 131948912394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 57181383442500) (lf 909804097522712588) (lf 57181383442500) (lf 57181383442500)) (lf 954863185889493046)) (node (node (lf 972878685320429716) (lf 954863183674900534) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (node (lf 62129789599792) (lf 828759099868315690) (lf 62129789599792) (lf 62129789599792)) (lf 116557561544788)) (node (node (lf 3422904355) (lf 1117018059967332410) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 1130514568553513002) (lf 1679437) (lf 1679437)) (lf 2105581) (lf 1008911880116764700))) (node (node (node (lf 10000343173) (lf 9150611975841031946284) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1117024662405972080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224371956933029675162) (lf 7453232278088559411208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 918820095219302428)) (node (node (lf 29139004465171) (lf 8855464075059188760628) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 1080989269927788644) (lf 16711622839) (lf 16711622839)) (node (lf 4353927053985891008550) (lf 972878684648833046) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 119855827861562)) (node (node (lf 981871590588432522) (lf 1117015865104990262) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377215173) (lf 1130500273559961622) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056437) (lf 107764488405060) (lf 2056437) (lf 2056437)) (lf 1117012563684425818)) (node (node (lf 55528894275589) (lf 1008922877649125440) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714443) (lf 138001864130628) (lf 16040714443) (lf 16040714443)) (lf 17249018049) (lf 123155771998236))) (node (node (node (lf 1155211) (lf 109963242848308) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1117004865827848268) (lf 1466419) (lf 1466419)) (node (lf 192420910940246) (lf 1071957875511640072) (lf 192420910940246) (lf 192420910940246)) (lf 918828891312324652)) (node (node (lf 14295670933) (lf 1080963973643714614) (lf 14295670933) (lf 14295670933)) (node (lf 12953559197) (lf 1103464381204840456) (lf 12953559197) (lf 12953559197)) (node (lf 1621361844068098150) (lf 8191327230915257237530) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 123158188351552)) (node (node (lf 103914654638221) (lf 105560230330426) (lf 103914654638221) (lf 103914654638221)) (node (lf 1468229559387742274) (lf 1130525562596212762) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2007253) (lf 1071964470836527172) (lf 2007253) (lf 2007253)) (lf 1117019160485757030)) (node (node (lf 161631833481250) (lf 1026926275271098432) (lf 161631833481250) (lf 161631833481250)) (node (lf 14698569875) (lf 138002265931850) (lf 14698569875) (lf 14698569875)) (lf 3227927) (lf 1116978477548781596))) (node (node (node (lf 1695883) (lf 123158725558324) (lf 1695883) (lf 1695883)) (node (lf 3557179412) (lf 8855473099850629562452) (lf 3557179412) (lf 3557179412)) (node (lf 1153045214564909216) (lf 828750301761896460) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 98965375336500)) (node (node (lf 14563860629) (lf 123158725574710) (lf 14563860629) (lf 14563860629)) (node (lf 1153027620096901280) (lf 1130512367248523272) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 62129856929895) (lf 1071957877390688292) (lf 62129856929895) (lf 62129856929895)) (lf 131954818244720)) (node (node (lf 10805829789) (lf 119852807929914) (lf 10805829789) (lf 10805829789)) (node (lf 118760746303624) (lf 134701180911652) (lf 118760746303624) (lf 118760746303624)) (lf 66528440295513) (lf 819740897981153308)) (node (node (lf 12416589989) (lf 123159531028564) (lf 12416589989) (lf 12416589989)) (node (lf 52232775721031) (lf 5903588682303826657288) (lf 52232775721031) (lf 52232775721031)) (lf 3309867) (lf 981879282807029804)))) (node (node (node (node (lf 1335435) (lf 8855355984270085161004) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 15034024042) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 6051252706886319079432) (lf 1794139) (lf 1794139)) (lf 3309929)) (node (node (lf 1812127763) (lf 1035926877187522612) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 1035951074228093018) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 125909316706469) (lf 8781343814799604269076) (lf 125909316706469) (lf 125909316706469)) (lf 123157517262902)) (node (node (lf 1269787) (lf 123157516828726) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 1130514566540247052) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507124990128) (lf 972878685991010346) (lf 132507124990128) (lf 132507124990128)) (lf 15033491542)) (node (node (lf 12013838499) (lf 131948912394298) (lf 12013838499) (lf 12013838499)) (node (lf 43985633099844) (lf 134701583761450) (lf 43985633099844) (lf 43985633099844)) (lf 2007261) (lf 109961632464924))) (node (node (node (lf 13221601413) (lf 1116987273641803820) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 9150539935839179931724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101305051) (lf 828755799051681800) (lf 15101305051) (lf 15101305051)) (lf 123155772432412)) (node (node (lf 46732801122309) (lf 1080962874132480052) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622837) (lf 1117019166458445926) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846534) (lf 8191327228716233981974) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 126453166161978)) (node (node (lf 15944730714125) (lf 9150611981338590085174) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 137998776270870) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056439) (lf 1071965575314260038) (lf 2056439) (lf 2056439)) (lf 126458870718566)) (node (node (lf 125905692565667) (lf 8855392024062220468288) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071978770998051014) (lf 134705074077790) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3162371) (lf 1008926173768138780))) (node (node (node (lf 1155085) (lf 1116991671687921716) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 1117009263874195540) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373598) (lf 8191264170624869285896) (lf 123160269373598) (lf 123160269373598)) (lf 123156846174252)) (node (node (lf 1237015) (lf 7822284278442500816950) (lf 1237015) (lf 1237015)) (node (lf 864795044384964764) (lf 1130491476527284232) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 60480320979018) (lf 747685504442744864) (lf 60480320979018) (lf 60480320979018)) (lf 1080969473014235200)) (node (node (lf 8117414157133615939724) (lf 13422477370) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486173379) (lf 1130494776672829472) (lf 127007486173379) (lf 127007486173379)) (lf 8121147495) (lf 1117024658043895920)) (node (node (lf 1324114369164140578) (lf 8855473088855513284672) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48384216547396) (lf 16442523728) (lf 48384216547396) (lf 48384216547396)) (lf 3162395) (lf 900818893063749676))) (node (node (node (lf 113260301992070) (lf 1080973873812209716) (lf 113260301992070) (lf 113260301992070)) (node (lf 103915996881045) (lf 9150666041026793046100) (lf 103915996881045) (lf 103915996881045)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 1026919680415924276)) (node (node (lf 14564139159) (lf 1080973873946427446) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 137997836746760) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058063) (lf 828759099599880230) (lf 132507192058063) (lf 132507192058063)) (lf 112159514869836)) (node (node (lf 15100813471) (lf 136347495612474) (lf 15100813471) (lf 15100813471)) (node (lf 58829979623499) (lf 1130500274633703462) (lf 58829979623499) (lf 58829979623499)) (lf 8121024600) (lf 7822239228152575868956)) (node (node (lf 828759099600830600) (lf 1080980472224153684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4353854988144777773126) (lf 828739306377019400) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227973) (lf 7527136367765052981292)))) (node (node (node (node (lf 1597603) (lf 8486457131592242069548) (lf 1597603) (lf 1597603)) (node (lf 26391299309580) (lf 125357748207716) (lf 26391299309580) (lf 26391299309580)) (node (lf 50033349713947) (lf 8191075019440519381000) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 14161191059) (lf 9150566944242804670516) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8486529214475047567450) (lf 12416639157) (lf 12416639157)) (node (lf 1099004218327990436) (lf 8781370836397368541204) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080963975456096310)) (node (node (lf 1270064576834265106) (lf 1008926175512969270) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 112713432342723) (lf 1130534357749841932) (lf 112713432342723) (lf 112713432342723)) (node (lf 974947) (lf 8781541985277836836906) (lf 974947) (lf 974947)) (lf 131950724382806)) (node (node (lf 15235080355) (lf 109964048384064) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472097464516) (lf 1130514568956166192) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1810621) (lf 109961632628764))) (node (node (node (lf 1122439) (lf 7822239241346715402292) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 1026943874033811532) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305045) (lf 8191120055436793167880) (lf 15101305045) (lf 15101305045)) (lf 1080949681804935196)) (node (node (lf 14295408787) (lf 109963377066038) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8855473108646722584676) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720617126) (lf 7453223280784909303834) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 136348770959418)) (node (node (lf 17594132365324) (lf 1080963973644107830) (lf 17594132365324) (lf 17594132365324)) (node (lf 8412634141899923931268) (lf 1130493676758532122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056419) (lf 1071967774337515594) (lf 2056419) (lf 2056419)) (lf 136354475368568)) (node (node (lf 12148056197) (lf 1080969471202082880) (lf 12148056197) (lf 12148056197)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (lf 3293443) (lf 1080987066341130268))) (node (node (node (lf 95118293049477) (lf 8043645206227906461748) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170915) (lf 1026943874570682452) (lf 12148170915) (lf 12148170915)) (node (lf 123710025212121) (lf 7453151215494289850380) (lf 123710025212121) (lf 123710025212121)) (lf 1080958477897957420)) (node (node (lf 10671546515) (lf 8486367065097252634678) (lf 10671546515) (lf 10671546515)) (node (lf 483383) (lf 1130494775062216712) (lf 483383) (lf 483383)) (node (lf 16175177957) (lf 101165808025632) (lf 16175177957) (lf 16175177957)) (lf 116561655455828)) (node (node (lf 10805829783) (lf 131954818023482) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177349128326) (lf 1130512368859136032) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974935) (lf 7822194192156302082076)) (node (node (lf 127005875298467) (lf 9150666030031676768320) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307530437) (lf 1130525566756962392) (lf 119311307530437) (lf 119311307530437)) (lf 3277089) (lf 900819992575393836))) (node (node (node (lf 663565) (lf 1008918478797242420) (lf 663565) (lf 663565)) (node (lf 9002857884217955877012) (lf 126458870415446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 1080962875944468532)) (node (node (lf 14563844233) (lf 8043699250522946633782) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 1103512759717183496) (lf 13356277955) (lf 13356277955)) (node (lf 16040902862) (lf 101166210482214) (lf 16040902862) (lf 16040902862)) (lf 112159515033676)) (node (node (lf 123708011454621) (lf 1117012562409111610) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 137999850012710) (lf 120410416455883) (lf 120410416455883)) (lf 1121531563521802424) (lf 8486322014807327686684)) (node (node (lf 101166882275464) (lf 125357748158550) (lf 101166882275464) (lf 101166882275464)) (node (lf 189121973370964) (lf 6272568599774962565128) (lf 189121973370964) (lf 189121973370964)) (lf 3260743) (lf 9150449846254446313516))))) (node (node (node (node (node (lf 1138821) (lf 1035937877001551916) (lf 1138821) (lf 1138821)) (node (lf 1342130966965346338) (lf 123159933681754) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14564368585) (lf 6272586614173472079880) (lf 14564368585) (lf 14564368585)) (lf 3277145)) (node (node (lf 663585) (lf 8412670159695316156468) (lf 663585) (lf 663585)) (node (lf 7986405399) (lf 1117018059967332438) (lf 7986405399) (lf 7986405399)) (node (lf 57731139264549) (lf 999900281742016524) (lf 57731139264549) (lf 57731139264549)) (lf 109963377696822)) (node (node (lf 14564139145) (lf 1008922876978036790) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 1130491476795719692) (lf 14161600707) (lf 14161600707)) (node (lf 62129454063665) (lf 7453376409769309945894) (lf 62129454063665) (lf 62129454063665)) (lf 123159530528852)) (node (node (lf 2885984291) (lf 1035953265466703930) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 1130500274902138922) (lf 981897982156300426) (lf 981897982156300426)) (lf 2056413) (lf 918820090991296540))) (node (node (node (lf 4630683653) (lf 1026943871886327852) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 1117019164847833190) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245066907) (lf 6272640657369000624136) (lf 122610245066907) (lf 122610245066907)) (lf 85771235573788)) (node (node (lf 14161240211) (lf 1117015864970772532) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 9150666044325327929434) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029942616103) (lf 7969876226739257507860) (lf 61029942616103) (lf 61029942616103)) (lf 112159514787898)) (node (node (lf 8043492070650799079562) (lf 1035951071812173878) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1130488178931875862) (lf 117111747322053) (lf 117111747322053)) (node (lf 679987) (lf 1071957878195994672) (lf 679987) (lf 679987)) (lf 1035947770391609434)) (node (node (lf 29140078338083) (lf 1080973874617516096) (lf 29140078338083) (lf 29140078338083)) (node (lf 1062970472097415308) (lf 138000521297968) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7919747166) (lf 8412670146501176623132))) (node (node (node (lf 17716813828) (lf 8855256909476329340980) (lf 17716813828) (lf 17716813828)) (node (lf 132504104607917) (lf 1035940071595622476) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832738461) (lf 101164197216264) (lf 14832738461) (lf 14832738461)) (lf 864785695783780396)) (node (node (lf 14295474325) (lf 123157516599350) (lf 14295474325) (lf 14295474325)) (node (lf 32438948806682) (lf 9150666050922397696102) (lf 32438948806682) (lf 32438948806682)) (node (lf 66528037642341) (lf 909828290133966874) (lf 66528037642341) (lf 66528037642341)) (lf 105562445103168)) (node (node (lf 103914386186381) (lf 105558888153146) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167271490) (lf 1130512368456482842) (lf 179226167271490) (lf 179226167271490)) (node (lf 9224480056518695862450) (lf 122058139566174) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117018061242564708)) (node (node (lf 125906229436549) (lf 1035951072483262528) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295916739) (lf 134703462809670) (lf 14295916739) (lf 14295916739)) (lf 3195157) (lf 8855473069064303984668))) (node (node (node (lf 918828892453707914) (lf 9150449850652492824628) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 8855464092651374805076) (lf 1482805) (lf 1482805)) (node (lf 1013431976714764448) (lf 8781343810401557757964) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 109963243511860)) (node (node (lf 10805764245) (lf 954873084379824182) (lf 10805764245) (lf 10805764245)) (node (lf 141300197630113) (lf 138001058430984) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906480301) (lf 828755800930730020) (lf 15906480301) (lf 15906480301)) (lf 125357748478052)) (node (node (lf 999887088878043286) (lf 1117004865827602490) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 972888033719779464) (lf 1130496975964553252) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577781943) (lf 7084360458003596869660)) (node (node (lf 12416589991) (lf 1117004871196672076) (lf 12416589991) (lf 12416589991)) (node (lf 9002984002601856041108) (lf 138004682096744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162411) (lf 819749697295401004)))) (node (node (node (node (lf 1335431) (lf 1008918478260371500) (lf 1335431) (lf 1335431)) (node (lf 11476942986) (lf 1117012567778066522) (lf 11476942986) (lf 11476942986)) (node (lf 16711950553) (lf 7453178234893030866952) (lf 16711950553) (lf 16711950553)) (lf 3342687)) (node (node (lf 1812111379) (lf 9150539922645040398388) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 136347495776342) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 57181383442468) (lf 6272586620770541846548) (lf 57181383442468) (lf 57181383442468)) (lf 100064886964278)) (node (node (lf 972878684649324680) (lf 8855392018564662329398) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 1130500272888872972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141303419363505) (lf 7453277332776530870314) (lf 141303419363505) (lf 141303419363505)) (lf 1080980468130512980)) (node (node (lf 6644129827) (lf 126450951569466) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 134701583564842) (lf 44535388921925) (lf 44535388921925)) (lf 2105565) (lf 8412580074508629049372))) (node (node (node (lf 13221568645) (lf 1035922479409578028) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1008922878454431820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9224371956933029609626) (lf 747672310303211528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 954848892238331932)) (node (node (lf 46732801122323) (lf 9150611980239078457396) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 1117018066946818148) (lf 12953526453) (lf 12953526453)) (node (lf 127008828350631) (lf 999900282413105174) (lf 127008828350631) (lf 127008828350631)) (lf 119856096297018)) (node (node (lf 1286173) (lf 8486529194683838267446) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 138001058545686) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007267) (lf 1071964475802632260) (lf 2007267) (lf 2007267)) (lf 125359359058020)) (node (node (lf 11611185315) (lf 8412670166292385923136) (lf 11611185315) (lf 11611185315)) (node (lf 14966972615) (lf 138002266783818) (lf 14966972615) (lf 14966972615)) (lf 17248952545) (lf 1035913683047989276))) (node (node (node (lf 1269899) (lf 954862082686664756) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 9150666036628746534988) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195727) (lf 7453376393276635529224) (lf 123710025195727) (lf 123710025195727)) (lf 954857688331354156)) (node (node (lf 117110136348821) (lf 1116992771199549494) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 61030076801099) (lf 972862188887408666) (lf 61030076801099) (lf 61030076801099)) (lf 1026926277485690944)) (node (node (lf 6936696433977169445004) (lf 1080969471201902650) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113812943986883) (lf 137999044902938) (lf 113812943986883) (lf 113812943986883)) (node (lf 2007221) (lf 8781560015069509140550) (lf 2007221) (lf 2007221)) (lf 1117019160754192486)) (node (node (lf 161635054706722) (lf 8855464081656258527296) (lf 161635054706722) (lf 161635054706722)) (node (lf 981901281160872082) (lf 1130525565817438282) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277079) (lf 9150666010240467468316))) (node (node (node (lf 1302663) (lf 1026930678283665460) (lf 1302663) (lf 1302663)) (node (lf 29140413874196) (lf 9150621005030519259220) (lf 29140413874196) (lf 29140413874196)) (node (lf 1153045214430691488) (lf 7453205258689818394636) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 981883684142137396)) (node (node (lf 10805764233) (lf 1026930678417883190) (lf 10805764233) (lf 10805764233)) (node (lf 1153027620096835744) (lf 1103492968507588616) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7584211051) (lf 828755801064947750) (lf 7584211051) (lf 7584211051)) (lf 136352864723064)) (node (node (lf 106113677910173) (lf 15033090106) (lf 106113677910173) (lf 106113677910173)) (node (lf 118760746287240) (lf 134701181108260) (lf 118760746287240) (lf 118760746287240)) (lf 66528373178456) (lf 7084369465202851627036)) (node (node (lf 11879620745) (lf 1026937276695609428) (lf 11879620745) (lf 11879620745)) (node (lf 52232775720983) (lf 6051162634893771505672) (lf 52232775720983) (lf 52232775720983)) (lf 3277107) (lf 94565114003500)))) (node (node (node (node (lf 1597579) (lf 9150503889449974857772) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 131956429357168) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909905995) (lf 6125039683181291503624) (lf 52232909905995) (lf 52232909905995)) (lf 3342697)) (node (node (lf 10134659219) (lf 98963160743988) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 123159932911706) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 130307497435301) (lf 6272613642368306118676) (lf 130307497435301) (lf 130307497435301)) (lf 1026920779927552054)) (node (node (lf 50031738724379) (lf 1026920777310191670) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 137998105182220) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153054011731837104) (lf 999900283755282474) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 15033524310)) (node (node (lf 15235063971) (lf 136347495776314) (lf 15235063971) (lf 15235063971)) (node (lf 42336164282380) (lf 138000118644778) (lf 42336164282380) (lf 42336164282380)) (lf 2007229) (lf 123158725361692))) (node (node (node (lf 11074183301) (lf 9150666019036560490540) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1080976068271849548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (lf 1026906486276390940)) (node (node (lf 10182981046450943836164) (lf 1116991671688314932) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 136354475212906) (lf 16711622837) (lf 16711622837)) (node (lf 1108016365720846502) (lf 6272613645666841002010) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9329000506)) (node (node (lf 18143888187405) (lf 1035927976967716918) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 111063023091786) (lf 2023651) (lf 2023651)) (lf 15033524330)) (node (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (node (lf 7583965261) (lf 138003608961118) (lf 7583965261) (lf 7583965261)) (lf 3195139) (lf 9150566931048665137180))) (node (node (node (lf 3020136461) (lf 900825490670485556) (lf 3020136461) (lf 3020136461)) (node (lf 3959873587) (lf 1008926177526235220) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926708908190) (lf 8781650052977196253192) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1026915282369413164)) (node (node (lf 152835740327954) (lf 8043645207327418089526) (lf 152835740327954) (lf 152835740327954)) (node (lf 4362559543) (lf 1103472077786349576) (lf 4362559543) (lf 4362559543)) (node (lf 60480320978986) (lf 8781415878990712094752) (lf 60480320978986) (lf 60480320978986)) (lf 1116998270033264704)) (node (node (lf 8117414155484147122316) (lf 15034023994) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 927851487757353094) (lf 1130496975696117792) (lf 927851487757353094) (lf 927851487757353094)) (lf 8121147479) (lf 1117024658312331376)) (node (node (lf 12282290339) (lf 9150620994035402981440) (lf 12282290339) (lf 12282290339)) (node (lf 48384216547348) (lf 16845176912) (lf 48384216547348) (lf 48384216547348)) (lf 3195163) (lf 1008905284120641580))) (node (node (node (lf 106505) (lf 1117002670831239220) (lf 106505) (lf 106505)) (node (lf 9002857885867424759972) (lf 1080983764853276758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7181492323) (lf 6494019602851450667020) (lf 7181492323) (lf 7181492323)) (lf 1035926879670681652)) (node (node (lf 10805747849) (lf 1117002670965456950) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 1103500665089097736) (lf 5033730115) (lf 5033730115)) (node (lf 16108085478) (lf 882806693175001126) (lf 16108085478) (lf 16108085478)) (lf 981896878281670732)) (node (node (lf 123708011454623) (lf 123159932780602) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979607107) (lf 138001058676774) (lf 58829979607107) (lf 58829979607107)) (lf 1153058410315284696) (lf 819740899860201500)) (node (node (lf 101166882275492) (lf 1117009269243183188) (lf 101166882275492) (lf 101166882275492)) (node (lf 4353827965996922093590) (lf 7453115184498247565320) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3260741) (lf 7822284272944942678060)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855392013067104190508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741830492172) (lf 1080989268317175908) (lf 24741830492172) (lf 24741830492172)) (node (lf 51683154083914) (lf 6272631650169745866760) (lf 51683154083914) (lf 51683154083914)) (lf 3219847)) (node (node (lf 10403111059) (lf 1026943872423198772) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 9150612001129799385178) (lf 12416639157) (lf 12416639157)) (node (lf 9003074083391570215076) (lf 828753600833699860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116992772475125814)) (node (node (lf 87421711769747) (lf 8412697182392592056374) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 1130488178797658132) (lf 117111478853827) (lf 117111478853827)) (node (lf 974931) (lf 8191327239711350259754) (lf 974931) (lf 974931)) (lf 136348502523990)) (node (node (lf 12013887651) (lf 123158725656640) (lf 12013887651) (lf 12013887651)) (node (lf 990904631520952460) (lf 134701986218032) (lf 990904631520952460) (lf 990904631520952460)) (lf 9445858999802391134396) (lf 1080973872201596956))) (node (node (node (lf 1237127) (lf 819754093999734836) (lf 1237127) (lf 1237127)) (node (lf 7583703085) (lf 1117015866581385292) (lf 7583703085) (lf 7583703085)) (node (lf 15101305037) (lf 8781415865796572561416) (lf 15101305037) (lf 15101305037)) (lf 1116978478823964700)) (node (node (lf 117108525670547) (lf 918834384642457654) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109964048785472)) (node (node (lf 88521223397517) (lf 1116992771199942710) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 1130494776270176282) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056371) (lf 12348883024) (lf 2056371) (lf 2056371)) (lf 1035953267949748324)) (node (node (lf 15369412773) (lf 1116998268757917760) (lf 15369412773) (lf 15369412773)) (node (lf 6107619411) (lf 138004682702958) (lf 6107619411) (lf 6107619411)) (lf 3178761) (lf 1117015863360159772))) (node (node (node (lf 112711552966797) (lf 1008911881727377460) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1035951073825439828) (lf 12148170899) (lf 12148170899)) (node (lf 123710025212065) (lf 8781316788803793485836) (lf 123710025212065) (lf 123710025212065)) (lf 1116987274916986924)) (node (node (lf 12282159251) (lf 864791191127326774) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1130496974085505032) (lf 1581121) (lf 1581121)) (node (lf 16175177933) (lf 1071957877122252832) (lf 16175177933) (lf 16175177933)) (lf 13422878806)) (node (node (lf 14966595743) (lf 136352864600122) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 1130514567882424352) (lf 119310502125765) (lf 119310502125765)) (lf 7986798647) (lf 1008900885000323100)) (node (node (lf 1035927981061849222) (lf 954875284611039308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117112149942421) (lf 138003608305758) (lf 117112149942421) (lf 117112149942421)) (lf 3162407) (lf 7527091331768779194412))) (node (node (node (lf 270345) (lf 918833287144243252) (lf 270345) (lf 270345)) (node (lf 9002857885867424645268) (lf 131956428636246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15504007363) (lf 8781415867995595816972) (lf 15504007363) (lf 15504007363)) (lf 1116991672695062580)) (node (node (lf 14564139157) (lf 8412634131997808754742) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385)) (lf 1080976070084001868)) (node (node (lf 15101075617) (lf 125359358771258) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 1130525563401519142) (lf 120410282221763) (lf 120410282221763)) (lf 1153058410180837560) (lf 819740901202378780)) (node (node (lf 101166882259080) (lf 126457259802710) (lf 101166882259080) (lf 101166882259080)) (node (lf 189124053770324) (lf 828744803935240200) (lf 189124053770324) (lf 189124053770324)) (lf 3293511) (lf 918844286689706028))))) (node (node (node (node (node (lf 1204357) (lf 1117002670294368300) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 1026940575230492762) (lf 94569476931722) (lf 94569476931722)) (node (lf 16711885013) (lf 828747002958528520) (lf 16711885013) (lf 16711885013)) (lf 3342681)) (node (node (lf 663601) (lf 8486457135990288580660) (lf 663601) (lf 663601)) (node (lf 531454995955236886) (lf 1080990361923141718) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 55531981545509) (lf 101164465848332) (lf 55531981545509) (lf 55531981545509)) (lf 109963377729590)) (node (node (lf 828750302433935496) (lf 8412670160794827784246) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 62129789796432) (lf 8781559997477323096102) (lf 62129789796432) (lf 62129789796432)) (lf 1026937272601968724)) (node (node (lf 2886000675) (lf 125351439925306) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 138001058709546) (lf 981896882577490058) (lf 981896882577490058)) (lf 2056381) (lf 123155771768860))) (node (node (node (lf 4630814725) (lf 1117015864433901612) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 131954818023530) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (lf 864776899690758172)) (node (node (lf 7748434236364146507923) (lf 8486529193584326639668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 1035953273654001764) (lf 1515703) (lf 1515703)) (node (lf 57731273252903) (lf 828752501456273430) (lf 57731273252903) (lf 57731273252903)) (lf 116557561364538)) (node (node (lf 981871590655615114) (lf 123157516992566) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840344261) (lf 1130491477466808342) (lf 125907840344261) (lf 125907840344261)) (node (lf 64877763379250) (lf 8191327243009885143088) (lf 64877763379250) (lf 64877763379250)) (lf 119856096428122)) (node (node (lf 55528894275619) (lf 1117002671636545600) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198023) (lf 1103512762401538096) (lf 13893198023) (lf 13893198023)) (lf 17249018097) (lf 8855392004271011168284))) (node (node (node (lf 1122437) (lf 9150404814656219037748) (lf 1122437) (lf 1122437)) (node (lf 16174817457) (lf 8855473095452583051340) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 972878683709308936) (lf 1826911) (lf 1826911)) (lf 109962706640940)) (node (node (lf 12147925125) (lf 1035927976698921014) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 1117024657037197418) (lf 12953559221) (lf 12953559221)) (node (lf 1621357445551800420) (lf 999900282681540634) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 981890281211904064)) (node (node (lf 88521223348365) (lf 981890277923356730) (lf 88521223348365) (lf 88521223348365)) (node (lf 179227241013314) (lf 1130514567479771162) (lf 179227241013314) (lf 179227241013314)) (node (lf 2040053) (lf 1071978769453793374) (lf 2040053) (lf 2040053)) (lf 126453166194790)) (node (node (lf 8412526040113556504708) (lf 1117015865776078912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295916691) (lf 138001997692998) (lf 14295916691) (lf 14295916691)) (lf 3326229) (lf 9150620974244193681436))) (node (node (node (lf 7527046286980775231620) (lf 954873084245606452) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 29140480991253) (lf 9150611997831264501844) (lf 29140480991253) (lf 29140480991253)) (node (lf 9445746397716005191840) (lf 6272613637970259607564) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 918833289358835764)) (node (node (lf 10134659209) (lf 109963377295414) (lf 10134659209) (lf 10134659209)) (node (lf 869298094524989600) (lf 1103489669972656136) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1080994217999302828) (lf 8781415881189735350308) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 126457260105830)) (node (node (lf 1318945) (lf 123159530078266) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 1130500274499485732) (lf 110514207752328) (lf 110514207752328)) (lf 136356019617974) (lf 1008905283046899740)) (node (node (lf 11879637129) (lf 116561655021652) (lf 11879637129) (lf 11879637129)) (node (lf 9003002017000365523092) (lf 5534653800828964536328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195179) (lf 109962705977388)))) (node (node (node (node (lf 1597575) (lf 8412634126500250615852) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 125359359590500) (lf 1417261) (lf 1417261)) (node (lf 16711885001) (lf 693629114774667272) (lf 16711885001) (lf 16711885001)) (lf 3178857)) (node (node (lf 3422724115) (lf 123157382610996) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277862) (lf 1117024657037197398) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 55531914428452) (lf 828747003763834900) (lf 55531914428452) (lf 55531914428452)) (lf 981884783653765174)) (node (node (lf 972878685320429704) (lf 9150539923744552026166) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 140753663541484) (lf 8781442906086034505770) (lf 140753663541484) (lf 140753663541484)) (lf 1117009264881107028)) (node (node (lf 11208532131) (lf 1080990361923141690) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 138000118448170) (lf 44535388921869) (lf 44535388921869)) (lf 2105533) (lf 9150449837458353291292))) (node (node (node (lf 10000375941) (lf 9150620983040286703660) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 8412670172889455689804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9224362949183415074970) (lf 8781397851398063046664) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 85771235803164)) (node (node (lf 29139004465157) (lf 8855473082258443518004) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 126458870448230) (lf 12953526453) (lf 12953526453)) (node (lf 131407143297191) (lf 101165136936982) (lf 131407143297191) (lf 131407143297191)) (lf 15033524282)) (node (node (lf 18143888236565) (lf 1026920777712959542) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 1130512368188047382) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007251) (lf 108863999836230) (lf 2007251) (lf 2007251)) (lf 125359359090788)) (node (node (lf 12148056227) (lf 8486457142587358347328) (lf 12148056227) (lf 12148056227)) (node (lf 16040714439) (lf 16443179088) (lf 16040714439) (lf 16040714439)) (lf 17248952513) (lf 1080949679992782876))) (node (node (node (lf 1400971) (lf 123157382381620) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 123159530094676) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 8191246156226359771144) (lf 123710025195679) (lf 123710025195679)) (lf 94567328825388)) (node (node (lf 117110136283269) (lf 900825490804703286) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058205) (lf 1130488177992351752) (lf 12685058205) (lf 12685058205)) (node (lf 61030076604459) (lf 1071941381092343834) (lf 61030076604459) (lf 61030076604459)) (lf 1035933476740448320)) (node (node (lf 8117288054694580748428) (lf 1116998268757737530) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007083520195) (lf 1130534358689366042) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023543) (lf 8781650096957661364312) (lf 2023543) (lf 2023543)) (lf 131950724382826)) (node (node (lf 1324114369164140578) (lf 9150611986836148224064) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933972369429) (lf 1130534361910591562) (lf 48933972369429) (lf 48933972369429)) (lf 3293463) (lf 6715425585324827770924))) (node (node (node (lf 1695879) (lf 1035937877538422836) (lf 1695879) (lf 1695879)) (node (lf 3557064724) (lf 1080980466318524500) (lf 3557064724) (lf 3557064724)) (node (lf 1859683) (lf 7231862344203410636812) (lf 1859683) (lf 1859683)) (lf 123157383012404)) (node (node (lf 12416458903) (lf 1035937877672640566) (lf 12416458903) (lf 12416458903)) (node (lf 1153027619828400288) (lf 1130514566271811592) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7584211047) (lf 7305676356389798494246) (lf 7584211047) (lf 7584211047)) (lf 136352864755832)) (node (node (lf 123705863954589) (lf 125351037157434) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 137999715991588) (lf 1663051) (lf 1663051)) (lf 8121139304) (lf 900819991501651996)) (node (node (lf 12416491657) (lf 1035944475950366804) (lf 12416491657) (lf 12416491657)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (lf 3350935) (lf 1116987273641410604)))) (node (node (node (node (lf 1335443) (lf 1008922876306948140) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 136354475868280) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909905947) (lf 6272613635771236352008) (lf 52232909905947) (lf 52232909905947)) (lf 3285391)) (node (node (lf 10403094675) (lf 1080962874132316212) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1080987070501879898) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1099008066820260036) (lf 828750302298767380) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1035927979182309430)) (node (node (lf 1270046982634954770) (lf 1035927976699150390) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 55531042021381) (lf 1130525561656688652) (lf 55531042021381) (lf 55531042021381)) (node (lf 140753663541424) (lf 1071957877793341482) (lf 140753663541424) (lf 140753663541424)) (lf 125353654517846)) (node (node (lf 11476983971) (lf 1117024657037197370) (lf 11476983971) (lf 11476983971)) (node (lf 43985633050636) (lf 1130534359763107882) (lf 43985633050636) (lf 43985633050636)) (lf 1941725) (lf 1026930676673052700))) (node (node (node (lf 13221666949) (lf 900819993112264756) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1117004865827684428) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 7305676339897124077576) (lf 14832853197) (lf 14832853197)) (lf 1035913685531148316)) (node (node (lf 10537312403) (lf 9150666023434607001652) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 1117024664016584816) (lf 1581241) (lf 1581241)) (node (lf 1071983720075411622) (lf 828750302701420570) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 131950724382778)) (node (node (lf 17594132414484) (lf 8855473083357955145782) (lf 17594132414484) (lf 17594132414484)) (node (lf 8412670172896167502018) (lf 1130534358420930582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023635) (lf 999910180299456586) (lf 2023635) (lf 2023635)) (lf 131956428857456)) (node (node (lf 11611185285) (lf 123158187917376) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 16443179112) (lf 1728595) (lf 1728595)) (lf 3227907) (lf 1026943870812586012))) (node (node (node (lf 5167751181) (lf 7822284277342989189172) (lf 5167751181) (lf 5167751181)) (node (lf 92484965266054652776169490) (lf 8855419056655101018196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123160269275294) (lf 6272559594774731063308) (lf 123160269275294) (lf 123160269275294)) (lf 1035922481624170540)) (node (node (lf 152837887811602) (lf 1008911881861595190) (lf 152837887811602) (lf 152837887811602)) (node (lf 532539) (lf 1130493675550572552) (lf 532539) (lf 532539)) (node (lf 60480320782378) (lf 882806692772347936) (lf 60480320782378) (lf 60480320782378)) (lf 112163608944716)) (node (node (lf 8117414157133615890572) (lf 125357748158522) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 1130500274231050272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147447) (lf 6715389547731715719196)) (node (node (lf 15503515811) (lf 1080969471202246720) (lf 15503515811) (lf 15503515811)) (node (lf 46734747664404) (lf 134706147213392) (lf 46734747664404) (lf 46734747664404)) (lf 3244315) (lf 9150395803058917769260))) (node (node (node (lf 270349) (lf 7822338320538517733428) (lf 270349) (lf 270349)) (node (lf 9002857885867424759956) (lf 1117012562409111638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15504023779) (lf 828755799320117260) (lf 15504023779) (lf 15504023779)) (lf 98965107064884)) (node (node (lf 12416458901) (lf 7822338321638029361206) (lf 12416458901) (lf 12416458901)) (node (lf 5033746499) (lf 1130525561388253192) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 891813892429758502) (lf 131957436235982) (lf 131957436235982)) (lf 123158993657932)) (node (node (lf 12953329821) (lf 1035947767908483130) (lf 12953329821) (lf 12953329821)) (node (lf 1486237360156401730) (lf 1130512369261789222) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1153058410315284664) (lf 1008906382558543900)) (node (node (lf 96768164659336) (lf 119860189937750) (lf 96768164659336) (lf 96768164659336)) (node (lf 1777753) (lf 8190984947447971807240) (lf 1777753) (lf 1777753)) (lf 3162439) (lf 1008911881190506540)))) (node (node (node (node (lf 872488965) (lf 9150539918246993887276) (lf 872488965) (lf 872488965)) (node (lf 26391299260428) (lf 1117018065336205412) (lf 26391299260428) (lf 26391299260428)) (node (lf 51683154083866) (lf 6493992579054663139336) (lf 51683154083866) (lf 51683154083866)) (lf 774704907143184412)) (node (node (lf 12013723795) (lf 1035951071677956148) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 8855473103149164445786) (lf 136901614297269) (lf 136901614297269)) (node (lf 1099008066820014244) (lf 6494019607249497178132) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 105562444922938)) (node (node (lf 120407194837147) (lf 8486484158687564480566) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 1130491477332590612) (lf 125907571876035) (lf 125907571876035)) (node (lf 974899) (lf 972870984980430890) (lf 974899) (lf 974899)) (lf 136348770959446)) (node (node (lf 15235113123) (lf 1026930679088971840) (lf 15235113123) (lf 15235113123)) (node (lf 1062962225558880396) (lf 138000521101360) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974959) (lf 1117002669220626460))) (node (node (node (lf 1368199) (lf 1008906384169156660) (lf 1368199) (lf 1368199)) (node (lf 7583834161) (lf 8486529206778466173004) (lf 7583834161) (lf 7583834161)) (node (lf 15101304989) (lf 7453277314084833198088) (lf 15101304989) (lf 15101304989)) (lf 810742500255236140)) (node (node (lf 117110136283283) (lf 954863182198292534) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840811) (lf 1117018059967381604) (lf 3959840811) (lf 3959840811)) (node (lf 62129454243941) (lf 828755800259641370) (lf 62129454243941) (lf 62129454243941)) (lf 109964048818240)) (node (node (lf 103914654638235) (lf 9150666024534118629430) (lf 103914654638235) (lf 103914654638235)) (node (lf 8412670172895966150788) (lf 1130496975293464602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859795) (lf 999917876880851032) (lf 1859795) (lf 1859795)) (lf 125353654567012)) (node (node (lf 15369281669) (lf 1008926176184057920) (lf 15369281669) (lf 15369281669)) (node (lf 6107586627) (lf 1130514570432561222) (lf 6107586627) (lf 6107586627)) (lf 3227913) (lf 8486529180390187106332))) (node (node (node (lf 774704907278172292) (lf 8412580087702768582708) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388643) (lf 1080987070099226708) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179297) (lf 6272586616372495335436) (lf 123710025179297) (lf 123710025179297)) (lf 98965375107124)) (node (node (lf 12282224791) (lf 8855301946572114755638) (lf 12282224791) (lf 12282224791)) (node (lf 4362477601) (lf 1103478674856214536) (lf 4362477601) (lf 4362477601)) (node (lf 16175177901) (lf 882793493264105504) (lf 16175177901) (lf 16175177901)) (lf 119860190339162)) (node (node (lf 10671579287) (lf 981896874993221690) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 137999447359520) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575) (lf 9150359765465805717532)) (node (node (lf 11879637157) (lf 123158994157644) (lf 11879637157) (lf 11879637157)) (node (lf 119311307415701) (lf 1103512765488545886) (lf 119311307415701) (lf 119311307415701)) (lf 3211559) (lf 7822239236948668891180))) (node (node (node (lf 401417) (lf 8855355988668131672116) (lf 401417) (lf 401417)) (node (lf 1499191) (lf 136354475212886) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (lf 1116991672963498036)) (node (node (lf 12416458889) (lf 8486421108292781178934) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (node (lf 62129856913489) (lf 999900283486847014) (lf 62129856913489) (lf 62129856913489)) (lf 1117004867103031372)) (node (node (lf 1008911880453079196) (lf 126458870415418) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410416439491) (lf 134701315325990) (lf 120410416439491) (lf 120410416439491)) (lf 2056411) (lf 8855256896282189807644)) (node (node (lf 1400875) (lf 13422641238) (lf 1400875) (lf 1400875)) (node (lf 123709622493385) (lf 7453160220494521352200) (lf 123709622493385) (lf 123709622493385)) (lf 3244363) (lf 954873083708735532))))))
set_option maxRecDepth 524288 in
private def p25398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ea107c24f04d5049e093820f0fca20b23f6c5810b0637a23f2cda90b0e16043f289871062161c29e85330b060a5c148819703c20a8411687ec8fcb20c42c3853d0a66160c16e87ed13960a5c14881970fc9272e16e89d11be1261e6f789ca8ff3140c4c947ed8fda0b5c3fc482d841e049c4c3882d1679261e41885870b02065c4c389d70fda0b5c3fc82a105d1275e2c3858313ad261e2c38583130e275e11681e11685272e4e8894a930f2c1c3f6482d841e161c2c081c91bde20b2418c5870b06013c02582310cb120b6416894b05b237d4464482d8a7a14cc4e88829854e0a3a3f2c1e10459083e093820f05ae083c4c387e504822744121853d0a6620a40ec828f13962d32414c4f51bba2d3a3f2c987041e14ac29e853b0a66160c16b82db0ff21f9412382a110620a3c0ef81d9169a126441684bf1051261e107853d0a6636a44c381e5052e2cec4e8c2db05ae23724e5c53b0a5607ac2c184991682079429987f91396090c4eb84bf130227425a0c2410572091c4188829098a20ca4c3cda9041e14f42998291130e2cee1208b0785b61f924c3c53d0a660a44107898705b623724c3c2d7041f14f429987ed048609044c9894b041e36a44c382911be1261e29e853303ca0a5c6f84981896a12e4493c3af09f1083e295853b0b060b644648b4303d60aa45a68499132a13144c34127841e249c295853d0a76160c0938b4303d62cec24c898703522144523829b1bf5049e29e85331b522c1c14888c9024e0b644a541278d6a15fc2c3858105d60564093817b13012c1e6d4852b0a7a14ec299858303ca07ac14b84991192261c16c894b05720ab4123899510a22dbc4c9420f924e14ac29e853b0a66160c5a08da91bfa37fc107894b05b2232414b829b03c221445b384990352261a107c20f1bf22e146d48b2b1bfa161c2c082a105da23240ac8b07050607845b94dff9bfa37fc15b894a9bff16042c1823b0a32264a6fecda90b0e14f4299858105d20a446fdc94b1be30b644644b4196862d0449386b5041e082459f8df100fe2b3a6fcc04d041137be15b82e8924f14f42998927058a09541278df91b520b5c6fd8dfd03c237bc14b88dc9bfb36a402685870a5615fc29e85330b020a4446e884305d609dc0ac8097025537ee29e85331bf637bc5238291108537ee2c3852b0a7a218446e829b04e937e61078daf167d249e49382db05ae37e45a18df103d62b3c03f8b409bf32cec5a1852b0a76160c24c8df911ba24bc0d48dee9bf30a8414d88610352272a6fac2a71685249e16d892696df06a42628b6e960f07fc1718dbd160e2c3410a8b66924f36a429e853305ae37d449381e1052e37e2493cda9009a161c2bf853d0a6616044934df59b5201342c3857f0a7a14cc2c08df5124f0a4446e82eb02b2049c0bd89269beb36a46fa8df9856e23726fbc1591b7937d6295853d0a7614cc2c1829705420aa40ec89d9093227442a889cb1be713042b74df183e207bc5a08211167536a60af8da8828301342bf8097028204a26f7c2a1055a210a6f6cb3f099e2d1a6b0cd61159d37ae2c08583076237a628c84f89bcf14ec29984b909f52c7611b81fa95ff379c58e8aff025e2c0a58ec13502622c726f3cb1f167204cc5824b65849e09a22f2c61b0bc92c1e5b28b07161537962bf8b8b1afa2e226f1c07f00f22b225b2c21704262d922dfc6190b7d37862bf8d7d1781377e041807f15a537764e884ef1b812c1e1088b069bb724ec27789349bb32de42548bbe9baf2ddc2518b80978f12a42528bc69bab2f046e38bd09ba700c402f4dd18c3a179a6e3c3ad1b8d373e025802900bd3736276898c8bfb178c30585fc9b9706041064dc9830e07326dfcdbf0bc10d2e17b83f1069536a60268da89b8f15fc22c4dc58a0614045ea4dc39afa2f0a2e5c6190b9537064eb84f113a536fe6bb80d48b93186c2e445d98c2e17620cbc197041936f609e8db48bbb186c2ee45d58c3a17526ddc5870b0608c411a8db9809e06441064db7875211622fbc61b0bed36d62bf8db3809a049a6d8c1cb0b9a185c2f045c58c3a17126d7c04f041135ce0288d729b5b11cc2694da98afe36a26d5c187039536a604e812a9b4f2f246be8bce9b4b06f45234da38afe3686026812a9b3f0eb422c4d9d8aa215ba6cdc53b0a6612d26ccc2470a31365e2a5832508820f820cdc199033615126cac115026d364e2a6825904ed36462a385a70aed363e2a385a70ae936362a382ab0af5362e0c9801c9b1301241b54d87814615126c2c5470ae916ce0bd846c87830eec1e08319000217c430d85b29b07152424b859707c136061dc83d29aff001c00c83389ac70c0c6b14d7d80a20e9c1818388948f153415682c704e929065208a47097e13145244a47949a13045234a41948629042618a3e8afb16a42be4d7b80820d526bcc0d70bf635de30b85cc832b01ac037801c8327064c0ca85449aeb01041d383549ae70ea41c44d718a1e0ec40394d6f887a0e826b6c5ab0af935ae2b0857a9ad310f41d24d67881215f26b2c5470af9358e02883a707013586577841915ed114e2a681bd093d1146229807108a110761b9841c840f065c1034d5f86e6135a6aec43d0b3929f61b9842094bf297c1fc8a7c9ab7155c2b84d59878a0f1c00e4d578ae2147c1344d55880a21ca6a9c19703b9) (q (ReplayFast.packedGroup 6 0x15fc6b08dcc9c0b390c0078e0501da2b3a702c3b11c86003c7028e4701da2bda723ce431c8e38ea725c4b909e939260f8828e9c8f10641d885850afe1604161897501e2118a721ce431692021459c4e439c76390c6f385810b0a371c234803d05861abc0394e45858638a2721ce3b0762390471f8e2f96c202147174e41979602145ae4e3f858616042c28469083238a271ec00f15a602145794e3b801e2b740f88b869c732b3c0f88b429c6f09fc00788d51ac207c45d68e3188322ed2716c3b11bcd381e7038b369c132e6c5c284cf1751105620a85268bc3168c2f04e07899e2ca258acb9709522dc20bac5850afe160c026804b00a22c0c1d08e2d168d003e007817500fa01d40408b5f162a36f45a446ab8bee16f20c6cb831c0e2f22007c175031a01fc03a80810d5615fc5cf8bd91c120b0c2d1897917a2133c5e583a9001d2f562ea85f88d57020403a807f031a05d42bf8b9f162a3824161804b0d5601cc5ea81e517612f561d78e310afe14ec2998b7b17aa12e44bb4df985be251a46acdf911a917862bf85e09c6b0b0c14188c295432ea42d18ba0953f15fc55084f1153d38ce28c84f4801f003c5e54e31875e2f02717c3b117a117362bf8bc317222f846be82c30b9a2f32716c38f0de938ae18d83669c5315fc4ba4e27848e13e270dc24504112f562538bd4870b01441c24dcd85861ab2584cb7116762c224b1ce0717050e26028838892c30744277899283a337344c740538b0a160c029838f0742258c2788960831b07440ba8081031a386a712c2831c47133c4644e1b888e37520c6c1d100fa01d40408b15009601fc5cf8e09058605d4021857f0a7614cc1a1818d08aa388c6f38e1b17b212f41c28b5f16f60e6422f84a906ca2562711c03f00e506360e883a90319386e1a18de71c232f2c5ec84cf1c21382658a8b3b171d179e5cb8b3b16350636040807500fe074470d8bcb173e2c5417b8b3b171e063430e85f91c120d1a0c6c5e7031938461a1853b0a6638445bd400f80a215fc0074e2185be252a70fc459075a0ec45e4418d8586063270ec59f0a4d386e1d88bd89c3315fc70bc3b108b1140e2c085830a0614546eec4f1132507460e88ddc9c2b128c4c64e1396fa2f8429d85331786384625e8e0f89522632706c4cd0a4d382e2af85269c13128c5ea41d183a2168c0408bd89c0f129c5f24e0581de2eb26f0c2f7068d2d66027820d001a01ca0e8c1d11bb9003e1c4800f00e5074620c857f03a22d6402883ab001e0e226eec08117a12d6620c817503a20144583c3ab00e507460408bca82eb2c1c0408b49010205d4038857f16b205740e88de11c0a37747038e09179a2f8416185cc9c13168c0388175010207446ee8bd89c0f01c40ba808103a237745ac815d032e0a12702c08100e207446f08b5902ba05d46ee8da71bfe2d6420c808102ba2f42701cbe107e22cda4b5cdff179d07465ac815d02b602040ba819703a22e3c701857f17a20b0c1f8896a9c0705d40cb8081171e0b0c5ac815b00e207440ae8343010201d403480430afe2f4458a841907e22f2c4a9838507320d9a6ffc5a317990636267818c966b2cd420c8b309b4f2f8420c857f1b4d37966f28419172137b603880690b0a15fc2c1805f00ca002c019838907350a166fa8b96840b049c6f68b4e831b08142cf841b03190a0614282810a4d37d62d18b90831b06340c585269ba701a40c081871c05370e12182088bc3370c5e645cd899e25e20bac17502b62d620bac17503a3020459941758a7a14cc069807d1bea374c14b8e0500fe173414180d3160e05942f08093050601c40348dff058605d40e881cb0942060427d820d0b462e5a0bac57f0bc6182c2e780d9089223540ba891a8bc32c1c0b28bb517420b8c2f088b88b9b1734702cb0701022d226ffc57f1bfe230a701c20d16a9374e6fa807d01a62c1c29e8533052e272c6e98e010b9a0a0c0388e030c16178c0e884a109e213ec5f04e038b9e275a2f0c2c317222cec03a8b168b9b0a0c0ae89d70b9a185c2f08dca9c032d2c0ae8b389ba70a0c6e982d71bff11244604df580fa034c583807100d215fc29e8533167a2d4c0ae829716fa37d46fc841916f235f41c48b7700360fc41068b71058637f616c88c09bf30b646e94df580fa2d4c0ae8b7d01a614f42998297160e2cf403880690afe37d45c184f91bf22dc4106820900360e245bc841911aa091403f8b7291ab15fc46a82db128d37e603e8b5302ba2df45838b3d0afe0b0c6fc89471bf711244a24df980fa2d4c03f8b731bef0b8c5ba4df580fa2d4c0ae8df18b462df26f4c2fb06a92dbe5828141163d2d6603e808116bd2c1e5b78b59160d377627d84af17812d660ac804316b201f46ef81e516ad2d6603e8b589b47160c28c4b6f82b236a45b781590086368c03e8ddf16ad372e0348dab0396372c5aa4da39b46056403e8075160a050459d8b1f16aa022c6df8daa9ba715fc16b88c29b470a0c0ac8da916df01f45934b4d85062caa2e5c09305860a0c08b89d70b96175a2f5c60b0bd52d065a08b4e844306441104b4185862e5a2f9c6190be52cee025822304112c1e03e807516a637dc5844197809e065a110c04f0442082a51fc2db126d275e04980d493a32a6c1b98a3e930f368c04b81569063012c1138dd2905b05f423647e58c16) (ReplayFast.packedGroup 6 0x1a46e1816c86ab235425e81150ed505b629e8533082a0a5c073820902da05742f082c306aa2c5245ec2431bd90d560ae800f06aa0a0c5ad8acc8f0b11b4228435580e201b42c28583097a0e6c17d8e3d06be0d522f0c15d171e02145aa44cd881611b20bacb2716661784580416d8a7a14cc20a829704120d0c073807100da003c2c2858302ca05d40b688d51ac2379457582c3097a0e6c1af8de882db01c427c816d048a37b20bac5850b06257c1d084cd058612f4575828302e913362bf8b8f16e22c2c6f2838f050623ea20ac0e700e213e40348dc301ce058c0ad8209068610543bd82c3099a1e140ad85870b02106446a81f105d51e160b1815b1c091dee2c0858508d215fc6f2891b05b625d22f0c131071e1e12266c5810b0a11a4007857f1ac225d225ec57f1192230c1b988bc882b039c0b185810b0a056c234853d0a660a3c0f8800f1ac2391456e42098a66039c0388de70a7612f4034853d04122de45e78dd9118201c46f38bcf02c637fa104c0e700e2379c299853b097a161c2c2853d11f20a5c104815d099a10540ff8b3b02a617843bd8b5300ee2c223bdc283164e01dc58045e18bc2375c5e385e18afe231c48f81150ef51056299853b097a10542f08b7716e22e0416184cf1c291336299853b097a161c2c2857f17062cdc5e4828317ca129c463891f1682045459d81530ef5082629e853311f20a5c07380711bce01a44b18285099a082247cc53301ce01c46f385870a7a16040ad816312f207c414782eb11b738c446a48c1852e2cc414188c7126a0b0c16b84ed1716236c70d89368bc30a0c59782c31651105620a82c31c4516860078add058623020bacdf711a9039e073800f1c71039e47c8175167607fc29e85330b420d0c6e3818d01ce0a5c6cd85e70bc22f3a2f3c5810b06143c2c283a112be179c4c68aeb05062a7c5bd84ff170126364c6890189e2376a2f3cb83050615fc5ec85e71b4e0e3c47d40e782ea16846e38b3b0b0e161429e85330b0207c414780e701da05541758aff1c6e1daa2d0c8f902ea2cec29e85330b420a5c4808ac892230ef420e49018b06161459d83a1031a14cc29d84bd03fe244448089cb03e22dd24e5c28316662c0416d805292032cec0ff898d13962c244808b7a931b15fc4c6891e939712a45e08b1112030e3c2788900931b24d41b988fe92232f6403d85e6899b133457589ca899b14cc29d84bd0afe13345c18b7716fa2e0420c84a3123d13362bf84cd123e24445e38e031791133620c841b17c22f1c49a88c7099a0b0470e45a18a6605d4027820d002e003459d853d0b4206323b5c76b05ae1db24bcc00f15fa168c57b48f982ea013c1068b3b001e161429e85330b060e845ac83b1075e26345a58b45168e2b3c59e8b49160625e41c78297164a0a0c1f888f8931b05d45ac83af02ea013c1068b3b031a25e44c68ac9979601ec589498d9c5a14cc29e82971676013c104898d0832272e12088d4931b2f4403d8b1692bf160c2c283a10afe2cd45998b01071e257c16d88fa92f3005c006853d0a6616860f8828f01c506360078af300f62b220bac98d02ea08142d0818d0afe25e45e785a31b3e2f324bcc2c3068614f429982970afe272c59f8b6312f2381c267828317052d8e1a189cb0afe11645754b5b83e22cb259fc53d0a660a5c1a183ad1c86173657585cd11aa168c1718bbc95d7106459a828316f9272e161857f1186232420c84cf1c3e2f820c6c53302ea14ec25e85a1040a14f44c68297058606345bc8b31179e376414188c6831b16840ba82050a7a14cc4c6829703191e0e3b582d90f0506361618aeb031a14cc29d84bd165e2e0c26789cb16ea0b8c4a54b2f85062cbc59b8e071c1d2bae161818d15d62c565bd808516a52bae1418b27010a2cca0c6c5330a7612f446488c7099e0632460c00f15b62b347128afc8b4305d4102853d0a66263414b857f17162dc45948b97050610546cf8df4882b2e5c2bf853b0a662e2425e8b15118e247c49a82c10836167c70641758a7a14cc4c68297001e16142c18aeb024e2d1c5678b3d167e2c945a4803b050610541d7807300962d6c0ba4415967a2c94141812709a215fc7168b4516960fc446089110b420afc20a4aeb931a2bac5b18041075e371c29e8533052e16142c1807300960e842bf82c30d021ab435a86a5166a0dcc1418b7896c714f429982971c5a2d8c7168de7058637345ed8b3517862de45df8bcd05060fc44604bdb91aa05f47144bc3966a10645be8bc3050623041f7810117b537362c2858108d238a472084191c5d2d8e29e8533052e003c2bf8adb159a358471a4aeb8a7a14cc14b800f0b0a15fc2c18add17162dc4594803b05062bac1d7807300961a643478b5b87420dcc3444aeb965215fc7168b8917220fc420c8910931b37344c6820492c70b0c4b184cf0b46384a4b1c5330a7612f45e48be10832258a4c6cdcd1c762bac076898c92c3133c4b0498d9c82373471d8e431b8e111c161898d1c2237524c6c2c30a6614ec25e8b63099e26340428b5309522d6a5b1c08516c5390e4b589778b02161423489771c0b2d840428bd092ef106472249638afe0b0c2d1896312ed2bae007857f0a7614cc56d8aef15fa0b0c26789791ac2371c25e8e0f15d5373671d803d001e390c7028de700e6371c0768acf001e))) (q (q (ReplayFast.packedGroup 6 0x48a094c04d02510bbe2bf843085db01041ac42e786de014a142c5611b1d08261818d7483a300fc6a9400f801e2bba0a7c5ad0a3105360a7859b0299072e16684e5045905d60ba8131025e316a0bacc6d026632620b6c4e50735050614189d6825701041ad412782ba116207fc45f02ba115a06ac58d0b360ba2044c2ef0b1e0b9a041c61b0ba5014e044805302b236f404180d500f22c3a06ac16d01062e62044c16d02e9020e0b6805301062e6c04481591b7a01e4589408980a605b41b08083841207a40f780ff0b02161c1768da90a7a14cc14b8113024e23541ba83550112020c5ab8b5316a20a0c6e98dcb0bc6182c2dd807916de022c0e840839b520a140a0808281130d54026857f0256022404b80d516a62d4458f82830306008c0e5841580021f942f140d58afe013409580971b52020e0418b7316422d9c5a681831b6203521aacda9164e020c5954209841205646de800f1bc62b82104c00f1bbe2b8206ac08b01a905b6007816d03ca079c572420580320cfa0e8c023000105b60298da90a7a14cc14b820902b236f408981271b5205b40e8820502b205dc6da416d85c607c40b642058226049c2c2858307422b2410288d483a3074459642c1801e2b920b6c8d5001e16142c18adb15de2b341418373074205b2104c053022636a429e8533052e049c2c385811c7a07c417582c1167616142c183a104110b0671e81f10b0e160417580531b5214f42998297175a23546d48113024e16142c18373170e2cb40e8816d074205045ba8dab0bc6182c2e780d501162c7c0428b22841323545d68373165a07440b6420586e605b20e8c28316e905b625e88d080a7003c029816d159e07a45a1418d849e149a0b6c16d00a6065c2c385810b06063410282c3041207a40f1822d175a0b0428c8deb06aa16042c1851902ba14cc29d8dc709662ef45d8850303a10d565d28e0917522e7c27f899285830b0c2bf8b99176a10643f5821116d1082610282c3031a014c0cb800f04120b041aa81e115c90d560078ae10b0e15fc2c18ad7045a1682160c00f1bd63582104c00f15c22bbc2c0858315fa14543b5420580a6065c0078add03d22e1a0c6c05303ce003c0f28ae482db16042c3818d05da014c0cb858302da2e6c5ae8b8b05be0b0c4a582091bd610545e741d381ba029a0b6c20500a606342c0858705da074c0cb816d03c6161c2c1822d0582373c2c3858502a215fc2c080fb0f0905b60b68e3f05862e845b082df0ae90b061428b5700f22c12142c08300ee2c32102c053031a16042c382ed03a6160c3f683b11c6607640f488da83a7065c0078ae1040a37ac142418d80a6079c71e4053831a014c0078acf01fe2d0a073c3b109f1014e007818d06aa039c029818d0a560b040e980871761074e0c6800f03a603fc56d41d380a6039c0c681d30b02160c28a841b02ba14ac160859f0a7614cc25a8dc7178e179a2cfc53b0a6612d46e28dc085830b045cc44bd85ae12f2295c5cd1779106e2c085830a2a161c29d853305d2178416084b51b8a0a8420d82db1bba074220dc901126d0b062c085830a2a003c295853b0a662b845b98b9f03de2d9c25a8499174a129427f81d115762a7c160859f090a106c293476b801e2b7457982c3099e1fe22f0cba9010e2f620e9c0e712d617840c680e700a6074c55085a316fa14ec29985810b06144425a8bdd0a0212946e085e785ae07420e9c00f15fa074c5f045e18b02014c2c382e9031a039c2e68df10b9a2a8429d85330b02160c1508511096a168c5ee8501094a28fc0e845cd801e03fc57e45a184221faa2bac57f128e252c20c84cf17c11056276851512990a160078afd15ba2b4c26782c31c41039e02980e7009e0834006828500e60ebc29d85330b02160c28c8e4a86c32e6c0418b5c86af26fc16b897481cf039c142c07109f216040298da281cf014c0738285001e0d5657780ff17590a165c582c31736161c2bf858105da2d7416f8e17041315fc4a38dfb17990816007857f15ba2b845698d61058637e2073c05301ce063470c820505860a141048bd0850b16142c084190202118c7144209810e2e82102cb9103a7106407f85870a7a14cc2c0828f05d223520c6c05302eb05d45cf808316bd05d6043808516ad05b62c0858508d215fc5c28b5517220b7c20c89be81cf003c579808715c1014e073805302da08145a78b3b160601dc2d18e0082db2d2403d808516062ce40b58071117a13e2029c053001e2bbc0f88bac80a7039c0348355041a006c2c38585050a057459d8153044207fc29e853303a60a5c0b6820900e201b4295853b0b02160c0c683a10a1e12d424c835706c215d420a898d05b605d41418b7b00a62c2220ac5810b06143c5ec8b1b17ca0e3c520435581ce0a1429e853303a60a5c0b682090b4214ec29985810b06143c25a85e1058625842c1858517062cdc14184bd07360d7c45d42858a7a14cc0e9829702da08241a180e702ca0a140ff8b3b068614ec29984b50bcd0a1614282c30b9a15fc46488c3099e369a0e9c0e702c6056c0b682090686161c2c285810b0625e40e9841516760e840a981f105d638dc1aa441592ee1dea0e9c53d0a6639220b6c0e700e201a427d84f9094205b45bc84151662024c141876b030e36fc0e9476b9b862e2a20ac15b1c8105b6073807109f2) (ReplayFast.packedGroup 6 0xaa41aa4bcb8a42123a5e4c47309152f1e21f846897870a7458a4bc18aa215b25dfc47708612b3624b843100722b325dec25d017e09ea5dac01d1ab202ec1f14bb1863e0cbc00e4bad856201240864205800e08125d4c4031575019e0198066974b0edc2934ba18ac22dba5cfc05505920adc025804f17370904118858b05d12d7e054826c89a3105c02a41c18096013c27181c10465105e025804f048206d411542ef8b56101c1aa4281809601340bb814c80ab01545af86bb17360adc3408b350d6e155c0358051009e013435a84f909da32c468b8d3b199216942688281088e105c1db82ef0d592e6e12382b700aa02240be86ae973301240fe4b5f80aa0adc2d58b9116be0d6a5cbc4f10d692d7e035856116be114435486b317021ad427d84f11a8d2e462068b00971f157423a852697170b1c13a4b89842e31da5c2c051009a10e42164b838ac20d6a02ac2db00a92e06224872096fb0adc5b7c5ab06b52d7e035806900a2013429b845705dd015634980550d3a0adc5af8b4b0c4604545be864096bf16ac15b8051009a1a3c219842f0a6e0fce206835480ab0adc028804d16be2dbc16d86230d262e0434580550d1e10cc216842f0d1a111c1db85370a7e15541fc83f30b4a15b41a184a309d212cc34b4055822a012c027804d0d32080402a8c5e96bb10f45ae4b8196861a3c08a8b7d809e013465f82010d312dee0be82f096f305f41754b77862a122a5b7cb4b16de1a4a5bac31507a52dce26d859c96e311141d04b6f84aa012c0268177029a02a4061826b0ce12da6165804b009a110c0bb815296cf01645b1c23704352d8664b8c8f026231625afc641056e2cd42ab857107ee194c0be810f0092191a5aec4dd169d2d6e1ff837496b3155c2b74b57837208aa5aac2c90096013c1228b4096a709341354b4b8596012c0268b4a96a306a45b24b4f80a2012c1d04b4d88e6123259fc04f167e2d34098813319292d3659f804b009e315c0978c66969710fc0bd81529693150413d4b4786e6134a5a1c051009a10d45a14b45815209aa5a1c3c3085d2ce61668b389683137c1184b3f8096013c0268c5f196a04d46464b3d85aa1a2259dc24104612ce60da8232966f012c026843f02f2054a59ac01100d2038a581c2c916052cce1dd83d4966300cc031419d833a067c2a24b2f82ba01ca596c4c51445287626184c114392cae2778a2a965311cc2474b279942328c2678c9e822f024c08b40b5804a02d2592c43902a92c8e01c801c9643061410a8202963f11f458dc5650a892c5e0af809d01c52c5612c82cf04ed0e5e02c83969627146c2d242298452018a588c44500ba055a587c40d09392c360be843b08d92c2e2388526961311c42464b05881a10fc2334b0384820bc2580c2b909312bfe0da827495fb032c157827695ef16ac2ce4af388761672577c43b06e92bae04b812295cb0c3c1e94ae18a7e10c256ec30f07b12b6e1e18d9695af0f0c1ba4ad38a46123a1a0c4db0a310cde19b800b06812b3e0198399159b0bf419c4ac99b0a14d424b4abb886a0f0c1f14aa187860d8254fc05d074928fe27485a493af06f413c49cb8b5e091c2884993837a07f24c6c32b07c925e62a887ec92ef0b1c0de827c92eb16c4231496b88c6258e0ae8d7092c316b42ce495f809204424a6c5ad08d9252e22385a4928f14fc24b843100720bfc19c493784b209e249ac4c50add247e1fc83d4920305ec17548fb88f6007247cc5990b1e143a46dc04906d923562a88570919316bc12382f0918f0f5428e8570918711ec23c801c91830f0c21448bd856e02223fcc5550ae105be0b780728fdb0fdc2b847eb818a0f8a09cc0b102711f961fc85708f0b06f413a477b849e0b123b5c2ad04f9187612082e88c3711cc26c4619886e10ba30bc2fb06ba35ea30ac03300c1184e1c2838905fa35a2306c433087a049400380608c1700a4030460782be0274091446b88161196235858d08c9181624c849d02fd064e2a28193003a11e40e345fd854e038a2f7c1231b6602942144305860e0c142a24141850636c40a045ed8b3e0ce22f3c53506b5178e12c82748bc30bcc1a245db812a038a2e9c59f0679173e1d6812a8b9b0eb46bd45bb9aee140a2dcc2fb067102d61e880b48b6f0bec095422f875e01ca115c22f0b3208aa0a5c14b00bd16d600b809f04ee071a2d0c2fb0679167e18082ff0a8916161268268852b169c6b2428d851a14e414a43478bfa0d1a1e0c3bf078115f62a38d66897b186425e457b8bde18522bcc5ef0c1915de2f786068aeb182c30942578c2e095a299c6170c0914ae30b85da893f187424f42578bda095a000c5bb0001140e2dc8000897b16dc000449f8b6a000224ec5470af9126e2a38d6a8933151c6b6438180a20e02033c04b00cd018e0258062892f152424c42798a9a09e213dc54d04f50e0e0288382870f01441c341dd807e0772106c04f0419081e02782068417013c10543e38a960f8a215c57f085510b62bf842c885f15fc21744298afe10a2071c03d01c50186025806080bf012c02f406580960192218c549092d106e2a4849e87d3152424d43e78a9212721f2c54b07d10f862a583e486eb152c1f043618a960f9a13bc54d04ed09f62a6827c84eb153413a435b8a8e15da1acc5470af50d562a38578824b01340924123809a)) (q (ReplayFast.packedGroup 6 0x10141f24c859a6e34a41c88c849e4f15940ec847709693c961b98ea69bb311246ec4f238152386a790c4b9096a3c7e1d78d7a9cbf138472f4f1d8892169278dc4e106622efa78cc40f09353c5e11d850a9e2b068c789c47707d13c4619884e11e050e1e17e83869e1f06c46ac4f0d8aaa15ba785c4e108613c262038b009e0f165c2874f058aca11fc2a24a7f889229fa781c47b08613c066ad883695c303145704eff87ee15b277ec0a916a53bee23d81b1092d32c665885709df311ec0d984969def082425b4ef5861e2ca2779c40507c53bc65a98d5b01520fdc1f14eef806a0d82719c4db1c653a8e26d8ea29ddb16bc6cc451589be1452775c4db1c660e1a774c513096e079c1b54ee7877a294a772c3bb1dc70ee453b4bc782f22f1a569cad304d13b8627885590b493b7e2248a789dbb39b446a4edb8352355a76cc1ff04653b5e09983949dab0c541eb4ed387ee0daa768c5290a5a12ca767c43d08c53a6e29c8541096520ce74d88329d9b14941364ecb848e144a764c40f160123ee20d8497066623ea763c24705d137d62d78df49d8b0c3c46d4ec38aca0a4a760c3f913f13afe23b8e938aca3a4a6fac2471be93af60d48e149d77169c75a4eb982ce0b8275ac5631d693ade1fc888e9d6b0aa41ad4eb3879e09aa6c7c4091b1d3ac61fc89149d5f06a42c24cc9999223541e88b289d5b0c5430d8395042a36fa5eec30917b93aae25d84b703be144a754c1a309753a366ce826f04d612247464ea788ea13c42694ea5875623e2751c5a70a1d3a860d48dbe9d3f0edc1eb4e9d80b2087274dc3151d3301641ca4e97849a326a74ac5530ae13a4e0ec84b89d23090c73d4e8f816237da746c52507ad3a2e73c88d489030c2c2404c9b834609a262ecc93193604c462e4e898b5e1462743c04903ed37de6fb83d69d0b0c541ec4e838162231a740c3b916e939fe18183a7070539f61d584fa9cf706e41164e7987f21eaa701c5ab1c0539de26288729b1b158c6c64e758756144a739c449194539c620184669cdf02a41074e6d87f229e2735c243046939a60bd85b1178d399e0b580729ccb16b42874a9f861e2a7a72dc0b1041d38ce1858e5a833f067c7194e6387f227fa730c4c31b39397e1938bbe9cbb15442b883f9112d395e72b88d4824b057c04e81249cb70bf42184e59875613e272bc3f9112939561938e109c9b11dc7264e5388e212fc2454e5181620eec1eb4e0984823822725ce4b14dd393e0ee81f89c9b15842594e4b89de29a2724c85505b220da723c4ed09e2288a15dc17105760baa722c4ed09e22ac2721c4ed09e229aa720c4ed09e222ba71fc44914f538f6058813a9c5f0ee47174e3b8b5a11a271cc2450a31247e1dc891e9b8b37140874af78a8e2bda4b8c2d712e138de2768ca2947f156c51f4e359b6a289a719c191092d38c61fc87f89c5f02c448f4e2d81622d4a714c0b107a938960e183e69c470c9c1b34e218a4609aa70fc7cd016229ca28ac2450a2938765a986909c37068c1374e19816209aa70bc4ef19453856058826e9c270a8c1464e118372106a707c79f1c1b13143ce4e09837208d2703c2b703f5381602481089c0709041648dee9c0302c41ec4dff82b205fa6fdc2430a3137e61ea8df78a4a09aa2dac0950b69369e2608da686ef0bd41bb43f58aaa0fd2582c17916092cb62608b2c8c1b10fc3064df589ba14625adc43b16b5365e0b08d96953f111454f42ef85760bba57ec2c715f937c625f8b0892ef0ab44bb457d8b5215f2052c1610149070616681c09787030c5e14ded870a0e0c1e182fd06c137ae02483669bd3165c2c58ddc9bcf0eb40394de588ea13626f1c3ad0c2d377e0be84669bbb0ffc2314ddb857a35926ecc55b0b49375e15e835a9bab0c3c1b34dd38ac22df26e6c5650526372e2a084b89b8f09a429283d29b8b176c0884dc3806a03424c2c4c5098626126e0c4c509862ae26dfc31516510fd61fc83b907e936f621d83e2948b2c2424684731489244622489109b6b13bc2768a209b6721b44f680b10f2d292653683151491287625f84c51449109650f8a1d1431029605284249b630f0c2154dab88fe007228ac5af0a2906760ce820c856b169c15a835a996b10fc16885ad1969063e0c781dc9b5300cc02f4da78aa615ba381c70307f21c4a6d1c24d0a4d366e25481cc8bbf177c0e64d97884e04921e6c3cd0a8935d66a38d37099e34526b6cabb067135ae11d82e09acf07ac24b4d61886e0e820c3c187093d354e220833115c32b841b045d189b62efa2bcc44b0af2174269dc10302ad33260d4826e996b137c2ce42e7859208d2007c2e7001d32c628f826a897711dc24b44b7897614d425b4ca38aa2169254fc4e5153d32861dd83d2993f03440834beb993e2fac0998c02993f04d40978be899330aa462d4c9789b610c264ac563054a2dba647c4e30b393236020803b06d531b627c84ba98cf156427785a498b700fc01e828c96230b445884c59849a0ee47054c57887216722ffc477097117ce29f854303410dde1c68377063217cc2ff4be5899e1ad25f0c39907030bf41c04425884a368208dc4190235036604980d897bb0c2c2a24517806e0cec19f83df06d5144e289858b0a2d2f6e05080e297b30dbc269441f822a107a5e8c05902752f3e2628d9c979b0f1419d43558ac6) (ReplayFast.packedGroup 6 0x3b0426d811f1c6614642a489471e063cfc20d843108f23ee429d85350a82082c1538c5b1fe202dc00e804b19053fc61538c5b0b1e163479581931f8303741484fb98346053c8094faf9f5e042a719c4db023e106c0f581df086214d42a0828f09b6047c79f8063083607ac0f6843108f2068c78185d1202616b471980b7032a3b8e27d850e9c6705e46d0c14d162e041a566c06908ad047e80a84db023e053a4c3c5511f71050e2238466823f405408f83f71f81047e80a8b31130e2b3421f8d7f061e136c1538c5b1b420ce400a84791c66125c0d181ed023e050c771411f82f2047a6d0c179000a00b401b811f820e053406f811f1b41261e21f84db0a92261a566d0151afe136c4a385491fe206fc24981b103da077c19c8acd04c6003c17d90170a893f062d68fc0a02f153c21f8567096e13a40bc894b1c753fc65988247202a136c2a484970a76150429a85ed005a00dc0bc814d162e04241fb901c823f10fc08f8073089a38ea771c8d51fe23b8c1e95015a02a405c5989021036208341538ec11907104464188d5104d408626d85190b02152424b85410a6a17b4016901f854e07f280bd0151662405a80cc4db097611dc0ec901b037e16e280bd01903da07ac2089016a033136c2a484970a76150429a85ed005a406280ad01f202a152426d84bb092e14ec2a0853508f617b401681dd03ed3fe62b88ff8a03f091c760901d91aa3f1c4d3501b8aca12e280cc411054e405e7608c46a02b068c809c86b0b0a23aa808c8d51fed403e33185850d092ef619a8bbc9aeb35d47ff500d87860f1c6d0500b8886031479550098a8214d4147500789b6143475550058a1e0ec427d49878b5a05e44b089870afe01c41c2c38500a5400e23d8ce4963f083411940a5818a05e42018467029a02941f142ff84b22c7a0a1c03702860ce417f842e9a4726641fc899a9a2703145d44ce589b6125a5c4cd0b17123392641cd131a46084c6414e7580a2400a731ce331cea0e2268ec5371e4134260908e62930f16744c381529997115c2164cb39966342466585cb1a392a36100821894ef08043bd4a3794ee28dc546500385fa0072800c4db0a1d3ffe4bd8ffd85b624827fdc08b01ad3f867f087d69ff322945b289829fef29fc54c4ff596ca25ea6bacfc714fe35d44ec4fb98ab63ee2693c2010439338667082df1a4d34fe21c8ff48b4734fc2d18d429feb0f2c0908fc31ea610ba771cee71dc53f0e21c8fc308560e0c09081949fe73b9c7718a589fe325a45b2888c9fdf159466385449fdb3f1c4704feb85ae22ea7f4c2fb1a3d3f9e1e18fc29fcb26d416b89689fc70a4c05085449fc3214c10088b49fbf125c2a082749a3f096c12e801c977b0b3c1918bbc998f097c6634d1582c6043a663c261003932b668a8cff195a172c6634ccd9a3e0b0c6664fdd8b4a15644c88fdb85ae27525dec0cd177923864a782db11c13f6600e8fdb1fb20eca7edc01d00e605ac08e81509fb311447ebc121085d3f562288fd508ad2ef65de827b04b600727eac11f02d605420cfc4db033e08327e9c4431ab2007405e83e292c310fc4b04fd185b20b5c4624b7180ba2dc2623cc4700ea320a7e7c0c304f93f362a1828e9bfb0b5c6fe4fcb82f2119252ac5591271293e527844914a93f264a182db11a53f1e16c82d71199026e0b1828c8133026404d85449a77110c69d83e29f8b054c07c81549f8710e42144e63879610aa6b7c1b9046527de0bc846a8c270eb41b543799ade184c1bc8d7293e3398c4f849e993d20fe44fb4fc1887e3eca7dfc43f0b6216ca7decb1702a13eee26084c5115d3ee62ac8a889f6f0e6c0314fb58a6e1faa7d9c17908d93ec617d82ec9f5f07bc0844a3786e628da7d6c2ad11913eae7c582749f530c544f24fa7881625327d2c835035222da7d1c44708c53e860248f9f88160db26ecc4ed1bb13e6e2b08f9a9f3b10342364f9b8b5210246c2425784ae140a7c0cb2914e13b9e1dd8ee69cdb12fc2758f8094b739b452d4f9988ea13527cbcd5b12293e5618783929f270fdc6ad4dab88fa36aa7c8c4dd064a0e6a7c7c1a909193d3e23f8f4e9e0b3c1400e4f8389da3e0a763c5af1d8d3e3602482a703f13dee0d4826f04d202a42918f7b06c13e2e0d781bb00393e262b281d908fa0d3c25c4f87856e232276ecedd14b53e162608b089f0713147c0cb4d0a1208440774b1396261352756c3731d593dfe15983589efb0af41ac4f7b861e123a7bcc55b1ea93dde27680ef88e61352074c0e901de05427bac3251a5108be020822e9c1709341de8e0a9ee714640f683669e633cc42174f718aa2297c2b84f6f87520e123c2c2b30f093db61878f6b837a0fa27b4c5c50bf13d9e15c88c89ecb162c6eb4f63976210c27b0c55913f93d7e2758f5d847614227adc32f07d13d6610a83949eaf092c64d4f5589da16927a9c3a907053d466ad88449d673acc5c74f4f83ae12e27a6c4db09753d2e26d841a9e930adc0884f478012006c19c4f458ae214741e94b1b8a922c6a7a1c37307252c6e23b8b1a9e833b0446a4f3f837e106a79ec5570aa62422760c9eb1d82285a79dcd7b096d3ce622180c51e6f2cc40aa4f3588921072799c47509d61352798c3a908ad3cbe27c84b29e5b162c24b4f2b809a012c0aa4f298aaa155c4894d3783c20d6a694c443018a)))) (q (q (ReplayFast.packedGroup 6 0x366c3de8d9d1cc213143dc84bb0f6d366e6e982b916de1ee429c8535148e125c3b387b7035212fc6744d878346377c3dc8e090f76361c3de8da70f6e06f46cd4d87848e068c6d88d869c13377c3dc81a31cc21ef47048df10f6d38260d181bd0ece32546f7c5850eed377e6e987bd1b3a235477687bb098a1e543db8bbf0656373673c87a29b630b1c6cdc78716ca1d9a6bac2470b5e37ba69dc2c9048235d43db8d871a761ef26c3c2b90b560ba269dcd9d098a34ea6bac241059206e41168d090f7a367424b84770f72130c69dce890f7534266e982b9192a07440fa4ce1854632b60bb808899570a646c94c998532178a646c473195a12323f5c58f0b1a03147ea415982b2048a281c2f5004e140a39cc3ed1ff51cc61f785e0868b0bdc1a2409d813a365a179c2f307a20c62396c4351b611c4e0e381f68e073234376434783060d1a370c4430fd51b2622180c51de51a462028aba8cdf13a4651406f886a3bc2036c7130dc21cc40368cab0d2101b6337806f00da115c141866f0e060adc3644703808200fc67b83f119fd1b8664c87390aaa15bc64c87390dc2130439687f900760fdc3818cb386560db2337c66f07ee32ca655c041007e00f41538dcc8cdf326439c855519560adc15382b10d2219bc1268cb30e062d1464c86e10e7201b4020803f007a00ec084817f08860f8c4c685370a7e1cb46f984b90e6132ce64c87f90e7132ae64c8739007a32cc3818caa996700f401d810d0152032c3378c5b1c39326664c86910dc23b24364c2d90d9132b607781a303fe08b2641c4db188f0cac5df4bb58592382215dc5ab05752c361678fce960b0b1c7d64aff88823e42570c4db1e7d2b5e2718e10959f16a458248e188723422350c4e31df11a3621a8ad687e7158c2d482ab07e50e7e2d88b0c873b0e7c2cb839c868f12a41a38d9a8b4706e425d450d859a2bfa1efc4311df62ec21edc03706710e8e071825d04ed04862018dbc823b100c6ef40db80e213e204fc4db013e0b3c0de82b11fbd027e26d809f01b60b4402e81b91cd5036e04f84450242067c08e86a101b5047626d85ad0a1e174473e839a81b7136c04f844502422d741998efb0642007426d85ad0a32143c0bc80b71c7635c41d8811d01b60f6c27d84bb08ee077c790437b809601441d14145809a01442174121813e111426d812106622b82090c6e109b6048421884790a8214fc77d809f033e0ccc22283a50096007405b8ec107be02dc26d8445074a106c04e813d08223eba090c09f0666136c77d83210a1a14fc2a08145024239d400e804d0c31048622280b71a120484053842f01b60dec22b41458a1a11dc26d8efb025a0514034806b09f611542088ec10d1a0a9c2d1468d80d201ac22a804d04162cd40ee8cb317021a3416d86a8828b3b040a2449381ba0a4a0a2c4db013e1434249832111f602dc2a0853f033e05141efc0a701ba23547f6414589b6027c2868493064223ec23b85350a8214ec29f819f0666111477d8549013a0f7c1d08145027a167447082a70521238605b845105da311c20888d51fee338447043df816e027c190819f088a2b3c73183df046e055c0b382e11339143626d850d092d2586137854f87b219a2286c1a310d62d944aa43df9d4a0e221edc5370a72029a199c4db06663cfa0cfc4db1dd9027e26d809f05a2067c748419388ee04fe2b281d91e41047e23c8323086103fe20d849708f20ce2052c2d71095027e04f84db029e027c26d8efb014a02f62c78518814b152426d811f0886027c744900b0d4214642c080a31ab2029420d843106c2150429a80bd0325029626d811f013e3a2480586a101460c8c7e9809f023e0c8c2a484db088614642c080a300c60fdc1ed83df02ae040469d81fb03fa00fc0d184931b0e153c7fc40a389b60cd479f409f823e136c04f85d1097611dc19181df0146110c7da8f208147028c2c7809f0ba22cc408f8443014a027c2e8811f07be0f6c05184db097607ac0ef81ed0362068c5988335064611dc6d7812d1e4214e42b2900f1b4204fc07880a7032a007407f8b43195a2e0438a40a389b6027c25d81ed03d60b040ef81b10ba2047c19a832308ee36bc12384430a922584805859d0a1a401c25a8f3b1dee01041d6854f0aca3f4c7f383f70ae235d204fc4db013e320c598811f0886028c5da4c83883610c40ef81eb20112ed604f8daf023e320c47c80c517691a8635e82d70d41320e19a832309b601ac0378cc719060c8c19a8f3903290a5e0f282969e730a9c781c0dd1dd523e627d88f89dd70a340ef84971c67150429a8290976b0cd41918daf20160a9c1768c5b198e2ed4641c47b036207540d04bb588860cd4598815720160c8c26d8549176a00746ac81011a7e0b04775859d188f14347ec409f823e110c64181bf00c6027c051c5ad0149027e08f844309b62b8408f83231906068c80781eb03da06c40df80c5013e0fdc7e98b350219027e08f8c83037e018c0f581ed013e0f6c623409f89b6152408f8c83037e06c40f681eb0582068c80783230926159c6c3858f200a077c6d7812d0a8a3f0c13180a3013e40446564d87a0163ce400e8d591b0d320e08f844309b6106c24b8b310a7e11ec0ee80c519060f8c2c783f7014a091c46a8fc7138d320e22180c507c634ec0ab810103f1047e26d8e33029e) (q (ReplayFast.packedGroup 6 0x13ec07b8117094e1a5c16d86b2822f30942678c2e81ef004c0ee805117fe30ac65b82830d2d03660358c6c812710640258b9b18622cd406c809317ce01ec60040d980d601a46268b4301b203dc22b804f00a230e40258bef002a00147cd833d072230d207bcc4d168601440258015000a01341618be9181a2b347cd833d0722302206cc06b00d2115c7cd86a2812730c45f28b350942012c027804d01262fdc6088c3b058603642fc85d5022e01dc0998c1b01ee2fe206cc0511bc2314a049c4a100a2013c02683f10126303461c82c3069201440278c3900962fd42fc8dd1164201e461181eb187d024e250804b009a0d2c2fc85d501b235e45f482c30126046a06cc34b0bf635dc1f8804f009a301404980d905b62f526bcc4a1009a35e403d8c0e87230e741c886d6959b01ac5664d7981260fc46bc834a97cb1584035806900a201341ad8b6f0b1a16a42d384f908ae10b46198051009a31445c08c53182231541618be498a337f43624c33809e30ca618c56105522fea5cdcb9b054e2e6c34e82b705b21b525cdcb9b0aca2fea5cdc69d05b21b54025804f00aa0b245cd461d859218725fdc1d9097215041474bd5809e01346028bfb18760d2c5ea811a983b196c3a782010d6d302e5f78c1d042e30c220ccfbb0832302c3a84c4d80d601a422c4c0b809e30dc0288c4d099e3144035873b09f2377c3774419809a302c0278c3700a2313403580690ac20af420c4fbb9f763f1c15e8fc29f8f1d1425f86ef0eaa1cec6efc015000a2d741b58ddf06cd3f0e0268c0b009e30dc0288c4d00d601a47e1841986b616342d485a709f2115c2168c510832133c3934fc380d6004c2b184fb03ba30a662884a518513eee3a682bd18853ee603584f9050a13ea712c04f186e01446268c51099e1d44726874691f7138447d4dfb8b1e16646fd478b8a6a14e43c5480980320f2430c88090851094e27183351c4902ae12980ab04d53ed67838462910322044464faf96aa0152455c5890b221462453cfbb114e130c4554881862a22027d6c08100fe2e720c4c183031209a27c8c52304d13e164f580b10f291aae35580448be317dc2f84f3987320cfa769c0491da53cb600a812a9e1f164c2c484629df305f47c34ef78f7a02c45304ef380e216242c88d709ddb27b426289f29d4b15242a3854b14ce29cc25f8a6c9d1705dc7a44e7983462d92735c5490a9639ac26184c514c539ae2a4854b14ca398e2608a6a9c770d441b54e1d8b12164428783af06d525ae4b5894c85e700941794e1789d203ba646c2371919108e184842307110b9e0dc84e305cd37be0dc8de789c6125a6efc33f07fe0cea128c25104d535362cb859902a5313e01480628b47138c2d148159a9a20546274ddd89c2106a6c2c44306c1360e14d85e29a9b04d46274d3b8a6e3f320fac2a103b207d2683c44107c934162d484011b0925c64b889ba996f32dc68284a31a0d32de25384a51a9931ae35380b10cbd313e635812f18c120560998cb690271d1432e81a90cfd204637586e71c2e1bba407c2cb02a510666278419189920362ab855511cd202e09187dd800e1f72404c16102451ff6201846c8fbb006419d4787874e0c0c09545df85fa3d4a2ddc4db1395061e0c385de81af16ec06b4649819609f22f3c5e7102a192446a464b82ee0b2c7c346499016179c40a83f91012203421d87fd07ee1924325878710261314261880f102211dc195898d07d2360c0648f0e8f0f01242d6894d08c60dac0b98de68c1300e40e345e7857a179c2d4880c853f0a7c40a82b30b6a203c30485a7102612fc4088f190ff9182614f88150566179e6b2840f0ff916d615981bd0b6a09d42cc858f0bce125a2dac5390a823cb41ad429f853e1f742da88110982130c40787fd1026136c229832b0c110c0615883008b6b0a7c2da880f098a1e1c40947f39a3e007405c82768ecf35643b347878f0e1fcc64dc2c7055a3b1a3c3c2d90fb9182630488088f0b10ec2d68ddc8c13356c1fc880a8b6b192432581bd08ee0fa424b85990ffa0cbc18f8d1f056209d214fc609102a0a7c2b1835b0b1e178c6c980350f0e204c12c86490c961e1440784bf0ffa20447c481d91f1616d41494609962a2044261860910252c5614d893584b215940ec828e8f7706f423b878b84ea166424b4787853e36423b3c0cb080a0f82304cebb102a096415886490c960c0440784c110221ff42b281d91f12012414981f901ba3e2a180c4db037a3bec229849704f20c0401b80b900390c2e0668b14850f14fc215842f06163d4a06bc0d7050d0bfe2a682fe8897112c08c85d50c111d763c5875d0f7a32543bb82db0f0d1d763ae87b91a761d9c73087ba8ecf136c6d387b68ebb34ec49a878b1936137c12384db0eba1edc3b381fd00921e5264dc78b1a7624d43dd8dd30f7a326c3db879508ee0fa41958e8b0f45326e3de84c51b3a1ef249ac78b0346326c3db8ddf0f72374c3de85511bde24d43dd4def8b32162c26f82470eba0ba43b3c2a1055a1ddc75787669bbf37c43dd8e1d1f0a1ef46ef8ebb1bde1d9a70ec2b91b4e1ef264dc1bd0ece326c1278786993706f464d87669c1307642b2901b124e12d26efc599160a2dbc24c853901f209da6d8c1710111366e1638c989a7734ec3c54d87858e06f464c4d3b9a761d746c38eed0f76) (ReplayFast.packedGroup 6 0x137c59c4c1f8402306e028804b009e013402c8c7b18be0dcc08a86b4982318c43288b57167d30260de8f4c82eb0144025804d02ea302465c813518c530361ff894c9817302459f806b009601342678c5d04de068c7a684fa98130144025804d02ea32421b1c597065601ac00a8bbf02560d8a602c44106620dea5ffc0a917f309ac127826f0d663aa45664bf79962024a5fac0930cf6131426186730cca397c33a4bed81261ca4262872297d310ec1ff898c8d2f0014009869697cb09ac127826f03521ac25a0c3ff1b792cee04986cd098a1b4a566c0930d62131435b494b898213143a448139b0e1342371c09309821b9a34ec0930c6e130431a41178126196c26286548127045c049873a8d2f090c0e345f989ba143a20cc06b00d201440268cca8127024c03580150256024c0358015083235ea1a5c1b5049108c6118834a88331584173c40f1ef904c633486671d0a19ca08bc09300d6005408b8d7b1f3604aa08bc11702623b2c5cd4131822e13a45ae86ff0ea21c7c2ad813112221caa098c051009a10cc4a5842c822f045c098865d17360b24027869d00962cec3aa875109da01342cb84e309ca1d1437f8dad1c120dcc143872a82632e6c35d8751169618f43aa806b0096013c026820109da13e46608c7d026205f466a4117812601ac79640f7848637ec20c4093822e03dc17385f9022e03dc14d80930e9a1b546c382c70e8a12fc76387548bf3045c07b8acd05cf096414d85631d6a3634148858f01d6364a07bc11709a20d2c08b84d1046103665ab86508127045c04980f70566158406c835b03b216a435782318462204a049c0930086045c34e86bb053609640ec850d03f607e432e823703462a343a841178126010c03581170bf21b8c36a82e71682076434b8e27096d2d06049811705ce19742fc86e30daa1aec1508043000a004c3a68b41048e07f40e385bb0ea213a45dac4750e252d0604981170e9a0b9c32e86bb0eaa1d44399c47509d61c4e10084d485cf17e404981170dc61b541508043009609045aa82e703f61d543a281d9097e1d32371c093022e2b3234bc005002615940ec85ff0e2517e604981170d391066025804f16810e461648054822f045c07b8213022e08c616b8348822f045c07b806b0ac63ad41548ebb17f616a427c86cb0e6e08c416b86b28463012c02684ef00ea319208bc0f7022e084c6c6840f0d7d084e409869e822f045c0f4c2d70cbd045e02181171b1a0fcc20786e2822f03dc15e806b009e004c59a81170ac2077427d81f9034607a41c8823083d3161434b411780d2012c0088005009a0d641ad840d080e16342c78fc502fe327a082c58f06b503de64a8b9e81b315846c880d88127106408b80f7012607a42b18eb505523aec2d483590e66041403584f70096013c10985f90946346403d8c788bf3012c0278d0f00f231f2109cc1d0bf213bc10945f9881e191a109c04b009a17e4632821319852d5e35682010e4d17e616186ae84632d5c25284a319dd07a60498419020a045c07b804f0ea21d3432e81e90d760804153823083d3024c20c81050cba1d4435d820103d22f940f08c3283d3012c02781e90bf12d5e5ab8d1a8833045c07b806b009e106464a824704821d443a686bb09ee1d5432e820109d630f468d81e716af129c6784419822e03dc049804f08321d443a68b570486197435d8201176a079c0f88230976b01ac0278c37094613ec61e4b5788321d343a8806b00960044002804f009a13dc12487550382138c6f781b909d619fc35d823308361bbc2cd82d1064e0cac143863d01a21c4439580b1022a324a20cc04b009e3ad475d858b0b1e35bc124423199da129c688411781ee3afc04940f7812603dc23b81171bde015208bcb57083103de0498231176a01ac27d811701ee38925dac04b009e2fa42718bb51bde06e40f885350466163c1ad841897d307b40f880550492136c24b85351b2210625f3c4db1d112f96025804f18162f945f6821117e12f961098215183d2f5674b8496846308c4049411780d613ec00981dd022e30a25abc06b1c9a13e426d85a716ad045e253811696af11dc2b084b91a6e12ea118c23105ae0d24118c2310d3e08c4409c2db0d0508c6025804f00aa138c16482308d3b2e7c20cc6d50d3a0b5435d41058096013c5ab40938126204c0828418867714e46e54105820a01247d786870d460b5435f4105820a0cec15e8561093a2f9219dc561081a2f92082c005009a01a45be8015020a0d6c03585a900a2163422b842d0b162d3c02486d7067601440258c5117023212082c1051ef9204e4098ebb0ac63ad42d48bd517cb1ccc39b84bf0e5d204e3a288130eaa12fc3a6856517ab076406c481390262b3616b86ba90271d440358005009e004c36a824716aa1aec32e8201159a204c0e381f50e9a13ec2788ce6959b1b5404982c7160a03d465545f983c62e2220cc0490ddd024e20c80930bf21d343598c9505ae1b3a2fcc419000a004c2fc84bf159a1d545cd824705422d540fe81c7058e3b1a5cdc6bb05ae1b52566cc951d761b4c16b86b68bf31d143588c9505ae1b3220cc09301ee10622eac06b09f5045e03584fb022d0e46161834b8d3e0d2616c8680822f004c0ee80511856013c08b8c2f09461d1a07bc0f70d320b6c35a40f7966a004c0ee806b009e))) (q (q (ReplayFast.packedGroup 6 0x115c2eb823b0c32080468546198f761aca2ebc1c10f76195a22bc7bb0e8d105e3dd86ce8293204c08bc0931296309456687070cbe0abc16384d1082e1b4464c81170152068c02481d903f608dc48f8a8d0e3104c60a48457026202a430c81e90bae197e59d82d715991866025804d0d1619d40a680f71821115e03b84570cea2c1222bc07709a2096422b8da517d9115e028804d086e10b420c844702fa16c432f41498126052422b85d7184a0fe438d84c50e2d175e028804b09c2358222bc14903d3024c5f6872909861b7c72f872482931a2c5ae87208263014402581310d161c0456e839c826301dc0988597086e19b40de8bec8263012c0988bed09c20e9419386de826301440268619076e04c427083d5184904c6028804b1ac101de028804b002200140268077015205240f480d11a9a175c21c842f0a7e04c422b465f809a0144217853f0a6e024c2b4806b002a13346bd84f90966204222bc09308ae153c10786a707f21aa22a7c65f0cd1115e0498bf70cf6153c262830f086219ca098c0050022034421c8b8500d601a400a81311af63e9c22b464f8c9e024a098c0050022034421c804d00a2012c6a6842f0a7e024c345873f01522e1422381310a6e12cc2748ca301251cfe002801101a2012c026843900a210bc29f8d4d01520054187833f092e068c4b083f7129a231a098c68b012610c437180491f3e231c098820f0d5d1b8e37186e48cdb024c5f687290976130c39245d78cda01dc05485d683d301dc0548093168619b40f4872309821b7c392804904d60934137868f03461c56153869783b207e20f4cb4300ee02a433681e91c36189e26d8b4308360cac36f41e99686024c5f6872909861b7c392832b1e26068c136824f0d59052603b81e902f20524112c4190e4107a603b80a9002200140688b430bae19b203bc07703d208945a187150125089639f869702ce024c028804d02fa05e42d68433085a117c0268051085e0edc21684471686089431386690ce619ac333831507f20f4a313c0051686005419f8b3f0d861b3436286c10c4e0c541fc80b119492cfe17082370cdf19bc2894225809a0144217853f0a5e15fc26d84970682167411282d28e7f2d0c049873f0e1a38c438d473f81262d0c39f8715918e1fe438a4b258096013459248c78e0a0fe438a473f8d2e024c2618b4300d601440268179086613e4216842f050e111c22f83b70a6e1cfc46d830f118e18b42f283d2918f231c71b870a918f38c41eb80b10cd51cfe03580150dce35ec259470781261bac26286e48d2f01440258d610d1610dc2708acd083205f416b8b3a8d1710dc5ae84188ceb13745ae806900a2012c6fa83a1088a05fa267c05115fe1b7a0f4c1e90e4201dc33684cf00d601a42d684030876116423141e98cda1c040f486310162175e10786ac83d307a403b44cf82ce024c5f6872909861b7c39280491cbe11dc37a8def0ca202cc38080d90c6207a60bc872081b3016471e40b3880a32ca03bc093009601340a680770c622cfc0598bed0e52130c39284771bde0362059c077012602cc39184c10dbe1c9402483910d8e235416c83f70d1e0a9c08840b380ee19b405986df17d21c82059c04b009a053431887270bae1c0203bc04b009a053403b80b3099e188433c81e9167d197e1fc866a83d307a43308b550c7e080432f45d78162302a267c04b009a053404984cf0bae18dc74a85e5968618b41fc862e8baf024c025804d168601a400885d70e161c246058e95102a1b6c1fb82a70092038c08445d7812602c44638c0b0b7f0fe438c44cf8126012c026814d1e9a068c2678093168618e43858e830e6a0fdc219894c899f012c026814d168616fc60580b1102a0a9c2c2868a8167012c026814d1686024c059804b009a2d0c03b8093167e133c2eb80b1015e1c1c26086db0e1201241c88beb0d8601142de88150bca0a9c34585851d5e0b540d382028baf024c33984c10cea0e440f48660872300140098b551f0e091c0e381f50721133e04984cf168619a448f866a899f01dc5a18093099e1c1c5a984c10d161b6c38482a703b201240fd869703f1133e48f8e8d0e2d01de5a1804b009a0534049806b00ee30942eb84c50ce618d4267873e8baf012c026814d00d619ec3a784cf0c7501de5a1804b009a053403580770cf61d3c31d870d099f2cfc0ba80b1099e2fc203bcb43009601340a6809300d6130c03b84f70c6e1d1c3848675167e05d426780b118b901de03b86b51686024c025804d029a01dc2df8175167e133c2eb865f17de01ac025804d0d8602c45f8c4f918b92fbe35182b70092044420586ae8baf024c025804d029a11dc03b85bf05ba37bc12485d717ea199431f8667009208ec02c8c6900fa2fc2327c64d1c62193a2ebc09309862d0c3518c6b17f21abc2c58597099916fe5a180b3984618b203bc4771686012c026814d009e30ac31c86210c5a18a41278def0092187c100877b04d602cc05681190bae16fc0228c1700ee2fba615c477167e30ac1278b3f168637bc61782011c321c2a617cb431c321932615c6791bde080431f4c2986563c4a60dc65b183a306c37e4c0589c23012612c0930e1a1314383494b8126252c3a084c30e79252e4a58092984738c431746d1858e32ac268469f8c4e1b4436386c1183e1a7a59cc04b009e) (ReplayFast.packedGroup 6 0x1cba02ac6b1003e01dc02a86d1160a02a406181671b2a18d202ac6cd05ae1ac200fc09300aa252c383801f098a012402b82b1159a039459d814903b20b5434a414983f20d2c0fd40e580aa015c049801f098a1b440658c251c621c5a02bc0550e0e01244a580e516760adc02b81d9173d015e002801300ad039602a8093003e131433980550e0e024c00f84c50092252c07281a3159a0b5438a869481cb01545b28acc803f039433d86b7003e18ec0618bc305021a6c16a86d2803f039433d86b700aa0ac438380490126252c25080770096013c026811518c232fc603801f008a16f42ee8dc90e3632f471887f903b21c341fb8b3501962eb2072c0550e0e1d04024894b01ca18ec0ba870d029202a45a9869b054e076470d81f882eb024c0588e8c8293015438384050092052459d82b7022205f439b414980aa1c1c20280e501261d0402481491b7a0edc38d85550d6e093c5b284850a4d052616e8069002204c60bf8117822217f408440e580aa1d04025804d01ca05340bc873681cb015404980a9018a3a34612405783f607e412081c680ab01dc028804b009e0394098838b00aa1d3c32d83731836307431d8c7b022e19ec02b82171a1a09245a58736822f030c5e182810cbd015e02a8b650d6d015603b809301ca04c408b83730986015c0ba81c100aa0a8c0c68237029208045468d5f09b2068c27f846f1f2a0fa20a4c1490cad063604984c3031a08043238657043b01240f4c1d903f50706049805701ca04c408b817504920634100864e831b01dc1b98051009e357c2808d0c82eb1a9c71886a8829301ac02a84f91e4d045e08b807700ae1c2c0498149061e16fc650414988ee3dac789867903462d9435a413182621bec08b8e5f0dd104c609886eb0d6e04c404986fd09c201dc02b870d0776397c193874908a6154c23a818d02e904c60728093098604c40a481c103d21a8c72f86b283d3024c26181e9034601dc1008055151a08dc28084d508de148c78582c5064e045467086288383052404980e50262130c36b86f9056e01240e081a300aa1a940ec8b1d1519070604986d700920adc26186f901ca07e40ec80548293024c0728131098609240e0823b02921a2c54682d5034607a420b868883d313846ee84bb064e1b9a098c093098604c432b41c18d821b3c72f86be8293024c02b81490de238c43794149812601dc0ba82e102ce130c02b804b009a13840a48bff0299052603580510022001402780d1029213dc384863701622c9a0a4c4770292397c78586db061e39420bacbf50ccd05263148e5f0c5504c62f38e5f0c8d039602b80930096013c0e084e3029206e46f782330976106c23782d1061e0c9c08b80e50dfa130c37c411781261d3c261874681cb01dc1b984d3072613fc33d870d0d6e396c31d405781ca015c08b80b30d7d045e15b80b316d21ba403b8c050dae0dcc323862900a2012c02c8c8080af015c072c0b30291015e07280c501520b7402b8c0500ee0144025804f0492045c33d86fd0e9e196c31d837300b231fc63d821104dd045e04980770986045c31f86470cae09bc1958f14822f301411d811704de083c0d186a318521aca08bc051009619e4333862106e6016463f40e580960134098814901ca045c0a681671ad61baa08bc1310292045c314414981261bac26185a30dcd045e03b8131180a0394375823b022d04c620283631319045e36b86e905c20dcc0b3817481cb191c059c0490165015e60280770826070406586d108ae092433a868b01ca045c02b82d50c81045e34f864481cb0b3c2218f2a80af015c2eb407780ee03945a180cb0d5a1b44363811703d22fb439481c108ae1c9c328824900ad045e03b80e51686032c04984cf0dea045c32882b102621c8c26086df0e4a10140248bad16ae2cd45e181d90c622d9c0fd413181ca01dc0de8626822f2ce403b40e580ee045c59c814901ca190c32240e58292024c03b8131022e19bc10e82370d1e089415880930c32179402c80e48bcb179431686250c72356c5468623034624dc054891f0c5d186637886fb0d4a2a3416a81a30d1224dc054891f0de5039604982b100a2013410d821f03461a4c219842d085e0b6422385370a861a04651827905220a3c16b80e503b22e5c30c8fa70dc51a4e10f81a30436014402686931b0624dc2cd80a9085e231c1db83d50e091a4e34082d50d5d1a0634c82010d011a3e03b81310cde087411b86f50c6201645ab821a8cdf0b3c0618b37164a1c8210ec14901260894321821d05ae1892321c2d70c8508963618e310d89087608b822501260144026821d086610b4319c4470cdd087609886f500b2087214fc29d126d087603b86ad0096013c5ab82d5043a1a3c0d18632844b0a7c2c68224853f0a7c0d180770292012c02786530d961cd4357820105aa1a4c319c29d17110a7e03b8131022e18cc32c864d053e36fc1a086548c6704c437b87350d5e18cc336c0591a4d052603b8117055e0b1c2d782e9048e045e0988077022e07040a4824908ae197c33a868b0e02015c33686468e0319b435f40578096013c11d805716791a2e33686a28ceb1ba4336c0490562264a02bc20100ae31d232fc6d30d6e175e16a869a88af0704124804b009e0a745e184170dfa18ec60e865b00b231da20bc29d04b2024c02784c3082e)) (q (ReplayFast.packedGroup 6 0x1a7e0d681b700391a6e16b869a8d3b35fc0ba469b85b61db234cce7710e91a562a082611ec51a4e5598ee115691a3e2cd8599050e0f9a345c7dd0d05067629c8531033914f670687c0833b14f42a1819c8d132d0c5c04683824610ba05dc0bb019200721bec37d101119ce00b86728ce314fc3384651880a1942176c52d05d904762d8811c8bd3139472a42ab855617a2340ce6b1d4919ee1f585e08c4710d44604147828e188a33ccca31fb919de1308fe28ceb0b2458f439f88060e7a339c0071a7d19c61e48d1c899b10f4266466f89c63a422bcc5791ff5063e0c781fa806b00d46c5428b85160c12335c4db09e60d4475542ed8a6a150429d82ec8cd310f427083270735199e2d68ece8cc318146e2465f87f23602171c2e31141196e2a48b728cb3158425d81e10bfd195e1b685b706d519561e186c88ca70eb46c4465181920cb41f042e390e20b8c45a82bd0af90a9615284ce8bb72f6c2ed83e28c9f0c741ba464388061b822d9c43f0b650b8e1718d9d116621c426286431151193615084ce8c8f13bc2834645881a0af424e463b8a92323a171c2e310e1102680c85d085c718ec2d682e30b2e136c26e8de908c622a443e8889112a0fdc74042e388160b8c2d6863b08c610ec4448e5711690b8e31d8d8f081215f40a7856308ca210c17182d910c1190e46a86770cf222541fc888906562fa45ad80c9017635640d8861e823b10ec08e46198a961862320c5ad087a11a231fc3310ba118ee31d84470b5a225451f850e8c7716b42cb863b0c7e3e7445a463f912a18fc43883ff1c62222231fc597129918ee0be886105ae214231cc4e30592090473d46378c6e2b142788ac68c6f13b42778ac2853b0a743f980c71b2518d602c821e8c630c9c64b426d849e09b2317c47116ed18b67c8848c8c5713c47cc462999c60a0c653425f8a82098412f8bb1192d189e1938ddc8c4b01047f44123824604a40b084288ba700dc2e9402f82a600bc0a842f985f2384a00ac2b10876032c1f18543078a0f1c00a42ff84b20bfc7824623805e0182176c30505d918861588b0c8c3f230c1f446198b5a2bca2fec3c5027d0f7e1ef8efb11862ec479f45e9881e158c1ac45e78b5e137c71c427b87d2106c2a0859904f51796163876a8bc711dc7ad45d784b20a7406382788b7f0b440a8454f892e16642f142cd859a06d46c14389874a0e8417e83888a03014401f8b0689ef01441d48b2e89b3166c17544cf8b6212f6165890089630c9468344ad87f23a0222bcfbd020d10962c6858b0735108e2728b70882f3fdc2d24393858e32aa1c8c425165a2874515428987322cc20ccc199051207721b1c4ad096215121a5c5970a310d26257812b875e04aa17cc1e701110b7e2cf8b2285030ea42114231884e35f2112c3e30dc22baa10bc81516c1063e0c781fc84273f4446b82db1291080e16f8ade838326d43c780b110c90636222839a8307292455e414d806615242a5814c82eb00dc068414d85fa3ce20a0c1830281052617e833c81ef05cc2324093907e1f840d4892280ef115420c807280af0b647f540558b4e376a00fc55b1ec100567c582788027015400986bf05ae1a8a009c0150026007c0358077054e136c0de8fdf1e9a163c77140158126235403b80490026007c049806b002a015c1fb804909b601ac46385ad06d63b8c80084af1e9a15942a78f57105101de02a823080af0cac20285d102560da202ac01f033e004a027c2470681004e00f8093000a004c02784c100aa015c03b86450c8e195c15b8247009207ec0fe81d909a2071a03bc0050026015403b8265038e013c0d480570126130407b86cf0d7e01240a482a71d5e1a0a0a4c1f903b2161434140f7800a004c02a807704ca071c02781a9003e0adc12381fd00921b8c0fa85850d0d01de02b801f00ee1b8c35f86650da213441578b05048e076407a81fa80ef015c02a801f000a004c0248077038e198415b80e5848e07f203bc0570126013c26082b100ee1b3c49a821280ef0ac40248093009e130400f86d109a22c141238df50152030c0b381fb03b21a745e886f880af007c027805501ca015c07b80770c9a18fc0ba861f0ca604c621f81791f4d01de02b80f7009203940498077009e014402581310cf219a47568667073a0c3c2a78d810cd504c676d81a904d2148c247830f1f3e231a07bc0050026015407281c700ee007c0278051009a01242028aff01ee04c431f861f0bce02ac32c83730c3605340a4811505aa33141538640829b0144025804d04de31c40998cba829301dc02a804f0cb20dcc2398489034e06ac10185e906d612f41a183bf05f104c603b801f009e015407280f700a22bfc0028013038e01a402580110262199c33c862100b20dcc1ca848918e104c6202804905ba06a4134826f0a4602a4247830f1f3e04c207bc04f00aa012c02680c5029a05e4338865316a21aba072c2b10126013c26082d70d6624d41a4405780aa013c03580150dc6191c35186e9040203bc16a84e90d0e076479d405581ee007a027c01f0096013c02a867300ae090c11581a316ca1ac202bc655000a004c02a81c70ce6015c36680930dca012407282d90d29039615381f903fa076411b873d05c23a540b383f7022202a45f2405780aa007c002801316aa0adc12381c703fa0124371839102fa) (ReplayFast.packedGroup 6 0x124153801304c207e416f801d060a0da217fc74b0ad20bfc1c8874f0b9e273416b8988817f02fc00e4671886619c434147838412396425b474f85fe15a41c8874b0e9e173e0be840b11b6362423585cf069a16da3a7c4c313920b5c4c242ff8e96205417f803513f51ae6219846c85ff205435c874b0ad200d43cb867d05fe281c376c3bd0892107a17fc6b90e9600d40ec80130afe19c43a782ff0dda3bb201ac56503b20a84130817d00263e243c1840b009214fc29d852d03f200d408848158926204e4cf881185ae255a17fc56503b20a9c130854d0bae0bfa404c31d0175124e7c481d90aca004c153804903d207e4130869f0491098613084928d731ae42b483910e962024541874b02f20a9c2058049022202a4062891f14c920262618a81098605e4153840b0092044405480c5123e298a3fec40b1f7d1ae63a586b90fce27b43f9c5fd0c851ae63a586b90fcf0a9c0bc81d90aca004c7c4840b00920444060870f10511f7602480c5080a3a2a3e0c1d9054640243c1c1d90f811d2e3a58aab09862a9a3a5ca0f03b215947c4897d0e96227412c829b05261dae00980490bae1e0a1c9c25907261dac04a82928f83159425a901b06a213e23c1c77b01ba00723bdc1d5035e07e22ebc1bb0bad1dae3868d9a8e972d940d18f8c8e7b38c477647358b2e0dd2370c2b70e9515f670c89f48a2b15f40b5c73d02d60b6c4aa416b82d6015c39e86e111aa0b6c1fb89570a2a10ec22389748a2b10ec65184e90a2a326c39a46e18e7a05ac02b876b0ef61b8416d895112aa05f47168b0510951dee6ad873c8ea705f445e473d82d6015c47688bb0ea60bbc41b85e70e790476223811c8edb16b421e846c8ed7015c325816a8ecf281422489f882a70b4402e844502a51d4e4728e3111cd1d3e21a85b102fa1ff23a5c5b116f505ae0b5857d91ea0b6c4ae416b82d619f416d857c8e930fdc7df88ea8afb15f4476474785b22662370c6e10f21015e02b88cf00ae0b6c4a047439c2e272a3a0c86f0e7f3abc402473d96a21f6a39bc585119d1cd66d3884b0fce25647578f7b0bfa22ea00ac40300290bbe06582ee82d720342b740e3822204340b580e284670b44119472f8e06075c790467d8cfa25722fec53f0bf91b863cf83f90f25000e00186e08797000c1e543c980060f2236dc0030db500d600180348d3f000c34f40bb800602ea361c0030d851a560018694853b000c14e47298006258a00ac0030029187e001861e84bf000c12f44f7800613da393c0031b550bfe00182fe85bf000c16f472580063fba391c003118501de00180768e43000c779430180060c0238ec0030fe50f7e00183de8e37000c7334719800639d238bc0031a3d1c560018bbc8e1f000c663470d80063e2a385c00311f51c1e0018bb082df000c0b74705800635c2039c00300e50076001801c8e07000c6ac47019d76239a376cdb3123d17be2f7842c8dbb044c0ff877a8d7338c44fd467d92ae13144ad423389ca01741194651991a14222bec8f3098a23d2136ce3113f901b632f8a0080830c54729403f93ea3ea450f403d91ce21a43c98e2d13cd00ee0018faa801b13746b440038afa000c15c80030e0a01b2001c7010afa0adc01f803b03f2000c0de867d03460034054826d0d7100362be82b7007a01b2001c7010e0e15f4123875304820adc01f803b03f2068c0208003001a1d0c0e382c70e060fdc37686510dba1c3c1dc83d5015237c413b833b0e951c0e381870192f215f415b870100d91c2615782c70b622de2383c57d007e00ec703403d8afa00f401d817d020d1c1620687018afa00f401d817d021d1be627880ee8d7b10d4550457d8afa0a9c37c86bc8dfb0b4402e84e504691b76207871c8ca3101406586508afb00ec2be806d081601041b546d992f2043a342c0cd059e36142a182768cc7100c577457d98b61b74342803d00760434331857d0dda155c36c85708cc702a40658b530cc51b762be86ed1f261a1236cc6dd07f21b622becc5b0afa1af635e82d90d0915f62be806c8df710ec23146bd8d7a1be6020806d0816362237bc43b18190bbe177840508061bdc64d86f9142a131450746f78dee1be61778407080a100c50b46f7856e0bbc20182c71b263ca477f82ef858e032c1578d930ca213441774651807600f408642ef8196179457e854307c200e431283e30b1a165c157825d024214e417782c70dee194400e83231b320c3c0d185410a720ba40ef84b9141e0e4424846518ca21fcc18e87668def096c57e46f589c2354a379c44307c913ae27586f18da2141a375c82107f2205a374caa9040225f2373c5910b12143a372c4df029d1b8e1ff843b07c91b866ac83608dbf0d3c74d46db81760f821e5c57f0a8a0f261e583c88b7f05e421f85be87930f2400e46d7855e02220aec46d02ba118a369ca5f156d1b461c684d28d9f20bc41a84bf10551b360ad80e28d97165c2c58fb28d57178401086aa8d8f10f41cd46c58a72150425a439b874236a41cd46c38b36163c2cc840b12d51b063d087b50f6224443e546bf87560e0235bc4031cde36f235ac2d10f120b24359c2d70f1d1ac61ff88da8d5f0c9446d41d384c2074a356c40509611aa62028ada8d4b090c35246a790b61d9408a88488713166c2cc83888d4b163c1a046a384860d0234dc69b0f05))))) (q (q (q (ReplayFast.packedGroup 6 0x8a451384f104ae0cd41918fb11a6628542538d0303aa097a12bc007011e00d40098215037e06c43818663142908a6003822f1445085600983e9083614fc23c847b0b2e02ec1b041c99c62224a064ce5d1115023e0e48007006a08bc04780c90986062c44340c98316222a047c035031600d40e4822f011e130c10a889307f20ee4064889e842b21bc0c5c5d70315023e01a8007039208a40478007006a0724187832f0316197c44b418b854e004c0de8214811f00d400381c9053e225c1fc81c905c6001c44b83b9045e390401a826d0452154413f808f089e228a047c2e308ea21fc1ea852709aa0f4c01282bf0316023c1888256853f004c0de85d7053e02e430f4229802608a4439426d802622bc114c29b037a175c10ac29f0a9e081e05c8722839309b40e484c3006a004c11789ef054e081c27186a11bde0f7c34a85351f81081e13681c9098608bc4f78049054e29a4276800709ea00d440d84ab065e0c9c52e85cf135e08ec6928699092a08a40fc8ceb1912081c10a8d168d330a9c0098f0307bd12ae26189ef00923e7c52e426d839208bc2a8826d09561f9426182a70092102c46d830f1bee3a3c05487ad02f20442335c3f914f512ae0e4822f0aa21f942618a7a84db130c13644099e4e15940ec89270bfd0726003822f09ea154401a84090cd629ac5378e4314a20a9c4f9840b089e28c46a184751e4a295c77087e71d4e10cc22384ab06de072469d84288cd7001c46a83f91402173c4b846698b320f7a227c669064e1e1c6f54409800e3dc2117c007006a004c2b281d91e4e17fc06d822e870306f46c14349837e06c400e427b802612ec77d81bf0039097e3818120822f0fa420d853f0e69000e6c9859b0005038600983e904f611e423d80be800f00d426d8007022e053c009825f0b6e136c1ef85651e9a19ac0ec81eb01c201ca16fc43305bd048605d812085bf113c2344117806a001c08b84db023e028c0098efb0e06154416f87ed1b790b7e00980ba822f00d400385ad0d4600d40038569013e0b7c2d690010702136c28c81eb03da077c11b8797037e1f041a484fb00e2102408b8c96881300d4009853504c21c8a070c0e105250e0601a80070b5a0d0401a84db000e15a404f82df0f2e1f041a482370ad2027c26d85ad1dc601c420d80ff005a045e34e8d7f11aa0fdc6918eb9022d0d262d6804e85bf15942e8847703b210241908f20814f012480f4007800e00d405384db00260f7c02482a701ba02dc4bc810c801f213c16b885c800f029c01a84db00260f7c06e82a70092067c00386d90d321b6a003c0a7006a136c00983df000e3bec1a4825f0a922efc2b28f4d08ee19ac0ec83cb03c60e042ff835d001e0b7a405c32b1a5104ae095850e90130cac20286c68db71b6c28947f38546037c14641e386be078c2ff4631936e0fe44d54099813204321a4c4db00260f7c31884790a6a189c02482a71c4609840ef83490a251f0677d8013053609640de8453092e09e423c80bf07b5029e01a84db1df615a404f8013054e067c3e0811f01461c0c05d870f003a037405389791bfe042a3e0c5691e811b6e14584fa8d8f047c00984310a7e11ec36d469989b63baa346c013023e0cc437a843108f602ea145c07102fd06662fc84dd0d1a1b1a01ac7c103321a6414580350b6e204a3f3c4a307d616923e0c03505161a640cc84c10b6e268416b895880cf019c627836c8b6f16b42058d8911b616dc1d683af1f691e5e2fc84dd1cfa1b1a346c4e917b1145e4e88ab8883b38c43d641998f2e1f0420e8a0f0a960a2c15384050092031469486c90582066220ec7970f6e283c3e0828b006a004c1538405009229e43578a3b0a2e1f9c0ea868d15220ef420e8aa88d1b101455d88090d191f9e0fd81f9046e090c0d186351049145e2238edf15220f0c21a8abb0d1a10a418e87870a2d1f0676e87978d32130414589c505ae25fa0ccc10d065a14dc2a183c703320a3a3c1c4330b391cf612380bc8e4f10146c44699806a091c15186988e371cb41d486828dcb0b8c441889d1b7e21ea362c6bd10161cb234cc5af017a0ba2341c3c3086a12ce3418097085d0f9627984b2817b166405e402b865a0db401583e487eb0d0c1fa40cf8b5a3c1a05fc0cf017d19f623f853f08fa02ec1f140c18e36030408345f98b5a17e21a5c34b08c519c62d6801309ba199c394876c8927090c372416f887e05bc4a642ff86de188a145c2a703b21594009882917f60a3436283af01be01ca01ac569051600d41c885cf05fe131401a84c113a60b5c4c740c988163b141e9403581920a2c17f8569092600d4384869889270a9c0ec856509261a64182c259051d032617f84c5051603241828035140114f604b8128860b0324150828b060a04b40ec856505fe13142b48261006a19f43c186710dda282a064c2ff098a03242498a0081930c1417f84c5051607642b28013054e09842498e2f13e6100c2fe812115de0324393813f05f6406a182c30505160bfc2b480351c1e1934145430585160bfc26283050f5e1f9c500430585160c143f387f30e790c1617f84c5092614f2145c2ff098213141828ab08333004c0ea8199003a0c7414583688e9f1e1c1b3430585fe13141828a148e970ef454b43058aca0764153826100263e2402481f90d3e07a43e0824885bf) (q (ReplayFast.packedGroup 6 0x18d411b814f110501b61fc888f10f2053c11b8634807b045c26180e1007a12ac03689a505aa153a036c06f007a15a407083911b4a02fc2a083211eda01b208bc03d01c201bc50884ab0a9e0b5438489a081c301bc1a98013014706f46728541060101be01e806f022e047400385690a2a028c6f7853f0956038426185b314290386778843b1421028e08e806f014600f408b811f088612ac00385690a2a004c778853f078a0f1c1a480e1092d028e08e811f087600f403781170956028c261827b144d028e08e811f0876028c01e806f089e045c2558557000e15a428a8a21100a278c2b88ef107ee0f0c04786491411047e01e806f0669028e00385690a2a0474270868c80df01bc08e803d10de130443680a30026136c77d8703023e0484435806f82d601ba13dc24d171e0edc778406f823a01bc2e7806f007a124c2dd406f80de047413d843b0c3e3bc429f85850346339213dca13079e187c126811d04f6356c1358b8f07ee02a41db858515760f8418789df100618847ac8de48c430dcc502461f823a01bc26d811f0026028c77d87030242001c47543cf879e01be13d84c1023a00f40038a1b11da093430f89e1171e3c941db806f140d187e3cb8a0e84f7047401e800711de28844028799049a09ec26d861f13c618841fb826b01522aec50486c70c930dcc1878e988c4300f40038d5b11dd187e003803d079e09ea2e7c5cf0c2b137c12186a51c2206e430a82348b9f137c1988e108b6710ec77843cf89b61a3408ec03d000e15a408e85b30a2a045c25583210372173c22783cf0482187c26182d91349187e01e84ab05b226821e7c2d109c60f3a2e7c03d1c5a12aa0b5c0070ad2027c0b545bb9422130450745b3823a124c08e803d14221304507856b8d421a94106866e879f1bf411a805b01fd09ee47787411431047608e827b079e219c1fc8868879f0fdc01e83cf0956153c12683211c32113c7df856b09860b544d2456b85aa2682227c79909861e721e7c56b000e15a40b5809f079e254416d88e4879f113c0d18f4b19ca0c3c2378df7079e099c293454f92b6130c4ac44ab800e23bc26188f2823b00f4003856902d6200c47589551426047416a899d0c960cd650a84c314210476100886b000e23ac126879514223864261847505aa27cc26a811d133909ee6ad827a864327bc26189f284f700f40038e9511dd047627485ba807b00f42d18352807b00f400385690a2a047413d81bd095509ee2d9803d023a001c2b4827b0a29047601e83210a9e047400383e886430c84003803d0ad214542d9880d087615c41fb861f023a0cd416c88548643001c01e83210ad2145478d811d11e21f6c47988cf0ede238c11d80590436080445d45b3800e16cc47544ab80261c54789411d807a001c2b48515017e173c2d8803d023a155c00385690a2a15c41fb84ab0c3f10ec04744ab864200f421d833505c621cc7d18e36866b00f400385690a2a0c8c19a84770955173e08e85b38b9e068c2d945cf807a001c2b4851508ee3c4c25d83350646165c43584ab89563bc208ec03d000e0c8447888f311d6047471b432186a63d340de803d06a63c6c7a681a30ba20c3c2b4809f0b9e0c842d945cf800e1f6c3b788e3072f0e5c04386348b671614435454f8026005209dc167015204ea13dc0e10c86047c1e3827a8957004c29b872e81c3100c36540bf802603844bb8da50646096c05f43b5837a1922190c5d1066a136c08f80131df6097a027cd5b124500f61a985a3000e00f44728747009e00f438489ea809f00f400388e510ce3a5c01e87ff000e239402789f306a63c4c25d830f09c227ac1908d5b07ee1b2a190c9dd0f22050e1da8396807b0d4c01e81bd0286188401e4143807a0d4c0de803d05620d4c78984bb09c235fc7a385990b2e0c3c13a827d0a8602a401b83d907ae1c641dd84b313d100f619083f910d20c841fc83f706a6050c01e800707d2239c2c281a30d9612ea1f4c8eb133a0b544aa4321800e0c84780403d800e0fa41fc803c86430d4c1908d5687d33c041f4832183460c820a1c8d507ee0d4c0a1854f09563efc43544ab9d2e12aa2a7c0070e9112ae78984bb0b16165c270830f05960fdc6fb80a91e6e044c2d98803142629dc4aa414391aa013c1a98007028620dc16d884a8287050c0d1844f9c2a16143b7414387ee3c4c25d830f0b16165c6fb8e8f1f0a1e743cd817d028638da1f4cd5b0ede0d860588ecd1c510c861f48f12809f0d4c7a681bd06a6013c7a681a3000e0d82027c04f000e113c1908d22889f113c1a9449587a60f641dc80b11079113e2e883e9861e3d121b0c8e50b0a219a027c5af009e0d4e003856902d50c861fc831185b2239a15fc73d1ae90a7e07c80fd05d5095e168863a84531a94337421586423c2a0d8c4770bfe0bec7904193865610ec1ff808e822f21cc261886e81c306f4070408f8026045c12b8374806b068c08b4007811e00d405982290986023c01a80070646064c4fe84c3002628846da8e371ce6111c5088a0908060f0c09086fb0b163bea003c035000e023c11484c300260a7c10a8a11037e06c421d84030e060dd214fc0130aca11dc0ec8f27027e17fc06d835300e509b60898a768453023c01a80b30451095e1e283c7069108be024840506d908a6003822f09ea023c01a8013054e) (ReplayFast.packedGroup 6 0x13144918a3b15522d4c0548abb1522236c1b98a79061e0ef41ca81330841013e0278034834f235424a8035098a130c01e81a703560f842ab857107ee2a9c19388da8357069c01e8e5f0641069e01a84c3000e069c492824d14ba38643dc41a7864200d42d183e1049a356c0d387a3145a205c2c281a31e260c3c0a141a79c32373209bc1371209035e3b98d810ee9024609d8d5a806b00f4048844f065600d408f80d7007900d6048844f007a047c003803481af355446d4091823e228c048811f072d024601e832101220c9406b418787ee236a06bc22f0079024619084f30a3a047c6ad83f7049a155c5a980a90b0a2aec0d581a7090a149c3a580a901222aec12685570942047c5458a3514ea0dcc1df861b030e035a28ec11f000e24a2279c11f15550f3e1e78922806b0cac01a89288963047c0038f50895b102c4af44ab8ee60fe43ba43619ab60d843fc8902892b3adc441444f823e001c49483e594be356a01acd5b049a0fdc01a826887c3001c48287770162247c4894361892a02c41b0830f123e068c7898916879f356c1fb83ce87bb05f47a443cf9dfa12c21d2c2c904821b821cbcab109822aaa027c4c5000e013a1a9ceb1120d0cd653283f915050c8608f813b11a902560888095021d0c06135820f049a232a15fc9cd05b224c213dc11f033323540cc821f0473001c48684c5120d087e0d684c5036f0b644d941ad85b226b20ccc3f902d7001c0b584c502df26ec16c891882d726e416c89148277297c2628a5a823f05ac08f800d09be00f40038013048637ec28c813b0b1a05ba0bfc4050d5d05ae00682430a26137c28c858d007a047c009816b02df06dc0d6870302b710140ad83e282d73a1c257872682b7101432780ba82773a1c0e8822c826f0fe4489412186d60db41a7833e823f003400384930bce23547e8863081c7038c2b8411d8cd62972071c51d0aae154c79e88ff16ea24b2049ce3f1525003600680930b6e00f2049c093001a00f40038049056e0336123818e817f0334167868504ee0cb418e871680cf031420286c9078e038a006c00d00ce00f400988d507ee05bc27983511dd1019e049864b001b00346048067017e001c34d40bf801a02fc08e82d705b2001c0098015117e38c46fe411d817e019c003811d001a001c00980151f920b6c7188944823b22e446c88dd0fb211cc100819909aa2344274805916c6144a05fc0670127001c109406f856201240658405022204340ad817e80db032c348406799360036003803d001a397c2e8830f1e9a068c037809300ce0b6c3b14067800e00f40068c831cbe17441878f4d034601bc049855709b6019c03682d90fa1024e41c8761072e1f3a037c03d001a3d340d18c83000e01bc2c287731c621dd2037c03d001a3d340d18e5f1906136c2c281a3000e01bc0a782371c2a1f7c31a88f680df001c70a890480cf067c006c2bf00de001c006876505b21d82006c03d001a019c03782bf0126155c2b883f7017e1bdc3c2843b023e059c05486b1026e0c741ee81131ea610bc16c86a6817f0b6c4274093800e20e43e7805911aa0fdc41f86f70276047a037c06f00ce024c126803d017e356c13583f70152047408fcabb0b5a1bdc3c2843b02ba2d040938d9f0a6e14fc1f2411d85b2270a05fceaf049a155c6ad826b07ee02a413484850a4e0edc6de82d90fed024e01e824700de093405f826880df0afc033803d000e01bc3f188d9012608e4170409382ce1bdc491406f800e0afc033803d00de1f6404982e1046e1f8431987848127059c37b87e080df001c01e8067057e06a413782690152148c247830f0dc63f4446b406780de019c003883b05b62132033c06f000e019c3b987a51d5e1d6a033c06f001a128427e803d000e024c2638a2f1032241c2bd8059049a23542e0826b07ee02bc033804500920b645f982b71359024e037800d000e047408f858505b2024a08fc7df11ee234c0d480590472087a08ec06f001a00f412380bf0b0a001c3ef88f712163a7410088be817f068c15b8b9880df0474003803d001a01bc05f811f07f2045c00986e50d863be208fc007001a01bc6ad80be823b001c006806f017e23541fc81a3007a038408bc2d910b1038615b8247173102fe41c8841095a20f2037c06f001a001c05f8585000e003403780bf01c2045c0d482d90f19045e16c875881c30b74123875d017a3be205fc7710ef21df4750875680df38b405880071d060fe47468914801b00f4037800c81271fd40d489ac80df1374220832515fe0e946e783670d5235f2006c00d00de37d46ad83f70ce20b64318406f807a001c3ef8907121620ec0d4847311aa0fdc762848e801b003418780931e8a0fdc1fc86710f550036037800c8127003401e8e2d05c6024c05f830f0cbe2ca444840bf9f26236a049c2e300de0c3c32f8891090a0664447406f807a01bc6e78f9306d90036003800d01261d843bc877d19921d5a049c00d000e024c18780bf05c62ca442040bf800e3a0c1fb83f90ce2244a049c03d000e01bc6e7836d07ee3a0c3fc883c801b001c00687e30f9e1d5c2448e8e801b001c006876103521de2006c03d000e024c187800d1b9e15442b883f706d9024e74782e3108211cc0cc809280df13741ce83a5086e35f46f5400d800e0c3c244800d124501b62b8806d10ee))) (q (q (ReplayFast.packedGroup 6 0x6b610086f883571fd44d989af0e66250a0d3c1bd0c4d069626d845283270cc46ee418785361dea0bac1370e1503a616380e882d710dc1be413b803219ca09bc4790429047e15082f8823b4034112411580d61c82015c0c3005503a615683b505dd038e158850d036a09040ce81ca81af0c3429b84b881a71a0c1c1807115d61c6a068c36306cd032601b833e817f01c4362408f8a860f1c1e2870d04f100ee1588717007501be00a8b58807b00546ce4035837209040fe402b8122111408e4015800e01bc2618035005600544848e31122d005601e808f002a00ac06880070816004c07480b70d960f7a047c007005600d409b88d48057005401e880b1012035c0154015806a01bc2628007002a24541a987f8802b023c01a806f000e1314497803d0026005448a802b1eea344c36488fd123a0edc79a408f800e01bc2628923006b023c01e80bf005634a419680130d921c0c29f8537006a3dd432a80c900de130c2628aa703ae12d4274889d155228ec54885851abe068c0ff85f2817f023c01e80cb0d5a01b401a80c900de131400982b1017e1edc5548a7914762a441de8a7d022a25f2064c08f007a001c00983ff0876005401580c502f2061a047c11f1ab600d409d8d5b07ee023c0158035023e03247df821e8193356c1fb808f005600d408f83f91f7e05aa048c2cb056e05dc22b408f806a047c048803501a601ba01ac035007a038c62385970656023a01ac03d019205d401a8d5b0092064c0ccc2db12cd064e71883f71d6e25b45a982d501523a2c318411d82ee018c6d040e3807a03240ba803501c60cac221808f9f26023a071c06f0986032408e8d5a81af101406585971319032601e8175005610fc03780070026102c0bc80e9015202dc1ef858b08ce111c5a98e3705c501be08f8007019224a40c980e300de155c064811f007a035c36483b7114609345558527090a09a20c9c0e300de032408f803d00260ac405f809081c700f4037880b01af032408f83e480df032401e802b01ae113c177806e80771c7400b803a81af004c01e816f0055032608f80070192035c4868e311231035e003811f01c600f401580c90326211406286e3061e035a0c9c0e30056001c08f80c9007a246400381931c6224320c9c0c517d1032601e840b000e038c0158179087e032406281879c0a176c0b180f6819300f4003811f01c600ac064824d168a03a6024843f02f2102c7028111162e03a42c7846c81c700f4205800701c6030c0bc843f059e054458b8bac81c705d4384803d0816047c0038013002a012415880d101c6236c6c483290c4a143408bc249031d038e068811f022e001c0718e311cc60cd20bac03d002605be0de816f056209e413a80b90cd105be2a0825b04ba1c1c7b54143844e018a08bca8309822a1a068c02b007a034401581170286034e01e840b098a047c38480d3035a08e2069c4c5007a0124158800701a60d4c1fc89b905aa25ba069c0d31f2d050e08b803d081600ac384803d00920ac408f814302de06dc11c416f823e001c1fc816e8287047c01e8007028605d4069c91f1b0202a4187810d06d2034c1fa41439ab6246208bc02b007a0c84068c47700260ac40c38f6b0f760c7c38b40af8376031c2f2404f8aea0002015c02b023e013c01e8035114e064c05784c30392221a027c03d006a013c0158193000e061c20580491f420c3c06881430332197c08b419985b2215a0a1c83b0cbe20f2027c02b006a00f405784c50286221421d80071082013c16c885e82873e84187865f112102be0158035015e10ec003811f108a00f402782d910c502be015811f1116047c44b83f90961013e20580ae805700ac0a184c50986013c01a803d0876047c003856903261ac46e087bf125a0c3c1928b531de229041db83c31536145c76b8a7c805700d401e804f07fe050c2628193087600ac3588325000e1c9c1a88e7f0332004c01e83ff087619f408f8ef10a6e1c0c0eb84f909690666497891509da38dc73984470c4624720a1c04f007a00d40c9811f07fe10ec358830f000e02bc06b824d000e047c01e81930aa210ec77883b70b0a149c24282be81af154449d893108e62ca418080a904ce2e945a0404f809e00d401e800701ae130c0a18f3d121215c45a983f7015201241ee82d9135d050e2618035007a3e8420e830f1d1d035e08f8551009e035c0a18e2d0f921f141268eb30ae1050e06b803d006a047c0a140d182fa0adc0684143849a102c024826b01520f740db40d7807a00d47d0830f000e047c4868e8f0efd02be2d8882c809f035c1fb80af009e00d40038143033212aa0a1c03d1f420c3c72f85a31d1e050c0ccc03d1b120d440098585034612ec2c5859702bb05740394143800e23dc0a187de81af00f401a80071f420c3c0cc8d5b01ad06660278007033103461ee809501a106662508360815f013c2d1803d1cbe120c2508035023e001c26386111f420c3c05787a71c621eba057c0ab1d1e24345378a31103a2d4c2c28e99015e06941b8849e830f06fc2f141759ab608e2027c04f006a047c01e81990b6205f4266404f809e08140ba8035007a102c02483dd04f5013e2a8803d030e15c201ac03d034e02cc0278035098a2272027c1a7007a02cc003803d034e00d426283cf006a13143db804f07ee001c01e81a7006a) (ReplayFast.packedGroup 6 0x9767ae882681ff273c12e89b4806f00dc07f428b8b3e0f320cac0cb1b26163c220830b09ba143c73e839a812b0fdc0158ec11786175c02488db030e195c18d828b012a065205ec1df01790bbe06e828c85d3001c2b741278b36163c236846306ca0eb409341a183aa36bc80481a082e701cc0b986b8858f09dc15ac0071b390a3e1e581d5051d0abe24084b2855b13bc7ae41ab835626c20a3c1471eba0b5c3f4429f957e290c55e8f25153909f659983d9062a28e213cca2909e2289213bc2b1015d099e4ec8e6d0ff509764ea8041135102fe05f868a829335a40a4839a849707b428c422b837a33942a082788337159c0cd422797ba0072112cd151b8908664c58201105502fe1c385df017e37b20dac03d142d0676207829482cb2f24561415994e2089c4b441479c86392a090c57f18ad035624880e8815f035428680af005614e402b8117881e3dfa07cc3910c6e13d46a540e993160b5c4e740e39dca0f5a06ac0af005603540248f19081e015408b40db85b6255a06ac02b00ad004606b816b00221c72057c02b012700f47f640898afe1e0a01dcee507a900ae38480af058e0ab401582cd1b0e360c5e18d93192a068c0d780b9007600f404480d70126004c1e48ec71482035411b80db05f1024e0158bc3059a02bc1638d83035e0ab46c980b90076035c0448c95007a03a40d18d871d8e024a06bc16b086e106400e409381ae0c92044c259001a0ab40ec8f8901121dac761403b858e0ab4763802b001a325401e80af058e024c009803b1f1218dc061c987082d024e0158c95007a3fdc22882ad011213d431b8d468113003464a8259058e0ab46c980e90aca07647c4839305260d840758d40805700ac12081b501c500ae0498c9b001a13440b780af058e00ec024802b04ce02240b580e900360f245808019055a030c0d1803d055e035c52080d5046e036a061c093001a012415680c281c7024c26880af058e00ec00d800d00920ab40ee81f281af035c413898b157a1ccc55f40d7969a12445228b09062a29a2049c0af058e134401d800d009200ac133808902d605bc07481208113326c006802b160203a4268816f009202bc163803b0126068c0da80d701120abc10f822b05de2d32044c0150aa215b43698a5b0112148c24640d7869e00f41b4821f1dea08aa049ca47055a0b1c13e80af09a200ec00d80930482038c0ce8675028e1b5a049c00d0092326c05782c709a200ec0158a4701ae092c58080e902de024c00a830d055d024e22884f501f21b4c0448ff70c6e141c0408c548113296c2a886eb1f06022454a8093149e0eec58540f988a213d45e0833081af0d3c1b540899c6e319c557402b9936003420784d102de05940da802b015e0b1c01d80d702d60fdc0d188d5055e006c1e48019055a022431b80d5046e142452080db904e0c04374821881ab1b5c06a8db102b20ca2044c00d036a00ac26880af058e00ec00d83c919360ab41a7847d011209dc29c86df05d20cec79780db0a020ec42c685ee811303e414f80890b1a077c25982fd04b9059626880af058e00ec00d80d707920034156827d161a012414f858d09660c0c17e836681af05940da80d7005702bc0068049055a00aa06bcc9b001a13440b78451081e0fdc06b84f511aa0abc7fb8637061a354206bc0e9001a13440b78165081e0fdc05782c700760124156834f007a3fdc06b82770dbe13a471582b506ce28dc1878d810449035e006840f007a02bc16384d1007611f41a78c9b01d20fdc15680a901f20cd4044830f03be035c184825c82cb11441568b0d058e09f429e80a901d20034268840f07ee02bc01d804902ca0d3401e8dd506690d86463873a82cb03e4075816500e50d4e52c8b4714650ba61a7833b03be0ba219fce3b00e50cd61ec8a530f522964376896886633fdc196c6371a9d0afe15f8a4a86533cc42154325949a2b04562862f14e50c8618a8a7285cb1634172880e861b0bbc1154301897e13143e38635105d0be63e6863510690bbe25f84c505ab24e416d8990833b162c0ce42bf94e22b0c0208abe856b087c6d68aac855f265c16d893e84b708043c4422b93160b6c499421f843e24f2061cb8b03f2096c0ee400d801a030c156822b001a0b1c13e81ed195908ae00682af0b5608aa157c2af001a0ad42d8822a856b03a420842af84ce0032138cdaf0341099e0618e8a845705dc177400d81d2003210fc2db132906761788147033a08aa0b8ce471c69039607284a5094e34ca072ccf70946340a006c21f058e0abc00682d5055e16bc16381ed05d10036157821f01ca087c15a82af058e09c42868ef9160a05c407c86051d82099c0068a16856b0abc2d782c704ee14e415a82ef02e205f420882be85df0abc16382ea85ab09f407a88c8857f364c15f421f8e12087a167c9f11451087e10f8a12857f0e8c086427b87b229c2133c2ad1a81087e01e821e84bb11f425b8e59061908e65478449154908be47784bf11d9087e384821e844f080440f42258f5225a452c8ee7083d087e50b82af09320abc5d084f51c8a0abc1638b6f0a7209dc07c80fb042b337403e8c4a839715fc21c863a80b7031402d414b84ea09e42cc858f018e35a40a584cc83930ac44eb4157884e05846db405b82f210fc168815700b62c443218403179a1bca0dbc059190d)) (q (ReplayFast.packedGroup 6 0x1bc2065c2cb0241031e16881ca817b1a7408440b982ee0bc2057c0490d2d028e2788bb4812b0bac112859b08cd023e08886cd021902262d8808880db136c0a7403b80e20e0a01bc0b9018e0072018c031028500ae52a855d0abe2a22001c003162a09da008c033163d000e00882b30b6a000c2a6827704b2158c01580cb0bae045c05c8eb506b216042c680fb0ba6061c036402b802209dc2b182b3020a364a008c037011e00ac13b82cd05360b1c00180bd0152028c0d781bb04e61e5c04a80110075028e05e80a9011e00ac13b82cd04b20a6c16380031b06028c05780950172031c01d80d703aa0c1429a8270807700ec53040af84ee0b3400180c7015d028e13b80bd011e000c015829b059a0b1c0d38ce5066611ec3cb8daf012a104405c80a30316035c09480d2817b023c001802b04ee0b3414d8d93126e08ac0d781bb017a02bc06a82ef01ad03562cd858f09ba143c02f839b07560e22057c59b09ba017c2db8148811f09dc166800300560a6c0ca402b858e00ac13b82cd011e035413b825905360b3400182c7005602bc0b580b9018e06845cd801c815f02bc13b8d830b36166406a82c70c6e0b3401582590536000c29e80b9018e068410580e301d2052c38c839a81d33fdc33c40e38c6e13d41c88ccf1a420b0c4ae40af84ee03541638637059a0964001802b015e05ac05c80c70316038c00e865d0daa3d743aa40e383aa11ec13840af84ee360c2c3859901d2035405482c7059a00ac05c818b015e14d41f3830f01c606ac0a38a7281d3032c06ac02b04ee0b3414d82c7126e023e0d181bd04ce0b5c04740d3999a1aea05fc8310a3102be16385d704b2000c015854d037a13840c580af0e461d4432e874d0daa3d7c3aa40af85160f9a047c991131637c44cb406d8b1610941bd82268007000c01bc2b1006d01063098656806f2f0c05740038562023c00180af0ac6045a001c08f000600ac15880af058e01b405480370b3610d421983811b06068c0d78309155a2acc1868b09061e004c024829d06ce16342cb834d1dc500de03680a9058e023c001857f00560ac405782590a9a00dc0698041034606bc0de81bb061216dc0934041858e1534001857f056202bc12c806d006e034c0478d83060a16640ea80bf01aa14fc2eb828f024e16dc02040d58afe12cc2408544817f114c24b831f0a7e035201bc2c7056202bc166806d0152023c001802b0a6e14d4259836f01aa0bf40748f6b034602fc01b85b7061103a6001806d0a6e12cc06a837f06de051404782b1015e0b341638d83017e1e2c0748037806e2acc7538a710f9620cc52540e98b1e102c0b940d589660e0c7a9807115d610aa036c08f000600ac15880af04b20b1c2a68d93126e166c0d181af037a06ec03680d50b6e02f40748419052603fc1e540e9856202bc6c9893700560b1c0d181bd0006023c03680d5017a16dc2cd8537051a181c21581630651023e15880af01d2158c2da800304b2153407c808f035e06ec1f981270b1a3ad2093c41907920abc1e5408f856202bc074856304b203e46c1858f011e0d5207cc0f9015d03fe303828681f30cc46c940e9858e000c15880af017e03a401f80ff024e02e405482c7017e0ac4057800301d200fc2eb857f04b215346c1859b02b6075407c82910c0e0a1c1e585451d3e1c4207cc1d50b3600fc19b80f90a6e12cc0a2801d06fe23e20adc2b1015e360c2cd8003024e0c1429b84b3028a0a3430380df08560ea40394127858e0ac40578003017e03a401f893701ff068c13e8a1e81d3175c2bf82590a9a06f41c081c901720c8413a85ec817f000c15880af04b2032c0e480be806f2afc55e82191bc9000e15880af006e158c1ac82b1015e00dc00182590ac6023e0758290806f000c054802b058e09e401b81a3037a0c240ad80e8806f0b1c01580e9006e16dc7fb8ab31dc2023a01bc02b058e0ac405782cd000602a413c803701d20a7c6c182f904b213d431b80ff0092175c05c81a1003a05bc696831b0306059412e83f7024d05be05480e9061e0bec769827a806f0ac405782c7059a0be40b782b1015e360c2cc82790006081c01b81a4840f0ac40578d830b320b1c13c82cd05f2000c05482cf061e0f9c2eb8206859f18dc13d82cf01c60c0213dc63700760c0413d42798196000a074c98704f20c92047c9d905ae2652001c2b1015e364c2c78eb5056202bc49b81bd058e023c00180e902b716dc7fb869281d3068c01f80e880070ac40578937058e0b3417c81bd037606bc0d18003061e03a613e829e811f0ac40578937037a068c01582c7011e035618580e8811f00ac16382b1015e0b3449b81bd05f206ec0d781a31b26166c001808f02b60c3c1c880d486130c2407443318b1e3ad2192ca031e3a2832190c5990d1e0f9c026872284eb14dc29c853504ea16642cd83e709663d1c38c430986120c3218dc3211499060e0c18a41097e0c82186c48f0a4211c41eb8a6c861709f4184c1831be22b1c5268dbf14e5086610c8abe817f01b41e18435017e1af2180ca6d08ea0d4a020c7110e9a1bfc3a280410ea9034e0698bdd0d050be63a8863d0d76197437f8c1f0e5503fe07f89da857f13fc269416582ca12fc01d8a6c84fb123c59484711585059615f847302ca060c13e84eb14650596729816484cf276c4e7826713a9) (ReplayFast.packedGroup 6 0x2de02e82d109c606e43508b1e80ab264402a8fda80fb0e142ce405585aa01f405b882f0b1a264402a8bc31162093c0bb82cb04d602a40a8811314ee2b0a05bc0550482338203ecab300aa0a8c25e40559322000c02a88b080ef13d468b40639b72366a02ac7c7049e3864536839f1565013671084d4808f000c01fc03d009a00fc2d684630b2e14640f5849c807f011c2d68463086610fc37d866700aa120c01f806300ee1e8451c8e51146501de03185ad0df6199c0238055090600fc02681a308c610fc03b8f811b7e052203cc7810162243a03bcf8117963b5202ac05500c7011c43a40558b5a1bec0238463086610fc333805500c60c3c2e88a0d00ee051c03c80b10f3d01e65198f25029101de70d804c80c701342d68463086610fc37d806314b21ed40588e1a80c716b437d804d08c610fc333846502ce386c0be81c100c602c43d0814906e60b8403c839480c705f47f24055807e1f0c54e8e5114cd013602385ad08c610cc2cb866709d201345648063092d013602a85ad08c610fc33380770486019402386fb066e013203bc5ad0695018e23789e5141a2d1c514404d9e9621d450f89e50f3e201c01f80d6808f199c2d6846308ca10fc07b803d0df6059c24980551b120ebc039863d0dfe19fc38880d90cb9011645184bf1139010e43784bf10d900be09088ac804300840178177056e091c60c8cd9009206c466d84ff01ce3372010c02f02ee0adc021802118860eb4022804d009601a45a5880f08721152010c04300420adc1208049008e07b403180851a5d018e1d681770596133c175858b0b1a01dc3f5806902c20b940a88063016e05d42d0818c8087010c01782b7025a091c16e82f701ce01f41a180c103ce07b40728ce91a020d1c6a440c19896128c624407d9bc217ec2958168808b00840bb82b7059609041d6807302c2058c175810f0182162c2c682e51bc63eda021c021056e021469a402f856e05dc03e808119b100861238e5900a20ea4039816104820adc0bb84cf05960aec17587eb0b1616042c4858d005e0b940318289023e058c021810f02a202dc0e580210502011406881d5033503460ef8051056e091c00e81dd0606070c1b3817119d5011600181d903ae098c06885148043010c00181f9038e060420880f90942020401081cd030d00862ee85bd00fa01140108cde823f05dc1658051075201cc0b082b705d6133c17282410512000c2c58163023e07240a0804903da106c0c88a0f100606a443541918c5223aa0a0c2b702ee01441d4807302c2058c0e4819103ea2ff40a08085180505060428141182907d66168c010282303a0c8c177056e01441d4807302c609040b082cb05d6163401782e500c60a240a880b7039231140fa81cb03222ff20fac0851825072e3918f0a832304b40c88085182a300c2e58c168393079c60c80851889047e0bb82b70fe6047c0ef8c210387068c0bb82cb0542070c0e584cf05d6162c2d5841b00fa072462441cb854205dc0e581c283e7287c3fe8aac839705dc15081a30596133c175858b0b56336c20d81c9800e122455641c399ae01f462041bb9a720e3c643414382861f5a0d8c1bb0362005451541bd8ade155400f41bb8362367451541b1857a06ec0d88d64837716a450a41b1881a2852063cb2b1449007e0de80c70376266c123801f17ce27ea063c1b113fa280427780c7100227fc23a871312a5031e0e181c90376266c0638953054a0b6c47340c78376266c0e185ab003e27ec0e480c7036227f4500876718cd070e50081c3140507260e489e7036227f450081cb1cc2280a0e5c1bb1e12266a0e4c793140202c40dd899b036227f45a988e71cc2325450141c3836239844fe41bb85ae254a00fc95305ae06c400f89fd133606ec0d889fd0b56070c5008df103520ae430e88008387070c0d882b91d7603320e1c95305922d4440040cd819a12640808f66837737cc50141b1836206ec6e9899a837706ec18841bd800621a20ddc1bb036306c40de8a0113f62f3c50141bd837a374c4cd82d90e0106c60018869038615940ec81b11e26068c5b289528387239c0e18477092e00f450185611ec9070e0018e9710d106f601e8a0283773ad42d489f8821b0af408641b3934e0b5c4ae40a5814a21520d7c1c3036600720d5c5350a820a5c71941a79b9a1ef20d2c6b30f11004601c8010825704ac1b341918322000c0e341a1864e027a0cbc2b71605065612b818b8a7637ba0c1c5490305061e03e8cd2830713846ae4173830605cc5ad418389c611ec0d983e682e714fc129870282df07fc799416b8876100c12f870306460dd204dc09b0e0905961958b5a82b705f42d885a5088e11a205dcf11026e02ec37a413f88ee04dc09f414f8ac60d6c2c58bbf0976160423b854703b217fc33b82fb0691052e0e386091ddd05263e580b114e1051e53680b10f8d050e40f80b10ebd04a62c5859905e1049e27a832c824322dc25f88b0820b0124001856503b2041405787f300e60d447a7860906cd045e2c684d8821b101c24d4109880e3632082c56503b209847c4869f015d03fe03884fa81f708b40cb81f281f31d3c0c640b985960adc05c405980b20dcc64540e988e23e3a071c2b704822e6206bc1a900b231ba06ac24703e902560be82b70b62012420580948183001406040d389da)))) (q (q (q (ReplayFast.packedGroup 6 0x35fc0018497081a00246e18107024a06e40328051007e00f410b86c08013014c04f4005808e1034029809f008e100c029847708de10341fb802d007e00140048125020e000c153803d1fe600ac02c88751b4638a44874005808e03f4075853b00a215242a0840300a600142f6847705da00b401c800b002a31246a28d311a5632bc1f886aa8017011c054840300a610341fb8ff307aa27d2004c0470806014426d8053000a11ec23c8947081a0fdc004801d03a600f4005800310e9002e4fa879f1c5a23d2004c0130ae61bba002cae1008e1034029809f033e011c2068051007a00cc23c805308060f6c016803f000a041c09282170349001601e8053008e100c187846f09b610341fb8039007e16b4234859b000a0a9c02c88751c0227d2002c00b000a00240e280371692125a023c039008d00b6029803900a200fc26d85490b5a01a424b8f4b0a76150429a802d0bda10ec738406989b616b412540598f621da43da8e0b0f01014e01c803f08d500e601f84db0b5a00e4732806d076213ec7a681df03da07ac03580690136102c11240398072136c2d6806b00a6027c14a8ac9050a07ac04140538b5a136c035803900a60162035c70500d6116202cc5ad007e03fc067846c80a7014430a806509b616b477d819f0072000c7b7803f1e9a1744142803d00b21c140b1805300fa022c169861881171a74085407d837e000c0f7816b017900e603e85ad09b6143c1d88051080200e4771407d8b5a116c02884db0a32090c28783b1033e000c2a4809f05a601f2041c0ff0a21017e27882e280a300fc3b6864109b6014475181370762022c27d40518b5a014404f81a101b2020c313405180a20304199805e80f301e4423405180a200fc2d6864109b63d3421e83a107523b8a028c03f0c822d7421e84db0b5a01441d08379075202d616f807280a3136c2d680be807f014423085ad09b6146401f81eb03da0b0432d82210452091c00182d300a216b422f8bc680a302d401f84db0b5a011c3948519009601440098b5d03d600f437f81bb1a7903966248075190d011e26d804680b3004c32e863d0ea21bfc02c872a808f16b4023850e816b136c2d68ea3081a3ee43948046807f000c2d69001016a00fc080810301e20392060c5ad018103968018f4d09b616b41a08eeb1c9d03361e989f4816b3d3426d85ad016a175439440b58b5a400204ec7ef05ae1fea046c93f097e24ca045c4770862185c32c4083868207b426d8c971ee60c1c095407b888a0b4402e80f70465006e00d800b038d00be453802e807315845df84bb06b6196401c85b880c313bc07c4025804a26ac16b8966804b009464a8199120900a615c8dd30199009601e8a6080330484014813f19a2047c67e801905f60d7c07681268033047c67e8cfb003233e407a8c9d19ea009417a838d07a20c642fa85331a0200541fe4029824204fc66880ed19ee04fc6688ca9024200a41f7810119f900a6654801919f233dc1a280f5193a17ec6bb8ffa8033050467d810f020203d403d8c73024200a404e801919ea0e641af8134803301840968019197a022c67f80f5193a023467e83d1016a170c2e380830aee046422483fa80c3027403d8c73024200a40458cff003232f467e80f5193a01841cc8d0719ea0f4407283fb07fa0fb42b480e71952069c076812f19a1039607a8c9d011a180c30085c50b9202d439c812f195203b4668409d80f631cc0908029011633fc67e80f5193a33dc1f5809d00c20e2c1cc8cf50bc217c4179409d811633fc67e8cf707d603d464e8019197a023403d8c73025a044467a83990896104c68086bf01ca12dc7e58a7a811704fc27b8cd08033051c67f808b025a0062045ccfd00f631cc0a38cff0752109c5f08cf501ea327404e8ca9011602d42e185f70e6208c467b409d80f631cc0a38cff013a04f40a0414799f601ec6398155027a051a0aac15500f631cc67d810f19fa03d464e860b073233d468383d100921e420aaccfb19fa01ec639812d06de043c305839919ea03d464e80250716373c0898085010e334467980ed044620c46548ced19c60fb40c285790782108200cc4271b2e00646b9413585fa35b46b141118cf63da405a40e799f6044417d8121005a0d7c19e83391f62082478f85a30b9a138421e85f9169e340c1cd8d011df62c3c00a8cff01ce13fc11c411f99f604040a34111822233ec0a080810202309a088ccfb028e33ec08781791f4204446548cf519f633f407a8c9d07a208244f38cf907da0e3467f89dd08ba047a088c11101da0482088ccf519f633f407a8c9d07a2009423283ad02c6044421f846d0b1e054422c8413084e0ddc67c411188ca334467a8cfd01ea32741e88111026a3e843c8413582c603d464e8135025e31cc65e802900c2183404e811e80f701ec67d41279952049c00f40f599f603d40a3c08519a103d607a81208283334409fc08519f504de26d8ea30b4e0ec45c18ee2824f0fb42e68cfe8243309c0408cfa823f0e740b68dce821f020461340f989ea352207bc6dd02a9039e1e48fd70039036672f809e81af04dc1a4817481a3397c09f40c181a237bc29a8dd70372064c2f48003007a0302068c4e30a92062c2ce8437030637bc29a86a3007a375c0dc81930b4617a47fb8ec10822114409340c18d6a21d44fa8e5b12b9) (ReplayFast.packedGroup 6 0x9fc00b805900461992014c01f002e0aa40048a110052005c041849b07ee02d40124029801200a400b8547005a16ac6e980cb0f3100b600f899d05ae00b200fc017001a374c1f4400d94220026004800d1c06005a006c057008612840068171036209fc011809b0c8e021c284400d9d76005a004c01f001a120c034800305b20022034c48305ba09fc01180438006029200fc051003e003400b82d90fb63aec0d8809b09de08fc284401f80a2007c0d480af002e3aec2c2864511d5007e00680030fa6007c0d8809b0559007e00182dd0086005a006c06d001a026404f886700d2014400680170ab2325441b801f07722c2c12a884a80d301b40068099002e027c4338b0107ee00a45be8535086201a400f409f80da3c2400b4099802e01b45808099081a200a04cc09f0052005c0578051004602645be40af813603a204fc0170b5600a46cc406d802e1fc403680510006215407481a901363aec39b406d80da120c011827f00ad010e75d8e48805300a42c5804300ad011e239804680873ad400b4029802e0ae40148b0f142500a604f800d0b32005c0578dd3057200a40d880bb019e1384028822f0086026c39f40cf8b32027c01480171ba60ae400f80bb001a2c0427384830012033c23a8b0f001e3c2462c89ea819f005c2068a10815f027c2cc80af036200a60148016815f13f400b82b91ba605c407c409f992a005e01e895d002e003443a80cf0f3e036c40380dd13ea02bc24180b116a6027c47a40dd873e285a04fc00d013d036e1d28a1681af093c1358a7716ca02a408981a30e66015425d8f130b2e138479b40cf803a285a066c5a30c7205bc02a401d8b620074734409f84fe027a05cca8f097e2a12010c98b0352214a00ec0210171004623c86a109c606bc00e8011083500260048836818f00f402a40c1807a26d43228024814339e47a640998a6a2f52018c4770a921594018801301420264218858303b219dc2ff834f0691026623b8e930aca02840f182c1063e00c4009832f0e1e2c6c23b854906ba02641a440a18062004c23b85490aca339478984bb0bc60c7c2c187251d7e0d741af80990e0e076c4c0403188ee3a4c5dc856508ee152479384af0cee0d3c01e8e5f1cfe34e469e80a106be07e40f4803101c9028672f847708623c4c695858b06920e345c186fe8133028404c40bf88fe3c8205ec00316ca226a05dc5ab16062c040808c95174209040c740b59c321494714407b815201ea057cebd00a1027e0118874813712fc0d8408b800600fa041c003001d01f6262805480df0a8c082406d80062152030c32b02e5014e15380ae809f301405d403f807a22da011c00900a2001e00383f31d6a162c011841b034600ce5b280368047008c1f981091d6a162c77d8d8d07ee32542c782a9061e013c25d8497041a05c427a80f91a2e004c01f8b1f045a00cc39180dd035500fe01b803f04020b5c4d1404f83462d946e38950800f06d402780070379013e011895d009e1e7c21f895d049e09ac02980a90b32138c0bc8151100e09b4514405396ca068c25d8055018e156416b815b134d013e127857d041e02a400f8ba90dda283201fc2d70fe1008e75d819f007a06ca00bc2d7134d0026028800903620014475400980a20184004801711c602dc011401780a20024030838b002e23c403788e9027601b4011c7db11e213b427e88bb0402015c6e982b909ea36bc68b401780a20184004801711ca23c42b484ed007e146c28f855909aa134c134826b099206141b88023015a013a01fc4ed0b4a111c56788ea80131dbc02988e311e213b400488e51c323a3c291830f0da22b5c285823d0fb5002603088f109da014c471806f11d200242ad801e801323c401f8475001101be792800991de00244754061802e005447a4017802e367447a4017802e01840378feb119d01be3b7838b00de0ae43ed8065036d01b63438def0372168c2718ad705a21c8c47788f100663b64799406180c2233c475843f00da16a40ca406d8fb63d7427688f080c313f46e982b900c223ba00bc68711c6035c6ce88f5002e014e3b7805311ca1bd47918192802f005c27080b7088a1f6c47884ed1176082c7ae8201119e2e541658af680a702c470a8df703460c3c6ee40519022267c06d88ed00a2325450f405181b60ad4476404585421872007c00f008a228c2f38050808b0b8c028800f0592014c44e8473007a229402284ed0ca22f2427280d310f5014e02885a3113e01b40078c9500a501be120863903723422036c83f00d70b6c01b4045890613f400780451ba6227a034c3b915c9014e73088a480a300f4452805100d2014c41f4069807a2294155886a80b30aa40a740539ba60b6442e4051913e0b8c3ea80a3006d011e6d68507071a122a01fc5a5088e0bfc269403989da0b8a01bc02d0426255401b802d118a3b246ad8982806f0fdc01b8983160200b41094037805a01bc462402d805a260c1558954805b001c786896c80570b5c4ed400b834606a43138a9c801315846824005800a10cc01f84db0b5a11a4236844d0a323b8c0048f4d0ba205140ef8de30a6e17fa004c0050b5a10cc01f8469089a02d2002c0470806014c26d80050a6a10c401e840d1fe60c3c1fb80cc800b001400484db0b5a359c28c4009808e014402984db08060014016803f0862)) (q (ReplayFast.packedGroup 6 0x342078c0391f32031a077c00501cd03b60bf800681d70b5c03140d181de00a204cc24f049a01ea041c13101ad015e041805705ae026201ec0d1005100be01e802e81d300f477b4029807a00a2006c03d0019008601e802081cf00f44c14079807a01e2015c03d0055027601e809c81cb00f40a140e3807a3f8206fc03d1c3d037601e888081b700f44ae40d9807a18da06bc03d0381034e01e8fe4819f00f453f40cd807a1c7a065c03d0da9030e01e8972817b00f444c40bb807a253a05cc03d138d02de01e89da816b00f44d440af807a28f2056c03d0f79029601e87cc814700f443240a1807a214a04fc03d108d026e01e888c813300f44ec4091807a209a046c03d0ff5022601e8ab6810f00f44954083807a2652040c03d12c901fe01e87ee80fb00f44cb407b807a2332039c03d12d101b601e86ba80d300f43c74063807a1e2202ec03d0f01016601e87a880af00f410f80590c9a015a02cc03d1569015e01e800305c6015c0a4820f1329015e01e839f156900e601c803e80ab238400540538786002a028c04902ee0adc08b8090809705e425640438e5a002a017c14302b23f84058825b029100a6021802903e6273a014c7c30052012c53380b1005d012e5568043073e273a021c2d7131501062d8817b032d00be107898a8053000c4564017936e191400b402396ca083c0d1807a802f00f44de40098012022200ac0091969002e003800b1d9200544df86450015005616c80150016191448d4015800e0aac005c03d002e2a7401481a30046002c55284df002a0b44121822d03fe144c27480ef1545002e0148017153a01040178017153a002c51c848701a62a8a020c029002e2a7402089c105b22484016c0070346014c01640418052001c0d180e3004500be5e48aa280532a8c00b8a9d08e6001c001889b001628e400a826f1b7e123c0548a59061e101437940238006226c0058a39002e2a7400a8823035209a4291848f061e0c540038d2914b1007e0d48ad2802f2a8c00f80170ad62a9200bc01f12f6033400b401f802a208c00f8aa512f62a8c001889b05ae270416580d6803f00544bd801f00aa3d340d182db12422d945e1889a801700540058aa512f6008c54e80b701b22a8c41180a300a9008e4bd8ffd0012002c55284dd002a111401182cb0b5e1674014882300ba09146dd402980120054222802300162a941658aa30b5e13742ce897b04022d4444d806305322e1a011c97b002f0b5c4e0400b802a002c54e80b709c22a8c411897b002e12ec0d180bc8017000c003889b0046208c0058ff48047000c44d8015004608cc0d18ff4804707fc7bb8aa2802f1ccc02a4015807a005c00a82d712f5005e3228016802b005400b803d0c8a270200bc357002b008c00b855105d20052011cc950029005e54c83a5002e015400fc82312f6028c5514017802e2a94411897b0006226c00f8b511539007e050897a802f208c27e80031136005400b8a9d1546102402a873312f5005e0d48ff4802b005401e8ffe802b2c042068f090006003c3d9891b1c5a0092004c0070092005400488aa802b005403f801e802b00540118016802b00541b680068047040c57140178046005c56c8ad1002a001c00481fb06da0a9c15b80f31596080c14188de8047007c578850515f1005601181a3061e2bc400f85490a8e2be42828015158e2ca45604023802e008a00fc0090085005e01480090a92151c2a68017173a2f4c017801500a2010402581a904222b045c6823b03a20a844e740178052005c028804b00ae15242a3854d00b200bc00a805500d20a9c2c2801e80d300542a685490a8e00bc00481a91582141427f84f5174d01660048ba316da08445c9404b80a200a40258057854e0742025c009005216542c88017045a015c5d1807f0095015e2a48547002a1b3a028c017001207f200bc02903c22edc2a38015002d012e0048adf010e2bc2014c0091f5a2be4004802900872b7c0408b9c805301fc014404196d607845d74029800e2bc428284a10082235457a8af10a0a00242a485950a8e16442a684cb1582183c2fb8ae303c22b540148fa506ba08d4574814d1bc22bb2020c0130b2616242a3854b07ee0dac1a8815d0da500b625f807c80532b542448ae6804700240fb401f8a92151c0464019807a29ca004c007003200240098bb680330024009804b03e22be403a8b18801b265c27689948013164c2a3852f00920064011800d06a200241d383ad0051003601e8049003216242a38591001a0eac2878ed10c6e2bec0408bd6801b00b41fb8049003215242a3801f022a0ec41b38ed1061e0154006868100820ee405c400d97c62f14254800d16fd007e02480190046164c29685290a8e14bc21483b3008612e47fb801e808713a42a380c280830f4c340402d809200640118e1d0ca636242c985470a5e0d441d38029875e10a401e8ff70c6e2f7a011c07108160cfc0208f0e80330064039401f83ca2eca00cc5290a62006415380df0521006600c85470125006615b804915c602045d7401789ea18dc5dd400d83ca2eda004c3af0dcd001e00b8645003e001c0848016800f007c0018029000e0144006800f140a009413f8009002e0aa40ec849b00320fdc0c48ca11666073c18b8313015a1052003c0090046007c001800710dd008e00f84830006) (ReplayFast.packedGroup 5 0x236c00340018012000400180a301ae083c05d40018012034c00a805701d613b4058826f05ae386474780ab04a20134291802709a60bd428180010bb217ac590851f0272046c2d2400980ae0094004806301a60044014801f09da024c6df802d008d004600f802500460024049806300560b5c009807f03720042015c4ed0a12001c11b82d700fe06e40534025812602ec00180248023138c27682d11bce106c25d846f00220c3c33c80f500a90096051820f01520a9c003804b0171008e0118009016a007c04d80bb00ae13b41008d5f09aa135c589852306de111c03c82c48047007c0028d6b05ae00340428f16802b0b5c00a4009800600940158023001100ae02b8025003e0274015809300b211cc01e4059804a007c27687128057015c39980c6804b02ec002801f004a01fc11d800d1ad602142854025806e016406d401f800a00ac03e401580060282002c005006e0b5c00a4005802a000c078801505ae0094249807f000a007a00ac0b90126001401480bb0006028c06080251cb6083c5b280690152020c0d48179011a2c441538015066e2eaa02ac44700a900ce00280b8803f007c0144025804a034405c402580e600940198007000604c40074033804a00cc54f8063062a15ac014406385ae0202019c06301a200ca031c30f03463d2c01481a901390096031802501a20c3c001800f015a024475e8e150052068c7a54025804a03461878fa1000d01ce16b807280c70b5c249803680772d94031826e8017014c079840501a20dd418e803b00150116195804481eb0dcc15f8f42801703d47a9800a812f06a4048403b812e048c01d8aea80ef0a8402b8091006e102410080d900ed0396594805680c7018c0588072813710fc01b843f05ae02e203ac91100ad0196001800880b305e40a989f702ae108a01ac2a109ea001c0248035189601640bb806500ea322202cc2a10092085201fc02f00b200fa03cc11301ed0166107807c805f05f45c8839f003a000c1d282b700b2015c01c802f000a091c01481290e85016602c801d0162018c1cf8003074a039402b802f05b618ac03c80c70ea62d441238409005101661cf801d00060e9404d80590ea608dc03980ff026603f207fc01d00060e7c1d280e514ee015a07ec0e5005e086a07cc09904d1034602980f307c500e601c80d0801710ac00540f7885a002a07ac42f001503ce21a800a817b36343304045880a0dd2004c009007e179c07880a28013002404f82db0141002605e80a105ae0114051858b0b1e0024007404585ae011405140bd80ae002c6ec80bc81e30b5c05040d181420b6c04f80e300ae03c402b80e30812))) (q (q (ReplayFast.packedGroup 4 0x14004840900de001a007c0890013001400180010bce007431f844102fe00242b280d503b217f400d80bf0295002600e8005000218fc01480090006003c0d480f8803b001c0028247003a0a8410e401d80ae192c001819f00520024057800f035201ac03d866d00b900262f38090800b002400285e7012200740cf8004803b00240638057005206b40734019809e0002002c0130009005605981b4800b002406c8001018e156400387dd000a002a009c0ed000100261cf8000800b033c2d240018002000c00284fd00720194000c009006e00041d28265000200bc009826f0346002400284fd00fe001c01086270812036401a4013800202540034009849e09ac0048001005e03a2004c009002600040208036802739e400380090002090416582b702ee012409480fa8013000400e8001006e001427e80091b5e01dc008c2db010d00260048007000a00a46f880c70002004403780130c59004604c8b5f00a10026000801d012e00a2002c005056e0002002c009000a00440d1803a800b000432580048023001c00880c7000a000c00085e700ae038c02f8f988023000c0508005000200240d18011005237d406e80e4802300c416d809e8013001400080e1000d00160448003007e0006002800900020064052808b01be3a3c6fc830f07ee) (ReplayFast.packedGroup 3 0x2d2006c0050016002401980570016001404680b70002005c2ad80a31eaa2444223804304da02ea005c009001a0004005805302ca001a006c0010016014c0798009008a06d2005c00905ae030c2ad84490b4a03bc00640098012002c0088075001d002e00d8001000e004c005401b8002014c3648006801f002400980628013001405d80030146003c0048068801f000400e800f003500760148005011a02ec0018b510145006e00280b880230b5c061400f888603140bc84030b7e016c08e815f1c0900260028001002e1bb402980b90d6e0002002c001073e00140088036800b000402b800f000a03343448f78800b)) (q (ReplayFast.packedGroup 2 0x2002c001021a101c0024003800206740018001081e3c6417380491b1214d41b686570f0e0bec038818f017a09246f78423040a032404740058092019c32b80710179000e0008ec9000d000600580010012000c0028061000d001600280cb05ae01b2005c009002a0002001c00300120014005800d0032) (ReplayFast.packedGroup 0 0x48007001600040038005000500066c680008017103c0004009857a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25398 : (runProg 6 (evenMask 217) (s25398,get4 s25398 0) p25398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h93 h104 h107 h116 h117 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25398 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5249 u36 36) u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1032,(R (R Z5677 u36 36) u107 107),Z1032,Z1032⟩,⟨Z2280,(R Z6759 u104 104),Z2280,Z2280⟩,Z3725⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5371,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u31 Z1353 31),(R Z5802 u107 107),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R Z2556 u117 117),(R Z6995 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u76 Z590 76),(R Z5460 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2885,(R (R Z7595 u28 28) u116 116),Z2885,Z2885⟩,Z4560⟩,⟨⟨Z811,(R (R (R Z5568 u48 48) u93 93) u117 117),Z811,Z811⟩,⟨Z1919,(R Z6444 u116 116),Z1919,Z1919⟩,(R u126 Z3195 126),Z4964⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5278 u48 48) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5698 u36 36) u117 117),Z1103,Z1103⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6796 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4060⟩,⟨⟨(R u65 Z428 65),(R (R Z5399 u48 48) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1425 84),(R Z5832 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2613,Z7122,Z2613,Z2613⟩,(R (R Z4374 u36 36) u93 93)⟩,⟨⟨Z632,Z5486,Z632,Z632⟩,⟨Z1744,Z6128,Z1744,Z1744⟩,⟨(R u57 Z2945 57),(R Z7687 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4624 u48 48)⟩,⟨⟨Z859,(R Z5593 u36 36),Z859,Z859⟩,⟨(R Z1974 u104 104),Z6524,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 (R u31 Z3230 31) 63),Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1219 84),Z5740,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2391 126),(R Z6840 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4196⟩,⟨⟨(R u76 Z477 76),(R (R Z5422 u93 93) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u31 Z1459 31),Z5860,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2668,Z7342,Z2668,Z2668⟩,Z4428⟩,⟨⟨Z683,(R (R Z5509 u36 36) u93 93),Z683,Z683⟩,⟨Z1764,Z6252,Z1764,Z1764⟩,⟨(R u121 Z2962 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4684⟩,⟨⟨Z908,Z5630,Z908,Z908⟩,⟨(R u57 Z2102 57),(R Z6636 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3359,Z5044⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5348 u117 117),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1277 121),(R Z5772 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2493,(R Z6922 u28 28),Z2493,Z2493⟩,Z4264⟩,⟨⟨Z531,Z5441,Z531,Z531⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5988,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 Z2815 126),Z7483,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4486 u36 36) u48 48)⟩,⟨⟨(R u71 Z746 71),(R Z5537 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1853,Z6340,Z1853,Z1853⟩,(R u121 Z3046 121),Z4937⟩,⟨⟨(R u84 Z998 84),(R Z5657 u36 36),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2183,Z6708,Z2183,Z2183⟩,Z3503,(R Z5215 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5682 u36 36),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2285,Z6771,Z2285,Z2285⟩,Z3752⟩,⟨⟨Z387,(R Z5378 u117 117),Z387,Z387⟩,⟨Z1381,(R Z5809 u107 107),Z1381,Z1381⟩,⟨Z2576,(R Z7000 u28 28),Z2576,Z2576⟩,Z4328⟩,⟨⟨(R u76 Z594 76),Z5468,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7627,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4572⟩,⟨⟨(R u1 Z825 1),(R Z5574 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1923 u117 117),Z6468,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3200 126),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5299 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z5703 u36 36) u117 117),Z1118,Z1118⟩,⟨Z2342,Z6811,Z2342,Z2342⟩,(R Z4076 u36 36)⟩,⟨⟨Z440,(R Z5404 u117 117),Z440,Z440⟩,⟨(R u84 Z1429 84),(R (R Z5839 u48 48) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2632,(R Z7217 u28 28),Z2632,Z2632⟩,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R Z650 u93 93),(R Z5491 u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1751,Z6188,Z1751,Z1751⟩,⟨(R u121 Z2949 121),(R Z7745 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4640⟩,⟨⟨Z882,Z5606,Z882,Z882⟩,⟨(R u71 Z2018 71),Z6532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126),Z5019⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5327 u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5745,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u63 Z2413 63),(R (R Z6846 u28 28) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4210⟩,⟨⟨(R u76 Z481 76),(R (R Z5427 u93 93) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1541 126),Z5956,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7361 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R Z4442 u48 48)⟩,⟨⟨Z691,(R (R Z5514 u48 48) u93 93),Z691,Z691⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z6276 u104 104),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4700⟩,⟨⟨Z917,Z5638,Z917,Z917⟩,⟨(R u121 Z2126 121),Z6652,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5354 u36 36) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5779 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2504 u104 104),Z6935,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4276⟩,⟨⟨(R u76 Z575 76),(R Z5446 u36 36),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1654 u95 95),Z6002,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2825,(R (R Z7529 u28 28) u116 116),Z2825,Z2825⟩,(R (R Z4500 u36 36) u117 117)⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u48 48),(R Z5549 u93 93),(R (R (R Z781 u12 12) u15 15) u48 48),(R (R (R Z781 u12 12) u15 15) u48 48)⟩,⟨(R Z1868 u116 116),(R Z6364 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3071,Z4950⟩,⟨⟨(R u84 Z1004 84),(R Z5664 u36 36),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2188,Z6715,Z2188,Z2188⟩,Z3521,(R Z5225 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5688 u36 36) u48 48),Z1077,Z1077⟩,⟨(R Z2289 u107 107),Z6776,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3794⟩,⟨⟨(R u1 Z396 1),(R Z5384 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1390 u95 95),(R Z5817 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7062,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4342 u48 48)⟩,⟨⟨(R u76 Z598 76),(R Z5473 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1717,Z6076,Z1717,Z1717⟩,⟨(R Z2926 u116 116),(R Z7645 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4584⟩,⟨⟨(R u65 Z843 65),(R Z5579 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6484,Z1931,Z1931⟩,(R u126 Z3204 126),(R Z4992 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5307 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z5714,Z1126,Z1126⟩,⟨Z2347,Z6818,Z2347,Z2347⟩,Z4092⟩,⟨⟨Z459,Z5410,Z459,Z459⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5844 u48 48),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2659,(R Z7256 u28 28),Z2659,Z2659⟩,(R Z4400 u93 93)⟩,⟨⟨Z654,Z5496,Z654,Z654⟩,⟨Z1755,Z6212,Z1755,Z1755⟩,⟨(R u121 Z2953 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4654 u48 48)⟩,⟨⟨(R u84 Z894 84),(R Z5613 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2023 71),(R (R Z6552 u28 28) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5336 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),(R Z5758 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6868,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4224⟩,⟨⟨Z491,Z5432,Z491,Z491⟩,⟨(R u126 Z1546 126),Z5970,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2738,(R Z7413 u28 28),Z2738,Z2738⟩,(R Z4456 u117 117)⟩,⟨⟨Z701,(R (R Z5522 u36 36) u93 93),Z701,Z701⟩,⟨Z1797,Z6296,Z1797,Z1797⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7852 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4716 u117 117)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5643 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2151,(R Z6680 u104 104),Z2151,Z2151⟩,Z3430,Z5195⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5359 u36 36) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1322,(R Z5784 u117 117),Z1322,Z1322⟩,⟨(R u57 Z2509 57),Z6953,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4288 u48 48)⟩,⟨⟨(R u76 Z579 76),(R (R Z5450 u36 36) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1658,(R Z6010 u104 104),Z1658,Z1658⟩,⟨(R u63 Z2836 63),Z7577,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4516⟩,⟨⟨(R u76 Z790 76),(R (R Z5556 u93 93) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1877,Z6404,Z1877,Z1877⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z4955⟩,⟨⟨(R u84 Z1013 84),(R (R Z5668 u36 36) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2207,Z6720,Z2207,Z2207⟩,Z3632,(R Z5235 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5271,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5693 u36 36),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2310,(R Z6783 u28 28),Z2310,Z2310⟩,Z3854⟩,⟨⟨(R u65 Z421 65),(R Z5388 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1421,(R Z5821 u48 48),Z1421,Z1421⟩,⟨(R Z2608 u116 116),Z7076,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4356 u117 117)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5478 u107 107),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R Z1734 u36 36),(R Z6094 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7668 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5588 u36 36),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6496 u28 28),Z1957,Z1957⟩,(R u126 Z3208 126),(R Z4997 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5316,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1196 8),Z5730,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u126 Z2384 126),Z6823,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u76 Z469 76),(R Z5418 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1438 84),(R Z5853 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2663 u116 116),Z7301,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4414 u93 93)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5501,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1760,Z6236,Z1760,Z1760⟩,⟨(R u121 Z2957 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4666 u48 48)⟩,⟨⟨(R u84 Z903 84),(R Z5619 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u57 Z2086 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3323,(R Z5037 u48 48)⟩⟩,⟨⟨⟨Z267,(R Z5343 u107 107),Z267,Z267⟩,⟨(R u121 Z1265 121),Z5766,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6891 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4240 u117 117)⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5437,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5978,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7448 u28 28) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4474 u36 36)⟩,⟨⟨(R u71 Z733 71),(R (R Z5527 u36 36) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),(R Z6312 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u63 (R u57 Z3029 57) 63),Z4924⟩,⟨⟨(R u84 Z952 84),(R Z5648 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6688 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3446,Z5209⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5364 u107 107),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1338,(R (R Z5796 u48 48) u107 107),Z1338,Z1338⟩,⟨(R u121 Z2541 121),Z6975,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u76 Z585 76),(R Z5455 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1680 u161 161),(R Z6022 u116 116),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7591 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4536⟩,⟨⟨(R u76 Z797 76),(R (R Z5562 u93 93) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1898,Z6428,Z1898,Z1898⟩,Z3120,Z4960⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5673 u36 36) u48 48) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2245,Z6745,Z2245,Z2245⟩,Z3644,(R Z5243 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5251 u36 36) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5678 u36 36) u107 107),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u76 Z2281 76),Z6764,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3726⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5375 u48 48),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u31 Z1358 31),(R Z5804 u107 107),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2560,(R Z6997 u28 28),Z2560,Z2560⟩,Z4320⟩,⟨⟨(R u76 Z591 76),(R Z5464 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2888,(R Z7596 u28 28),Z2888,Z2888⟩,(R Z4562 u48 48)⟩,⟨⟨(R u1 Z814 1),(R (R Z5570 u48 48) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z6448,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3197 126),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5699 u36 36),Z1105,Z1105⟩,⟨Z2332,Z6800,Z2332,Z2332⟩,Z4064⟩,⟨⟨(R u65 Z430 65),(R Z5400 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),(R Z5833 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2619,Z7127,Z2619,Z2619⟩,(R (R Z4376 u36 36) u93 93)⟩,⟨⟨(R Z646 u93 93),(R Z5488 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,(R Z6152 u104 104),Z1746,Z1746⟩,⟨(R u57 Z2946 57),(R Z7693 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4628⟩,⟨⟨Z864,(R (R Z5594 u36 36) u117 117),Z864,Z864⟩,⟨Z1975,(R Z6526 u116 116),Z1975,Z1975⟩,(R u63 (R u31 Z3231 31) 63),(R Z5014 u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5323 u117 117),Z141,Z141⟩,⟨(R u84 Z1221 84),Z5741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2393 126),(R Z6841 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u76 Z478 76),(R Z5423 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u31 Z1461 31),(R Z5864 u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2671,Z7352,Z2671,Z2671⟩,Z4432⟩,⟨⟨Z684,(R Z5511 u93 93),Z684,Z684⟩,⟨Z1765,(R Z6256 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2963 121),(R Z7765 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4686⟩,⟨⟨Z909,(R Z5632 u48 48),Z909,Z909⟩,⟨(R u121 Z2115 121),Z6644,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3412,Z5045⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5349,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1282 u93 93),Z5774,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2501 u104 104),Z6926,(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R Z4266 u36 36)⟩,⟨⟨(R Z545 u107 107),(R Z5443 u36 36),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1649,(R Z5990 u28 28),Z1649,Z1649⟩,⟨(R u126 Z2816 126),(R Z7491 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4488 u36 36) u48 48)⟩,⟨⟨(R u71 Z749 71),(R (R Z5538 u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6348,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z3048 121),(R Z4938 u93 93)⟩,⟨⟨(R u84 Z999 84),(R Z5658 u36 36),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2185,(R Z6710 u116 116),Z2185,Z2185⟩,Z3505,Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5259 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5684 u36 36),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u76 Z2286 76),Z6772,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),Z5379,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R (R Z5811 u107 107) u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7025 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4332⟩,⟨⟨(R u76 Z595 76),(R Z5469 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7633 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4576 u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z5575 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,Z6472,Z1924,Z1924⟩,(R u126 Z3201 126),(R Z4984 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5301,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R Z5705 u36 36),Z1123,Z1123⟩,⟨Z2344,Z6812,Z2344,Z2344⟩,Z4080⟩,⟨⟨Z446,Z5405,Z446,Z446⟩,⟨(R u76 Z1430 76),(R Z5840 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2639 u179 179),(R Z7253 u28 28),(R Z2639 u179 179),(R Z2639 u179 179)⟩,(R Z4390 u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z5492 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1752,Z6192,Z1752,Z1752⟩,⟨(R u121 Z2950 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4644⟩,⟨⟨Z884,(R Z5610 u48 48),Z884,Z884⟩,⟨(R u71 Z2019 71),(R Z6540 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126),(R (R Z5022 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5328 u36 36) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5748 u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z6847 u28 28),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,Z4212⟩,⟨⟨(R u76 Z482 76),(R Z5428 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1542 126),Z5962,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7392,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4444 u48 48)⟩,⟨⟨Z692,(R (R Z5517 u93 93) u117 117),Z692,Z692⟩,⟨(R (R Z1791 u3 3) u39 39),Z6284,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7817 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4702⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5639 u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2128 121),(R Z6656 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5356 u36 36) u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5780,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2505 u104 104),(R Z6936 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R Z4280 u107 107)⟩,⟨⟨(R u76 Z576 76),(R (R Z5447 u36 36) u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1655 u95 95),Z6004,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2826,(R Z7530 u28 28),Z2826,Z2826⟩,(R Z4504 u36 36)⟩,⟨⟨(R u76 Z785 76),(R (R Z5551 u93 93) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6382 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3079,(R Z4952 u93 93)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5665 u36 36) u48 48),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2194,Z6716,Z2194,Z2194⟩,Z3524,(R Z5227 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5265,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R (R (R Z5689 u36 36) u48 48) u117 117),Z1079,Z1079⟩,⟨Z2295,Z6779,Z2295,Z2295⟩,Z3799⟩,⟨⟨(R u1 Z398 1),(R Z5385 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z5818 u48 48),Z1391,Z1391⟩,⟨Z2596,Z7067,Z2596,Z2596⟩,(R Z4344 u48 48)⟩,⟨⟨Z599,(R (R Z5474 u48 48) u107 107),Z599,Z599⟩,⟨Z1720,Z6080,Z1720,Z1720⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7648 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R (R Z4594 u48 48) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5581 u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6486 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 Z3205 126),(R (R Z4993 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5308 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5715,Z1127,Z1127⟩,⟨(R u126 Z2377 126),(R Z6819 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4096 u48 48)⟩,⟨⟨Z460,(R Z5412 u117 117),Z460,Z460⟩,⟨(R u84 Z1435 84),(R Z5845 u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2660 u116 116),Z7287,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4404 u93 93)⟩,⟨⟨Z657,Z5497,Z657,Z657⟩,⟨Z1757,(R Z6216 u104 104),Z1757,Z1757⟩,⟨(R u121 Z2954 121),(R Z7753 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4656 u48 48)⟩,⟨⟨Z897,Z5614,Z897,Z897⟩,⟨(R Z2024 u104 104),(R Z6558 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3317,(R Z5029 u48 48)⟩⟩,⟨⟨⟨Z247,(R Z5338 u93 93),Z247,Z247⟩,⟨(R u57 Z1245 57),(R Z5759 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6871,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4228 u48 48)⟩,⟨⟨Z493,Z5433,Z493,Z493⟩,⟨(R Z1547 u93 93),Z5972,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7418 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4460⟩,⟨⟨Z702,(R (R (R Z5523 u36 36) u93 93) u107 107),Z702,Z702⟩,⟨Z1803,Z6300,Z1803,Z1803⟩,(R u57 Z3020 57),Z4722⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5644,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6682 u104 104) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3441,(R Z5196 u36 36)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),(R Z5360 u36 36),(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1331,Z5786,Z1331,Z1331⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4292⟩,⟨⟨(R u76 Z582 76),(R Z5451 u36 36),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),(R Z6012 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2857,(R Z7578 u28 28),Z2857,Z2857⟩,(R Z4520 u107 107)⟩,⟨⟨(R u76 Z791 76),(R (R Z5557 u93 93) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1879,Z6408,Z1879,Z1879⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4956⟩,⟨⟨(R u84 Z1017 84),(R Z5669 u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2210 u171 171),(R Z6721 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3635,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5694 u36 36) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,Z3866⟩,⟨⟨(R u65 Z422 65),Z5395,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1422 84),Z5823,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2610 u116 116),Z7081,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4360⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5481 u48 48),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1739,Z6100,Z1739,Z1739⟩,⟨(R u57 Z2939 57),Z7672,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4612 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5589 u36 36) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u104 104),Z6512,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z3209 126),(R (R Z4998 u36 36) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5317,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,(R Z5732 u48 48),Z1197,Z1197⟩,⟨(R u126 Z2386 126),Z6826,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4112⟩,⟨⟨(R u76 Z470 76),(R (R Z5419 u36 36) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),Z5854,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2664 u116 116),Z7314,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4416 u93 93)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5503 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1761,Z6240,Z1761,Z1761⟩,⟨(R u121 Z2958 121),(R Z7758 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4668 u48 48)⟩,⟨⟨(R u84 Z904 84),(R Z5622 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325,(R Z5039 u48 48)⟩⟩,⟨⟨⟨Z290,Z5344,Z290,Z290⟩,⟨(R u121 Z1270 121),(R Z5768 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2481,Z6895,Z2481,Z2481⟩,Z4244⟩,⟨⟨(R u76 Z520 76),Z5438,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5980,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2809 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4476 u36 36)⟩,⟨⟨(R u71 Z736 71),(R (R Z5529 u36 36) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1817 u107 107),Z6324,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 (R u57 Z3030 57) 63),Z4927⟩,⟨⟨Z958,Z5650,Z958,Z958⟩,⟨Z2164,Z6692,Z2164,Z2164⟩,Z3472,(R Z5210 u36 36)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R Z5366 u48 48),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1339,(R (R Z5797 u48 48) u107 107),Z1339,Z1339⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4304⟩,⟨⟨(R u76 Z587 76),Z5456,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z6026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z7592 u28 28) u104 104),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4540 u117 117)⟩,⟨⟨Z800,(R Z5564 u93 93),Z800,Z800⟩,⟨Z1899,(R Z6432 u104 104),Z1899,Z1899⟩,(R Z3121 u116 116),Z4961⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5674 u36 36) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6752,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3647,Z5245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5253 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5680 u36 36) u48 48),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u76 Z2283 76),Z6767,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3729⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5376,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u31 Z1360 31),(R Z5805 u107 107),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2564,(R Z6998 u28 28),Z2564,Z2564⟩,(R Z4322 u36 36)⟩,⟨⟨(R u76 Z592 76),(R Z5466 u48 48),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2897,Z7612,Z2897,Z2897⟩,(R Z4564 u48 48)⟩,⟨⟨(R u1 Z817 1),(R Z5572 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),Z6452,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3198 126),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5292 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,(R Z5700 u36 36),Z1113,Z1113⟩,⟨Z2334,Z6806,Z2334,Z2334⟩,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z431 65),(R Z5401 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5835,Z1427,Z1427⟩,⟨Z2620,Z7148,Z2620,Z2620⟩,(R Z4380 u93 93)⟩,⟨⟨Z647,(R Z5489 u48 48),Z647,Z647⟩,⟨Z1749,Z6172,Z1749,Z1749⟩,⟨(R u57 Z2947 57),(R Z7696 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4632⟩,⟨⟨Z869,(R Z5595 u36 36),Z869,Z869⟩,⟨(R Z1976 u104 104),(R Z6528 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5015⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),Z5324,(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,⟨Z1223,(R Z5743 u117 117),Z1223,Z1223⟩,⟨(R u126 Z2394 126),(R (R Z6843 u28 28) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4204⟩,⟨⟨(R u76 Z479 76),(R (R Z5424 u48 48) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5866,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2677,(R Z7356 u28 28),Z2677,Z2677⟩,(R Z4436 u107 107)⟩,⟨⟨Z686,(R (R Z5512 u93 93) u107 107),Z686,Z686⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),Z6268,(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u121 Z2964 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4688⟩,⟨⟨Z910,(R Z5633 u48 48),Z910,Z910⟩,⟨(R u121 Z2117 121),(R Z6646 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413,Z5048⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5350,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1288,Z5776,Z1288,Z1288⟩,⟨(R Z2502 u104 104),Z6931,(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R Z4268 u36 36)⟩,⟨⟨(R u76 Z573 76),(R Z5444 u36 36),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1652,(R Z5992 u28 28),Z1652,Z1652⟩,⟨(R u126 Z2818 126),(R Z7502 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4492 u36 36)⟩,⟨⟨(R Z754 u95 95),(R Z5540 u93 93),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1866 u104 104),Z6356,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z3059 121),Z4939⟩,⟨⟨(R u84 Z1001 84),(R Z5661 u36 36),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2186,(R Z6712 u116 116),Z2186,Z2186⟩,Z3517,(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5261 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5685 u36 36),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u76 Z2287 76),Z6773,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3757⟩,⟨⟨(R u1 Z392 1),Z5380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u95 95),(R (R Z5812 u107 107) u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7056,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4336 u107 107)⟩,⟨⟨(R u76 Z596 76),Z5470,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,Z6060,Z1706,Z1706⟩,⟨Z2913,Z7637,Z2913,Z2913⟩,Z4580⟩,⟨⟨(R u1 Z830 1),(R (R Z5577 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R Z6474 u104 104),Z1925,Z1925⟩,(R u126 Z3202 126),Z4985⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5303 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5710 u48 48),Z1124,Z1124⟩,⟨Z2345,(R Z6813 u104 104),Z2345,Z2345⟩,Z4084⟩,⟨⟨Z450,Z5406,Z450,Z450⟩,⟨(R u84 Z1431 84),(R Z5841 u48 48),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2655,(R Z7254 u28 28),Z2655,Z2655⟩,(R Z4392 u93 93)⟩,⟨⟨Z652,Z5494,Z652,Z652⟩,⟨Z1753,(R Z6196 u28 28),Z1753,Z1753⟩,⟨(R u121 Z2951 121),(R Z7747 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4650 u48 48)⟩,⟨⟨(R u84 Z891 84),Z5611,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2021 71),(R Z6548 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3304 126),(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5330 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z5750,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2429,Z6863,Z2429,Z2429⟩,Z4216⟩,⟨⟨Z485,(R Z5429 u93 93),Z485,Z485⟩,⟨(R u126 Z1544 126),Z5964,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2731,(R Z7393 u116 116),Z2731,Z2731⟩,Z4448⟩,⟨⟨Z699,(R Z5518 u93 93),Z699,Z699⟩,⟨Z1792,(R Z6288 u116 116),Z1792,Z1792⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7822,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4704⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5640,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z2131 u107 107),Z6664,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3427,Z5054⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5357 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5781,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2506 u104 104),Z6940,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z4284⟩,⟨⟨(R u76 Z577 76),(R Z5448 u36 36),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1656 u95 95),Z6006,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u63 Z2827 63),(R Z7568 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4506 u36 36)⟩,⟨⟨Z787,(R (R (R Z5552 u48 48) u93 93) u107 107),Z787,Z787⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6394 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4953⟩,⟨⟨(R u84 Z1008 84),(R Z5666 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2196,Z6717,Z2196,Z2196⟩,Z3559,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5690 u36 36) u48 48),Z1082,Z1082⟩,⟨Z2306,Z6780,Z2306,Z2306⟩,Z3800⟩,⟨⟨(R u65 Z415 65),(R (R Z5386 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u95 95),(R (R Z5819 u48 48) u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2605,Z7070,Z2605,Z2605⟩,Z4348⟩,⟨⟨Z609,(R Z5475 u107 107),Z609,Z609⟩,⟨Z1729,(R Z6084 u104 104),Z1729,Z1729⟩,⟨(R Z2928 u104 104),(R Z7649 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4596 u48 48) u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R Z5582 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6488 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3206 126),(R (R Z4995 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z5722 u107 107),Z1128,Z1128⟩,⟨(R u126 Z2380 126),Z6821,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4100⟩,⟨⟨(R Z462 u12 12),(R Z5413 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1436 76),(R (R Z5848 u48 48) u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2661 u116 116),Z7295,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z663,(R Z5499 u117 117),Z663,Z663⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨(R u121 Z2955 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4660 u48 48) u117 117)⟩,⟨⟨(R u84 Z901 84),Z5615,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u8 Z2046 8),(R Z6560 u28 28),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z3319,Z5034⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z5340 u36 36),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u57 Z1248 57),(R Z5761 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u127 127),Z6882,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4232⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5435,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u31 Z1554 31),Z5974,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7433,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4464⟩,⟨⟨Z703,(R (R (R Z5525 u36 36) u48 48) u93 93),Z703,Z703⟩,⟨(R Z1813 u107 107),Z6304,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z3021 57),Z4724⟩,⟨⟨(R u84 Z945 84),Z5645,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6684 u104 104) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3443,(R Z5201 u48 48)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5361 u36 36),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1336,(R Z5793 u107 107),Z1336,Z1336⟩,⟨(R u57 Z2518 57),Z6971,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4296⟩,⟨⟨(R u76 Z583 76),(R Z5452 u36 36),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),Z6014,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7589 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4524⟩,⟨⟨Z794,(R (R Z5559 u48 48) u93 93),Z794,Z794⟩,⟨Z1888,(R Z6412 u28 28),Z1888,Z1888⟩,(R Z3118 u116 116),(R Z4957 u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5670 u36 36),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2213 u171 171),Z6725,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3637,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5274,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5695 u36 36),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6794,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R u65 Z424 65),(R Z5397 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1423 76),Z5826,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2611,(R Z7097 u28 28),Z2611,Z2611⟩,Z4364⟩,⟨⟨Z626,Z5482,Z626,Z626⟩,⟨Z1740,Z6108,Z1740,Z1740⟩,⟨(R u57 Z2940 57),Z7682,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5591 u36 36) u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1972 u104 104),(R Z6514 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 Z3210 126),(R Z4999 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5318 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u8 Z1198 8),(R Z5736 u48 48),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u126 Z2388 126),Z6828,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4116⟩,⟨⟨Z473,(R Z5420 u93 93),Z473,Z473⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5855,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩,(R Z4422 u36 36)⟩,⟨⟨Z680,(R Z5504 u117 117),Z680,Z680⟩,⟨Z1762,Z6244,Z1762,Z1762⟩,⟨(R u121 Z2960 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4676⟩,⟨⟨(R u84 Z905 84),(R Z5623 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u57 Z2095 57),(R Z6568 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351,(R Z5040 u48 48)⟩⟩,⟨⟨⟨Z293,(R Z5345 u48 48),Z293,Z293⟩,⟨(R u121 Z1271 121),(R Z5769 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2484,Z6900,Z2484,Z2484⟩,Z4248⟩,⟨⟨(R u76 Z522 76),(R Z5439 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R u126 Z2812 126),(R Z7452 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4478 u36 36) u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5530 u36 36) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,Z6328,Z1846,Z1846⟩,(R u57 Z3033 57),(R Z4930 u48 48)⟩,⟨⟨(R Z969 u87 87),(R Z5653 u36 36),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2171,(R Z6704 u116 116),Z2171,Z2171⟩,Z3498,Z5211⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5369 u117 117),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1340,(R (R Z5799 u48 48) u107 107),Z1340,Z1340⟩,⟨(R u121 Z2547 121),Z6981,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4306⟩,⟨⟨(R u76 Z588 76),Z5458,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩,Z4544⟩,⟨⟨(R u76 Z803 76),(R (R Z5566 u48 48) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,Z6440,Z1902,Z1902⟩,(R Z3123 u116 116),(R Z4962 u117 117)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z5675 u36 36) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6754 u28 28),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,Z3649,(R Z5247 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5256 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5681 u36 36),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u76 Z2284 76),(R Z6769 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3732⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5377,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5808 u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2570,(R (R Z6999 u28 28) u116 116),Z2570,Z2570⟩,(R Z4324 u36 36)⟩,⟨⟨(R u76 Z593 76),Z5467,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7622,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4568⟩,⟨⟨(R u1 Z823 1),(R (R Z5573 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),(R Z6456 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3199 126),(R (R Z4972 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5296 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z5702 u36 36) u117 117),Z1114,Z1114⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,Z4072⟩,⟨⟨Z436,Z5403,Z436,Z436⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5838 u48 48),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2623,(R Z7205 u28 28),Z2623,Z2623⟩,(R Z4384 u93 93)⟩,⟨⟨(R Z649 u93 93),(R (R Z5490 u48 48) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1750,Z6176,Z1750,Z1750⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7727,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4636 u117 117)⟩,⟨⟨Z873,(R Z5596 u36 36),Z873,Z873⟩,⟨(R u71 Z2016 71),Z6530,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3301 126),Z5018⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5325,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1226 84),Z5744,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R Z6844 u28 28),Z2401,Z2401⟩,(R Z4208 u36 36)⟩,⟨⟨(R u76 Z480 76),(R Z5426 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1539 126),(R Z5869 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7359 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4440⟩,⟨⟨Z689,(R Z5513 u93 93),Z689,Z689⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6272,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4696 u117 117)⟩,⟨⟨Z915,(R Z5636 u48 48),Z915,Z915⟩,⟨(R u121 Z2119 121),(R Z6648 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3420,Z5049⟩⟩,⟨⟨⟨Z298,(R Z5353 u36 36),Z298,Z298⟩,⟨Z1296,Z5777,Z1296,Z1296⟩,⟨Z2503,Z6934,Z2503,Z2503⟩,Z4272⟩,⟨⟨(R u76 Z574 76),(R (R Z5445 u36 36) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1653 u95 95),Z5998,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R Z2821 u117 117),Z7511,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4496 u36 36)⟩,⟨⟨Z758,(R (R Z5544 u48 48) u93 93),Z758,Z758⟩,⟨(R (R Z1867 u104 104) u116 116),Z6360,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3069 u107 107) u127 127),(R Z4945 u48 48)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5663 u36 36) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2187,Z6714,Z2187,Z2187⟩,Z3519,(R (R Z5223 u36 36) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5262,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5687 u36 36) u48 48),Z1076,Z1076⟩,⟨(R u76 Z2288 76),(R Z6774 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3793⟩,⟨⟨(R u1 Z395 1),(R (R Z5383 u48 48) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1389 u95 95),(R Z5814 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7058 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4340⟩,⟨⟨(R u76 Z597 76),Z5471,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨(R (R Z2925 u104 104) u116 116),Z7642,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4582⟩,⟨⟨(R u65 Z840 65),(R Z5578 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z6476 u104 104),Z1928,Z1928⟩,(R u126 Z3203 126),Z4989⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5305,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z5711,Z1125,Z1125⟩,⟨Z2346,Z6817,Z2346,Z2346⟩,(R Z4088 u107 107)⟩,⟨⟨Z457,Z5409,Z457,Z457⟩,⟨(R u76 Z1432 76),(R (R Z5843 u48 48) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2658,(R (R Z7255 u28 28) u116 116),Z2658,Z2658⟩,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z653,(R Z5495 u117 117),Z653,Z653⟩,⟨Z1754,Z6208,Z1754,Z1754⟩,⟨(R u121 Z2952 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4652 u48 48)⟩,⟨⟨(R u84 Z892 84),Z5612,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2022 71),(R (R Z6550 u28 28) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3305 126),(R Z5026 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5333 u48 48) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5754 u48 48) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,Z6866,Z2431,Z2431⟩,(R Z4220 u107 107)⟩,⟨⟨Z486,(R Z5431 u36 36),Z486,Z486⟩,⟨(R u126 Z1545 126),Z5968,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2735,(R Z7397 u116 116),Z2735,Z2735⟩,Z4452⟩,⟨⟨Z700,(R Z5519 u93 93),Z700,Z700⟩,⟨Z1794,Z6292,Z1794,Z1794⟩,⟨Z3018,Z7850,Z3018,Z3018⟩,(R Z4712 u117 117)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5641,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2140,Z6672,Z2140,Z2140⟩,Z3428,Z5193⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5358 u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2507,Z6951,Z2507,Z2507⟩,(R Z4286 u48 48)⟩,⟨⟨(R u76 Z578 76),(R Z5449 u36 36),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1657 u95 95),Z6008,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u63 Z2830 63),Z7571,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4508 u36 36)⟩,⟨⟨Z788,(R (R Z5553 u93 93) u107 107),Z788,Z788⟩,⟨Z1871,(R Z6396 u116 116),Z1871,Z1871⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4954 u36 36)⟩,⟨⟨(R u84 Z1010 84),(R Z5667 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,Z3613,(R Z5233 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5270 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5691 u36 36) u48 48),Z1088,Z1088⟩,⟨Z2308,Z6781,Z2308,Z2308⟩,Z3823⟩,⟨⟨(R u65 Z418 65),(R Z5387 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1393 u95 95),(R Z5820 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2607 u116 116),(R Z7072 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4352⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5476 u107 107),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1732,Z6092,Z1732,Z1732⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7651 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4600 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5584 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6492,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3207 126),(R Z4996 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5315 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5723 u107 107),Z1182,Z1182⟩,⟨(R u126 Z2382 126),Z6822,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4104⟩,⟨⟨(R u76 Z467 76),Z5415,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5850 u48 48),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2662 u116 116),(R Z7297 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4412 u93 93)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5500,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1759,Z6232,Z1759,Z1759⟩,⟨(R u121 Z2956 121),(R Z7756 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4664 u48 48)⟩,⟨⟨(R u84 Z902 84),(R (R Z5618 u48 48) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2083,(R (R Z6562 u28 28) u116 116),Z2083,Z2083⟩,Z3321,(R Z5036 u48 48)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5342,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1256,Z5765,Z1256,Z1256⟩,⟨(R (R Z2452 u107 107) u127 127),Z6889,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4236⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5436 u48 48),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5976,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7445 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4472 u36 36)⟩,⟨⟨Z704,(R (R Z5526 u36 36) u93 93),Z704,Z704⟩,⟨Z1814,Z6308,Z1814,Z1814⟩,(R u57 Z3022 57),Z4922⟩,⟨⟨(R u84 Z947 84),(R Z5647 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6686 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3445,Z5206⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5363,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1337,(R Z5794 u107 107),Z1337,Z1337⟩,⟨(R u121 Z2535 121),(R Z6972 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u76 Z584 76),Z5454,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1672 1),Z6020,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7590 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R Z4528 u48 48)⟩,⟨⟨(R u76 Z796 76),(R Z5561 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6424,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R Z3119 u116 116),(R Z4959 u48 48)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5672 u36 36) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2242,Z6728,Z2242,Z2242⟩,Z3642,(R Z5240 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5275,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5696 u36 36),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6795,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4056⟩,⟨⟨(R u65 Z427 65),(R Z5398 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1424,Z5829,Z1424,Z1424⟩,⟨(R Z2612 u116 116),Z7107,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4372 u93 93)⟩,⟨⟨Z629,Z5483,Z629,Z629⟩,⟨Z1741,Z6112,Z1741,Z1741⟩,⟨(R u57 Z2941 57),(R Z7683 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4616 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5592 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u104 104),(R Z6516 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 (R u31 Z3229 31) 63),(R Z5000 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5320 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u8 Z1202 8),Z5738,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u126 Z2390 126),Z6833,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4192⟩,⟨⟨Z476,(R Z5421 u93 93),Z476,Z476⟩,⟨(R u31 Z1458 31),(R Z5858 u117 117),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2667,(R Z7333 u28 28),Z2667,Z2667⟩,(R Z4424 u36 36)⟩,⟨⟨Z681,Z5506,Z681,Z681⟩,⟨Z1763,Z6248,Z1763,Z1763⟩,⟨(R u121 Z2961 121),(R Z7763 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4680 u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5625 u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2100 57),Z6632,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3353,Z5042⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5346,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1276 121),(R Z5771 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2487,Z6920,Z2487,Z2487⟩,(R Z4260 u93 93)⟩,⟨⟨(R u76 Z525 76),Z5440,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1614 31),Z5986,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u126 Z2813 126),(R Z7463 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4484 u36 36)⟩,⟨⟨(R u71 Z742 71),(R Z5534 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1848,(R Z6332 u104 104),Z1848,Z1848⟩,(R u57 Z3034 57),Z4935⟩,⟨⟨(R u84 Z997 84),(R (R Z5656 u36 36) u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2177,Z6706,Z2177,Z2177⟩,Z3500,Z5212⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5370,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1341,(R (R Z5800 u48 48) u107 107),Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4308⟩,⟨⟨(R u76 Z589 76),Z5459,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2884,(R Z7594 u28 28),Z2884,Z2884⟩,Z4548⟩,⟨⟨(R Z808 u72 72),(R (R Z5567 u48 48) u93 93),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1908,(R Z6442 u116 116),Z1908,Z1908⟩,(R u126 (R u121 Z3156 121) 126),Z4963⟩,⟨⟨Z1023,(R (R (R Z5676 u36 36) u107 107) u117 117),Z1023,Z1023⟩,⟨Z2279,Z6758,Z2279,Z2279⟩,Z3665,(R Z5248 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25398 ok25398)
