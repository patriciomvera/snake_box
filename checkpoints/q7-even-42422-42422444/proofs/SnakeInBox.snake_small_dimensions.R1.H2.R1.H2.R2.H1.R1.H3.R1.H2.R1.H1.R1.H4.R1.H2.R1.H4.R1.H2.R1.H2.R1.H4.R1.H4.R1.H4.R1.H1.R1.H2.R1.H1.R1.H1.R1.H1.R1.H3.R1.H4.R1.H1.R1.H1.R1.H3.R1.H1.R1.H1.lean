import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837764098019508268) (lf 1044953873959813188) (lf 90117)) (node (lf 88255274414894044227608580) (lf 837768493448773684) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 116561454579844) (lf 1130500272888872972) (lf 116561454579844) (lf 116561454579844)) (node (lf 132507192107217) (lf 8781325793804024987656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 221195) (lf 116557293060180) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 102262635151418) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1103500666028621846) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 7010456379322219577356) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 8264952078723155656732) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 112157300392012) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 1103478676869480486) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 1044925283570057238) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 918826689671823400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 126451891093604) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7453277329477995986980) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204359) (lf 864790093561856052) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 918833287144243252) (lf 6912548903) (lf 6912548903)) (node (lf 5436399625) (lf 1130534357749841932) (lf 5436399625) (lf 5436399625)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 1035947770123173978) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1080966172667363386) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1130522264061280282) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293455) (lf 7453223273088327909388) (lf 3293455) (lf 3293455))) (node (node (lf 14295408787) (lf 864776898415689756) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 1008922871877861460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126020317460381850) (lf 1130534359494672422) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408201) (lf 1044953870872805398) (lf 3408201) (lf 3408201))) (node (node (lf 2214846491) (lf 92367030665256) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405471) (lf 1103458883646619656) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870068535266394278) (lf 1103500669249847366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 7674728331454972461094) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 864793387331960843) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 981883682867068980) (lf 3288670245) (lf 3288670245)) (node (lf 99740291179273090748661770) (lf 1130511268542185492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7969876220142187741192) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 9060679780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 954868682172563520) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369477) (lf 138001997414432) (lf 48933972369477) (lf 48933972369477)) (node (lf 3244321) (lf 7453376395475658784780) (lf 3244321) (lf 3244321))) (node (node (lf 10256777031044682629126) (lf 85769021325340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 119854821228630) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 855780694075883568) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 7453376403172240179226) (lf 3424597) (lf 3424597))) (node (node (lf 999903581552459926) (lf 864785694508711980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953567408) (lf 1103486371437723656) (lf 12953567408) (lf 12953567408)) (node (lf 1630363545428901930) (lf 1130525566220091472) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 7305766433879904206896) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 105559827677195) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 864793389747929146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 16779215084) (lf 6051198665889813790732) (lf 16779215084) (lf 16779215084))) (node (node (lf 2214731785) (lf 7527028272577902870556) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 105560230625344) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1130507971080994852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 7453223277486374420500) (lf 3391789) (lf 3391789))) (node (node (lf 50031738740763) (lf 8855247895680004816936) (lf 50031738740763) (lf 50031738740763)) (node (lf 991297) (lf 1080983764853358682) (lf 991297) (lf 991297)) (node (lf 1859683) (lf 1103512762401538096) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 936856480001851424) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 94566053756972) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1103512759717183496) (lf 15235375299) (lf 15235375299)) (node (lf 7449960495) (lf 6051162634893771505672) (lf 7449960495) (lf 7449960495)) (node (lf 85770967646236) (lf 1044946176975650878) (lf 85770967646236) (lf 85770967646236))))) (node (node (node (node (lf 286731) (lf 954857688331354156) (lf 7969930297422576746566) (lf 286731)) (node (lf 99517413531813) (lf 7822284277342989189172) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912860231) (lf 1130511268005314572) (lf 6912860231) (lf 6912860231)) (node (lf 132507191877809) (lf 747672307484590088) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 116555346771979) (lf 1269899) (lf 1269899)) (node (lf 837765199746654346) (lf 981886980462428218) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 3227913) (lf 8191048000041778364428) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 7084387479601361141788) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 1080976068808933452) (lf 97318390276241) (lf 97318390276241)) (node (lf 50033349713947) (lf 1103489671985922086) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506491) (lf 1044926383081701398) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 954855488033030184) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 126451891126374) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135805726957799) (lf 1130517868833275972) (lf 135805726957799) (lf 135805726957799)) (node (lf 3285391) (lf 1044939578160955428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 1008905281637974068) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 954862083760619572) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973254153) (lf 134700106776596) (lf 5973254153) (lf 5973254153)) (node (lf 2007267) (lf 7453250292487068925960) (lf 2007267) (lf 2007267))) (node (node (lf 112711552966797) (lf 119853881704459) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 8043699256020504772672) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422757008) (lf 134701180551200) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162391) (lf 7453232280287582666764) (lf 3162391) (lf 3162391))) (node (node (lf 12147990677) (lf 954848890023739420) (lf 12147990677) (lf 12147990677)) (node (lf 434227) (lf 116555346903124) (lf 434227) (lf 434227)) (node (lf 6510338139) (lf 1103489672254357546) (lf 6510338139) (lf 6510338139)) (node (lf 3195211) (lf 972862187813208090) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299262110) (lf 1130485978969063432) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 138004280164422) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 1044953871946547238) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 1008908580441292858) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 1008905280631341108) (lf 97318121824421) (lf 97318121824421)) (node (lf 981896882577490058) (lf 1103496267847827476) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958565) (lf 1044943974328483848) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 1080990363466727526) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1035933474257289280) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 134704670638112) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195173) (lf 8781559983183671934988) (lf 3195173) (lf 3195173))) (node (node (lf 14563860617) (lf 1035913684256079900) (lf 14563860617) (lf 14563860617)) (node (lf 134152566636692) (lf 123153356161110) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287299617) (lf 1130511270421233712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359063) (lf 747687700647411744) (lf 3359063) (lf 3359063))) (node (node (lf 10625756967207516225564) (lf 918828890037256236) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 15906480301) (lf 1130534362313244752) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 7305793463174249873470) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 105562445267008) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 864793391090106426) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1130496975025029142) (lf 130305886871693) (lf 130305886871693)) (node (lf 25636356158) (lf 7010429357724455305228) (lf 25636356158) (lf 25636356158))) (node (node (lf 5436088337) (lf 6641602571436743295004) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 8855473088855513284672) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 1130512369127571492) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178801) (lf 7453250299084138692628) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 8264979106917989695528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120606761) (lf 1035947769116541018) (lf 8120606761) (lf 8120606761)) (node (lf 6778806307) (lf 1103490773108179006) (lf 6778806307) (lf 6778806307)) (node (lf 3514795) (lf 999917870841004064) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 981879284820557868) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1103464381473275916) (lf 55531042021443) (lf 55531042021443)) (node (lf 131957436235950) (lf 7453115184498247565320) (lf 131957436235950) (lf 131957436235950)) (node (lf 810740300963545128) (lf 8191327250706466537534) (lf 810740300963545128) (lf 810740300963545128))))) (node (node (node (node (lf 548899) (lf 1008900880973791243) (lf 8191291228506517274698) (lf 548899)) (node (lf 6641602578041397330052) (lf 864790091213045812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457193447558) (lf 1103496267310956556) (lf 126457193447558) (lf 126457193447558)) (node (lf 132506789224625) (lf 127552475889672) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217805837) (lf 119855827861590) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1008908578226700346) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1130496975293464602) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 891789696731185164) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 837755299309240348) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1080980466318360660) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1130514568285077542) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522881) (lf 7674701301061115166742) (lf 3522881) (lf 3522881))) (node (node (lf 1279038238836817932) (lf 8265123222106065813544) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 137998776573974) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 134705745264708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457393) (lf 7453277330577507614758) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 98963160465419) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1008905279020646452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1103473178103300116) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 1044931879700398088) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980976582794) (lf 123152416636939) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 792728653582860428) (lf 918839885153534016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 138000118136864) (lf 6107603027) (lf 6107603027)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 14295670933) (lf 8486484144393913319452) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 8855473099850629562452) (lf 12550840499) (lf 12550840499)) (node (lf 6376087631) (lf 1130514568553513002) (lf 6376087631) (lf 6376087631)) (node (lf 3457357) (lf 6272640667264605274138) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 810742498040643628) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 1103472077786349576) (lf 4362592305) (lf 4362592305)) (node (lf 131957033582760) (lf 1130517869235929162) (lf 131957033582760) (lf 131957033582760)) (node (lf 3219847) (lf 1044939578563608618) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 102263910383674) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289447) (lf 98964100382772) (lf 128104984289447) (lf 128104984289447)) (node (lf 119860392116362) (lf 1130525562193559572) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007221) (lf 1044949471886704648) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 131948912394251) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8265123235300205346880) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 16846225440) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227943) (lf 7969687075554907602964) (lf 3227943) (lf 3227943))) (node (node (lf 14496743572) (lf 774711502937882664) (lf 14496743572) (lf 14496743572)) (node (lf 516119) (lf 126451891093590) (lf 516119) (lf 516119)) (node (lf 12986944728738332016672) (lf 1103496269726875696) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359067) (lf 765703198936973344) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1103496267042521096) (lf 13356277955) (lf 13356277955)) (node (lf 7584211051) (lf 134705745477726) (lf 7584211051) (lf 7584211051)) (node (lf 123154362793995) (lf 1044942878440718398) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 2751537157) (lf 1008918476045942860) (lf 2751537157) (lf 2751537157)) (node (lf 58827831877675) (lf 8265096210403906191418) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1130507970141470742) (lf 130305886822541) (lf 130305886822541)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907))) (node (node (lf 14026940557) (lf 8043555121041219354652) (lf 14026940557) (lf 14026940557)) (node (lf 62125695639569) (lf 1080969471739166784) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526963769431) (lf 1130517866685792292) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 8191291198819703324692) (lf 3309873) (lf 3309873))) (node (node (lf 120407060603027) (lf 864783493203755048) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 123152416669792) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603345245797105732) (lf 1130517868430622782) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457381) (lf 7231871364596804927524) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275619) (lf 1035922479141126188) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778560517) (lf 134699569905676) (lf 6778560517) (lf 6778560517)) (node (lf 1974385) (lf 1044916486537379848) (lf 1974385) (lf 1974385)) (node (lf 954855489039663144) (lf 7674737355146901635140) (lf 954855489039663144) (lf 954855489039663144))))) (node (node (node (node (lf 1204357) (lf 94567328989228) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 864790092555223092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436399685) (lf 1130525561656688652) (lf 5436399685) (lf 5436399685)) (node (lf 1085498367650955440) (lf 1044925282630533128) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86321394720901) (lf 131950455947350) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351106279510458404) (lf 102262635266106) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096337) (lf 1130511268944838682) (lf 7584096337) (lf 7584096337)) (node (lf 3162383) (lf 999876089398689804) (lf 3162383) (lf 3162383))) (node (node (lf 29139004465157) (lf 864776896133988380) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607889) (lf 981901274113589332) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245001371) (lf 1130525563401519142) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 8781505945485701529622) (lf 3227975) (lf 3227975))) (node (node (lf 10537353356) (lf 1008898682622050344) (lf 10537353356) (lf 10537353356)) (node (lf 532543) (lf 138001460928574) (lf 532543) (lf 532543)) (node (lf 135805726941351) (lf 1103492972668338246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 7453340380972290916390) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 98964099989515) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 8265123228703135580212) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979623499) (lf 1130500273425743892) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 1044939576281907208) (lf 2056403) (lf 2056403))) (node (node (lf 385041) (lf 7114358795) (lf 385041) (lf 385041)) (node (lf 1062946280693858444) (lf 954868680830386240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 138001460477984) (lf 14295916691) (lf 14295916691)) (node (lf 3490077) (lf 7231979437793722482700) (lf 3490077) (lf 3490077))) (node (node (lf 117110136283269) (lf 1008892085552283676) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 1080980466855444564) (lf 12550824083) (lf 12550824083)) (node (lf 123160269373598) (lf 1130525563669954602) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211601) (lf 7453250302382673575962) (lf 3211601) (lf 3211601))) (node (node (lf 14966579355) (lf 837764095804915756) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 1103475376321282056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441021) (lf 1044943976610185258) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 105562176667712) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 7822284280641524072506) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495239061920104516) (lf 1130534358286712852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056379) (lf 1071984263790706696) (lf 2056379) (lf 2056379))) (node (node (lf 1140957193) (lf 131950724448368) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 981890279936835648) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070629994644) (lf 1130496975964553252) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195179) (lf 891794094777696276) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 810740297675210792) (lf 1269787) (lf 1269787)) (node (lf 532533) (lf 1008926170412744794) (lf 532533) (lf 532533)) (node (lf 15101313240) (lf 1103503966308384816) (lf 15101313240) (lf 15101313240)) (node (lf 3490139) (lf 891809487940616224) (lf 3490139) (lf 3490139))) (node (node (lf 3422904355) (lf 981879282807259180) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 1103503963624030216) (lf 13624729795) (lf 13624729795)) (node (lf 7584211023) (lf 134706148212846) (lf 7584211023) (lf 7584211023)) (node (lf 85770967482396) (lf 8191246185913173721150) (lf 85770967482396) (lf 85770967482396)))) (node (node (node (lf 11342585993) (lf 112159515148364) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532267570048622602) (lf 8855392020763685584954) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1130512368188047382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293443) (lf 8781316788803793485836) (lf 3293443) (lf 3293443))) (node (node (lf 936845489248239752) (lf 7527082315773431414812) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 91882494649641645491159056) (lf 112158239801420) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8120901717) (lf 134705745002532) (lf 8120901717) (lf 8120901717)) (node (lf 3473717) (lf 7010501420816051503126) (lf 3473717) (lf 3473717))) (node (node (lf 6862900449933387776138) (lf 864783494545932328) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814629402) (lf 1080987063388291168) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603345245796859940) (lf 1130525565012131902) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3408231) (lf 1044926384021225508) (lf 3408231) (lf 3408231))) (node (node (lf 55528894341157) (lf 1035922480349102124) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1103473177566429196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1657386792661942320) (lf 7231799291609604079624) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 92368037412904) (lf 7969930296323065118788) (lf 92368037412904) (lf 92368037412904)))))) (node (node (node (node (node (lf 155653) (lf 864785690750451723) (lf 1044957172494745668) (lf 155653)) (node (lf 95119098552483) (lf 837768493851426868) (lf 95119098552483) (lf 95119098552483)) (node (lf 954875284410613892) (lf 1103486371706159116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192107185) (lf 693629111553441800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 352267) (lf 116554944118795) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 8265123232001670463546) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 1130525562327777302) (lf 7449747535) (lf 7449747535)) (node (lf 3383707) (lf 7305604284502109274124) (lf 3383707) (lf 3383707))) (node (node (lf 3422773267) (lf 810733701544968220) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849705) (lf 112158239916108) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232909905995) (lf 1130500274633703462) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391803) (lf 7010510428015306260502) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 918826691014000680) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 131948912394340) (lf 105015911211163) (lf 105015911211163)) (node (lf 1612349146651181126) (lf 1103490773510832196) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3457387) (lf 1044931881579446308) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 864790088797028363) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 918833288083767348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 1103464382010146836) (lf 5973270537) (lf 5973270537)) (node (lf 1666395640378834994) (lf 7453232278088559411208) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 95118293049477) (lf 1035947770391609434) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 102262635315258) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1130525562596212762) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326223) (lf 7674584201973245181964) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626131) (lf 918820093004709916) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497287824) (lf 8855446078252865290324) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9224371956382669815962) (lf 1130500274902138922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457353) (lf 1071984264730230806) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 1080956277599633448) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 1130480481410842632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8781695141208057757862) (lf 1103503967784779846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375481) (lf 7674737338654227218470) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630618117) (lf 981886982408585274) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 1008905279289163828) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385855918090) (lf 1103490770289606676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 1044942874816839688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 8053882891) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 981890277923536960) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 138002265882656) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 7674755338759085572108) (lf 3277089) (lf 3277089))) (node (node (lf 86871553228934) (lf 1080949679992897564) (lf 86871553228934) (lf 86871553228934)) (node (lf 134152566751396) (lf 123152013983830) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690018385) (lf 1103486374122078256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473749) (lf 8781559990880253329434) (lf 3473749) (lf 3473749))) (node (node (lf 53330676293661) (lf 7822338316140471222316) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581232) (lf 1130507969201946632) (lf 1581232) (lf 1581232)) (node (lf 1630361895557480490) (lf 134705745363024) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 1044939578966261808) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 1044928033423917192) (lf 8486367067296275890234) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 1130493676490096662) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449862207) (lf 6124985642184786214924) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288473609) (lf 8043537106642709839900) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1080969471202197568) (lf 16040583343) (lf 16040583343)) (node (lf 12617996333166656897094) (lf 1103489671851704356) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3457325) (lf 1044925283435839508) (lf 3457325) (lf 3457325))) (node (node (lf 50031738707987) (lf 810740299956912168) (lf 50031738707987) (lf 50031738707987)) (node (lf 991273) (lf 119854821310554) (lf 991273) (lf 991273)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 972885277557686304) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 8265123224305089069100) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1130534357481406472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507192058031) (lf 6124949611188743929864) (lf 132507192058031) (lf 132507192058031)) (node (lf 85769960259595) (lf 7969930293024530235454) (lf 85769960259595) (lf 85769960259595))))) (node (node (node (node (lf 548875) (lf 94567328825388) (lf 1044949476047454278) (lf 548875)) (node (lf 95119098552453) (lf 864790090273521716) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912925767) (lf 1103490769752735756) (lf 6912925767) (lf 6912925767)) (node (lf 132507057856721) (lf 882780298318970888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400971) (lf 1080980467862077524) (lf 1400971) (lf 1400971)) (node (lf 837764100167843978) (lf 8855419042361449857082) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 137999044313114) (lf 6375989319) (lf 6375989319)) (node (lf 3260681) (lf 8781343810401557757964) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 7527109337371195686940) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 1008922871206690900) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558297154224275530) (lf 1130511269750145062) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 1044931880639922198) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 1008898681950879784) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998013082) (lf 1080990362460094566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131407277777095) (lf 1103500669115629636) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375473) (lf 1044942876695887908) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597579) (lf 98965107015732) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954862084163272756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352457) (lf 137998641659924) (lf 5973352457) (lf 5973352457)) (node (lf 2007251) (lf 1044928581165465608) (lf 2007251) (lf 2007251))) (node (node (lf 6346382602072256233604) (lf 119856096428122) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 8265060184905422045248) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430928) (lf 137999715434528) (lf 131956429430928) (lf 131956429430928)) (node (lf 3227927) (lf 1044926382410612748) (lf 3227927) (lf 3227927))) (node (node (lf 14295474325) (lf 85769021210652) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 1080980466318475348) (lf 3959857203) (lf 3959857203)) (node (lf 6510338135) (lf 1130511270018580522) (lf 6510338135) (lf 6510338135)) (node (lf 3260747) (lf 999883785980084250) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 810742496698466348) (lf 4228112411) (lf 4228112411)) (node (lf 105565935485086) (lf 1130488177992351752) (lf 105565935485086) (lf 105565935485086)) (node (lf 132506789404841) (lf 1103512763877933126) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473785) (lf 1071984265803972646) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000343173) (lf 102261292744715) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1035926877187637300) (lf 92919941079177) (lf 92919941079177)) (node (lf 112163810721930) (lf 1130517865612050452) (lf 112163810721930) (lf 112163810721930)) (node (lf 958549) (lf 8781541966586139164680) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 126451891093515) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 105560230510656) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 134705073340448) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260709) (lf 1044949472155140108) (lf 3260709) (lf 3260709))) (node (node (lf 14563844233) (lf 1080949679992946716) (lf 14563844233) (lf 14563844233)) (node (lf 516147) (lf 7114358870) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 1103490772168654896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408215) (lf 765702099425329184) (lf 3408215) (lf 3408215))) (node (node (lf 87046201075363972919820304) (lf 954857684774584364) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 1130512367248523272) (lf 5033746499) (lf 5033746499)) (node (lf 131957301805228) (lf 1103503968992739416) (lf 131957301805228) (lf 131957301805228)) (node (lf 3506559) (lf 7453367415764194721854) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 105562176946240) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 8486421110491804434490) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323589) (lf 1103478675795738646) (lf 130306155323589) (lf 130306155323589)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 7527046286976412385308) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 1035933475465379904) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973401685) (lf 1103492970386636836) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 8191210134026410508308) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 837761896781660200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705065) (lf 1080983764853407834) (lf 8120705065) (lf 8120705065)) (node (lf 7181492323) (lf 1130512370872401982) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 130857453862944) (lf 3375461) (lf 3375461))) (node (node (lf 15235113123) (lf 1008900881242652716) (lf 15235113123) (lf 15235113123)) (node (lf 5704884293) (lf 1130485979237498892) (lf 5704884293) (lf 5704884293)) (node (lf 16108085422) (lf 7674476113383164837896) (lf 16108085422) (lf 16108085422)) (node (lf 864783496492089384) (lf 1044953873557159998) (lf 864783496492089384) (lf 864783496492089384))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564711235595) (lf 1044953874765119568) (lf 77978150488493595035746308)) (node (lf 810742502202319010) (lf 8486367063997741006900) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 126457193447558) (lf 1130517865075179532) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367919587536) (lf 6125057697579801018376) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 80999653353768227677749252) (lf 123154362794070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1008908579166224442) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 1130500273828397082) (lf 6510223437) (lf 6510223437)) (node (lf 3244301) (lf 909804095509102604) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 837755299711893532) (lf 14161240211) (lf 14161240211)) (node (lf 106114751733905) (lf 116556286312532) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765570287405265141786) (lf 1103496269055787046) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 981877084857778216) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 137999716098084) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526567) (lf 138004280148036) (lf 131407143526567) (lf 131407143526567)) (node (lf 3482023) (lf 1044931881713664038) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 1080962875944468532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 98962758090804) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 1130494775867523092) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023635) (lf 7231979435594699227144) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 123154362990688) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 954868679890862144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 134701985955872) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 7674611223571009454092) (lf 3277083) (lf 3277083))) (node (node (lf 99516339626117) (lf 981870487788011548) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1035944470581657684) (lf 12148170915) (lf 12148170915)) (node (lf 105784551419033653416149022) (lf 1103496269324222506) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490125) (lf 7453232287984164061210) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 810742498980167724) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 1130493675550572552) (lf 4362592289) (lf 4362592289)) (node (lf 15638249640) (lf 1130525565817438282) (lf 15638249640) (lf 15638249640)) (node (lf 3375485) (lf 8781505956480817807402) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 102263642062906) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 1035926878395613236) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 134705744871444) (lf 1679437) (lf 1679437)) (node (lf 2023654) (lf 8781587002582412951560) (lf 2023654) (lf 2023654))) (node (node (lf 1433759) (lf 8053932043) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 981890278594658368) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070630109380) (lf 138004682096672) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260711) (lf 792714901499150356) (lf 3260711) (lf 3260711))) (node (node (lf 118757323341960) (lf 7084360464600666636328) (lf 118757323341960) (lf 118757323341960)) (node (lf 319511) (lf 8053932118) (lf 319511) (lf 319511)) (node (lf 1585320401054597152) (lf 1130517867491098672) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391835) (lf 909818389160312864) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 954857686116761644) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1130517864806744072) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 138004280361054) (lf 62129856929871) (lf 62129856929871)) (node (lf 9060515851) (lf 8781532989073698357310) (lf 9060515851) (lf 9060515851)))) (node (node (node (lf 2751602697) (lf 112156897542155) (lf 2751602697) (lf 2751602697)) (node (lf 58827831894059) (lf 954865382295502906) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062963875027697860) (lf 1103489670912180246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 774704904525938716) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 954875277900152908) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120901719) (lf 1103500666968145956) (lf 8120901719) (lf 8120901719)) (node (lf 3375413) (lf 6125012669280108625942) (lf 3375413) (lf 3375413))) (node (node (lf 120409073885339) (lf 8043645199630836695080) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 1080987063388242016) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603345245797105700) (lf 1103500668712976446) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506533) (lf 7305658340891777351716) (lf 3506533) (lf 3506533))) (node (node (lf 29140078370853) (lf 94565114347564) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 137998104789004) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856716849) (lf 5682272789415183171592) (lf 62129856716849) (lf 62129856716849)) (node (lf 92368037134376) (lf 7969885260326791331908) (lf 92368037134376) (lf 92368037134376))))) (node (node (node (node (lf 1335429) (lf 94567060668460) (lf 1335429) (lf 1335429)) (node (lf 810742502202318980) (lf 7822338320538517733428) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5973270597) (lf 134705744805900) (lf 5973270597) (lf 5973270597)) (node (lf 1085497268139327664) (lf 6494001586253917896712) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 112709673787525) (lf 9060679766) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458380) (lf 1035930175990972474) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298487312) (lf 1130512368456482842) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211535) (lf 127552744325132) (lf 3211535) (lf 3211535))) (node (node (lf 46732801187861) (lf 8043645193033766928412) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084346957107568115856) (lf 8855419056655101018196) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1126021967331868874) (lf 134705745018918) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743))) (node (node (lf 86321998758028) (lf 1008898683561574440) (lf 86321998758028) (lf 86321998758028)) (node (lf 516155) (lf 138002266234954) (lf 516155) (lf 516155)) (node (lf 131407143297191) (lf 1130514570432561222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 7969849215037097885734) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 98965375615028) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 981883681524891700) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 1103486372243030036) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 8781505937789120135176) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 131950455947364) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 8486457142587358347328) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 134703328296992) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 7453340366678639755276) (lf 3522845) (lf 3522845))) (node (node (lf 7822230220957683957892) (lf 8855446047466539712540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 119853479051350) (lf 1482805) (lf 1482805)) (node (lf 123160269373598) (lf 134705745051690) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342673) (lf 7674611231267590848538) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 7822284272944942678060) (lf 12819095703) (lf 12819095703)) (node (lf 12953567408) (lf 1130496974085505032) (lf 12953567408) (lf 12953567408)) (node (lf 58830516477995) (lf 1103500669920936016) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473789) (lf 7674755355251759988778) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 105562445103168) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289417) (lf 864793388808405050) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920104460) (lf 1130488178931875862) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3113076) (lf 5534689831825006821388) (lf 3113076) (lf 3113076))) (node (node (lf 2214731789) (lf 6346436651858344083484) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 1008911876358930496) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1103478676735262756) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 936830091722489876) (lf 3244331) (lf 3244331))) (node (node (lf 32437539397651) (lf 8043591156435308150824) (lf 32437539397651) (lf 32437539397651)) (node (lf 434217) (lf 8855446081551400173658) (lf 434217) (lf 434217)) (node (lf 15101313232) (lf 1130525564072607792) (lf 15101313232) (lf 15101313232)) (node (lf 3539291) (lf 882809985133166624) (lf 3539291) (lf 3539291))) (node (node (lf 6644129827) (lf 1008900880974135340) (lf 6644129827) (lf 6644129827)) (node (lf 14161600707) (lf 1130525561388253192) (lf 14161600707) (lf 14161600707)) (node (lf 7449960551) (lf 138004683096174) (lf 7449960551) (lf 7449960551)) (node (lf 85768618082315) (lf 1044943977952362558) (lf 85768618082315) (lf 85768618082315)))) (node (node (node (lf 756683911430455428) (lf 116557292945492) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 954865383637680186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 1130514567211335702) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3318163) (lf 675616912067182604) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 7822230220953321111580) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 8265123241897275113548) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967257) (lf 138004279885860) (lf 8120967257) (lf 8120967257)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869))) (node (node (lf 8043492070650799079562) (lf 8855301938875533361192) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814563866) (lf 123153356243040) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 134705745215550) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 7453250307880231714852) (lf 3457383) (lf 3457383))) (node (node (lf 55528894275589) (lf 94566053920812) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 1130494775330652172) (lf 116561924366530) (lf 116561924366530)) (node (lf 1657386792661942320) (lf 7305586267904576503816) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 92367030124555) (lf 8191291225207982391364) (lf 92367030124555) (lf 92367030124555)))))) (node (node (node (node (node (lf 286725) (lf 954857688062918700) (lf 1071984267817238596) (lf 286725)) (node (lf 99517145063587) (lf 837768494790950964) (lf 99517145063587) (lf 99517145063587)) (node (lf 116561924366468) (lf 1130507969470382092) (lf 116561924366468) (lf 116561924366468)) (node (lf 132507192074449) (lf 1044919785072312328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 614411) (lf 1035944471588290644) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 981886980059775034) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 134705744887830) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 7453178237092054122508) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 810733701947621404) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 1035940072535146572) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905947) (lf 1103486373450989606) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440955) (lf 7969741119849947774998) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 8265096200508301541416) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 8053932132) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777123) (lf 1130512371275055172) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506539) (lf 7231979450987862016036) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597575) (lf 954862086109429812) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 8043735278220454035508) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352517) (lf 1130485979774369812) (lf 5973352517) (lf 5973352517)) (node (lf 2023669) (lf 7674593206973476683784) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 119853881704455) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1080966173204283450) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430988) (lf 138004279803930) (lf 131956429430988) (lf 131956429430988)) (node (lf 3195157) (lf 1044925282898968588) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283283) (lf 918820093944234012) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827363070096) (lf 1008922872817385556) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826911) (lf 855777395541000234) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 747682203089240090) (lf 3490121) (lf 3490121))) (node (node (lf 4228128799) (lf 7084360466799689891884) (lf 4228128799) (lf 4228128799)) (node (lf 105565935583406) (lf 1103463281693196296) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076843046387410583718) (lf 1130525565549002822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 1044946175365038118) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 981886982677020730) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 1008905279691817012) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385788735498) (lf 1130512368053829652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 1187975) (lf 9329115236) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1008911876090413120) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 134704133701664) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293473) (lf 8191264172823892541452) (lf 3293473) (lf 3293473))) (node (node (lf 10134659209) (lf 85769960849436) (lf 10134659209) (lf 10134659209)) (node (lf 134152566751380) (lf 123152416637014) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690018337) (lf 1130507971886301232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 1044949473094664218) (lf 3490133) (lf 3490133))) (node (node (lf 10625612834976808796176) (lf 918828888695078956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 16175177933) (lf 138004280246352) (lf 16175177933) (lf 16175177933)) (node (lf 3408255) (lf 1044942877501194288) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 105560230330375) (lf 581639) (lf 581639)) (node (lf 1044931881915957384) (lf 864793390150582330) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082829) (lf 1103473178237517846) (lf 114912724082829) (lf 114912724082829)) (node (lf 25636487262) (lf 6272559594774731063308) (lf 25636487262) (lf 25636487262))) (node (node (lf 5435957257) (lf 756690506016423964) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 105561170149440) (lf 1450033) (lf 1450033)) (node (lf 12617996333166656897046) (lf 1130511269615927332) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3506477) (lf 7453232284685629177876) (lf 3506477) (lf 3506477))) (node (node (lf 85231410240267290920763402) (lf 7084387486198430908456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362510377) (lf 1035947768177016922) (lf 4362510377) (lf 4362510377)) (node (lf 7181475939) (lf 1103489673596534846) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 999906875724562464) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 8486484153190006341676) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1103463281961631756) (lf 1613893) (lf 1613893)) (node (lf 16108085478) (lf 7231754255613330292744) (lf 16108085478) (lf 16108085478)) (node (lf 85771236081692) (lf 1044949475510583358) (lf 85771236081692) (lf 85771236081692))))) (node (node (node (node (lf 286739) (lf 981879282806915079) (lf 1044953874094030918) (lf 286739)) (node (lf 99517145063557) (lf 8043645206227906461748) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 1130512367516958732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057856689) (lf 891787497707929608) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1663115) (lf 116557293224020) (lf 1663115) (lf 1663115)) (node (lf 837765199679471754) (lf 981886981401952314) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 747674506507845644) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 116554944135252) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1103490771497566246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7231979443291280621590) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 92366090977320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1126002723126591642) (lf 131949449314410) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 131407277777063) (lf 1103503967650562116) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408241) (lf 1044957170347261988) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 98962757812235) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 8855392017465150701620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1477229061658427460) (lf 1103472078591655956) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2007219) (lf 8781415865796572561416) (lf 2007219) (lf 2007219))) (node (node (lf 7526974222789667537028) (lf 119854821228555) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 918839883811356736) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 134701314785312) (lf 1728595) (lf 1728595)) (node (lf 3277079) (lf 7231889365801174908940) (lf 3277079) (lf 3277079))) (node (node (lf 12147925125) (lf 85769960734748) (lf 12147925125) (lf 12147925125)) (node (lf 483379) (lf 116556286427220) (lf 483379) (lf 483379)) (node (lf 6510338127) (lf 1103490771766001706) (lf 6510338127) (lf 6510338127)) (node (lf 3342667) (lf 6125057707475405668378) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 8264952087519248678956) (lf 6375596059) (lf 6375596059)) (node (lf 105015844126878) (lf 134699301470216) (lf 105015844126878) (lf 105015844126878)) (node (lf 16108036326) (lf 1130534361642156102) (lf 16108036326) (lf 16108036326)) (node (lf 3506553) (lf 7231979454286396899370) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074084997) (lf 102261695397895) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 98963160858676) (lf 128104447402149) (lf 128104447402149)) (node (lf 119860459298954) (lf 1103500665894404116) (lf 119860459298954) (lf 119860459298954)) (node (lf 958517) (lf 1044946173351772168) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 126453166309478) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1080969471202082880) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 138003608223776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162407) (lf 8191327223218675843084) (lf 3162407) (lf 3162407))) (node (node (lf 10067542152) (lf 85769960898588) (lf 10067542152) (lf 10067542152)) (node (lf 417815) (lf 131948912345174) (lf 417815) (lf 417815)) (node (lf 1585320401457315872) (lf 1130512369932877872) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 909817289648668704) (lf 3424599) (lf 3424599))) (node (node (lf 10625756967207516225552) (lf 8265096202707324796972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570650179) (lf 1103492968507588616) (lf 5570650179) (lf 5570650179)) (node (lf 1957999) (lf 134705745428568) (lf 1957999) (lf 1957999)) (node (lf 85770966892555) (lf 7674728344649111994430) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1630343) (lf 105561169854475) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 918836585679126586) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724033677) (lf 1130500273559961622) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 7822194192156302082076) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 1080969471202246720) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 1130514568150859812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244337) (lf 7969876226739257507860) (lf 3244337) (lf 3244337))) (node (node (lf 102815008792731) (lf 837761897721184296) (lf 102815008792731) (lf 102815008792731)) (node (lf 1405189058732654632) (lf 119854821359706) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15504007363) (lf 1130514569895690302) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 6494001601647080685604) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 1008900881645305900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 1103466580496564236) (lf 6778626117) (lf 6778626117)) (node (lf 131957436235950) (lf 1044912088490803208) (lf 131957436235950) (lf 131957436235950)) (node (lf 864783491727163403) (lf 8781623061066245931070) (lf 864783491727163403) (lf 864783491727163403))))) (node (node (node (node (lf 1106053) (lf 94567328940076) (lf 1071984269159415896) (lf 1106053)) (node (lf 774711505958748292) (lf 864790091615698996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15436669062) (lf 1103500665357533196) (lf 15436669062) (lf 15436669062)) (node (lf 1085498367919587504) (lf 6493992579054663139336) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000833945388945089052676) (lf 126452897726550) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 102261695742010) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 1130507970409906202) (lf 7583965261) (lf 7583965261)) (node (lf 3293453) (lf 936825693675978764) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 8855274910680699322396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607913) (lf 8265123246295321624660) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610245066955) (lf 1130517866820010022) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162439) (lf 8191210135125922136086) (lf 3162439) (lf 3162439))) (node (node (lf 86321998758028) (lf 8855419032465845207080) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592315) (lf 138000118751274) (lf 4362592315) (lf 4362592315)) (node (lf 127008828350631) (lf 1103512763743715396) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506545) (lf 7231979452087373643814) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1089541) (lf 98964099989511) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 98963160743988) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 1130496974890811412) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 7305766411889671651336) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 123153356161035) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 8043735284817523802176) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 138000520839200) (lf 14698586323) (lf 14698586323)) (node (lf 3375389) (lf 1044928581433901068) (lf 3375389) (lf 3375389))) (node (node (lf 117108525670533) (lf 981870488727535644) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 1080980466318524500) (lf 12148170899) (lf 12148170899)) (node (lf 123710025195679) (lf 1130517867088445482) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539277) (lf 7231889373497756303386) (lf 3539277) (lf 3539277))) (node (node (lf 10671579287) (lf 7084387488397454164012) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 1103473177297993736) (lf 35738356162593) (lf 35738356162593)) (node (lf 16108036264) (lf 134705745313866) (lf 16108036264) (lf 16108036264)) (node (lf 3391869) (lf 7453367404769078444074) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 102262634921995) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 98964100431924) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 138004279754772) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307144792) (lf 1044953869933281288) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 783713206245867654) (lf 9329115242) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12819243183) (lf 981890278997311552) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109332) (lf 1103473179177041956) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3309863) (lf 855765297221861396) (lf 3309863) (lf 3309863))) (node (node (lf 14496743560) (lf 7527082322370501181480) (lf 14496743560) (lf 14496743560)) (node (lf 4228276263) (lf 131949449314390) (lf 4228276263) (lf 4228276263)) (node (lf 123710025179345) (lf 1103500667773452336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440987) (lf 127554489204768) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 8855392013067104190508) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1103500665089097736) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929839) (lf 1103512765488545886) (lf 62129856929839) (lf 62129856929839)) (node (lf 9060565003) (lf 7674737351848366751806) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 9740061023700435124228) (lf 112157300195339) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 8486457139288823463994) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1130511268676403222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260675) (lf 8191020978444014092300) (lf 3260675) (lf 3260675))) (node (node (lf 14026940553) (lf 774704904928591900) (lf 14026940553) (lf 14026940553)) (node (lf 91882494582086001678942224) (lf 954875278302806092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288981) (lf 1103503965503078436) (lf 6510288981) (lf 6510288981)) (node (lf 3391797) (lf 747680004065984534) (lf 3391797) (lf 3391797))) (node (node (lf 120409073901723) (lf 8265006128515753967656) (lf 120409073901723) (lf 120409073901723)) (node (lf 32439015923739) (lf 123153356193888) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 1130522266477199422) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 7453232293481722200100) (lf 3539301) (lf 3539301))) (node (node (lf 55528357437477) (lf 1080958476085919788) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021381) (lf 1103472078054785036) (lf 55531042021381) (lf 55531042021381)) (node (lf 202317723713616) (lf 675614713043927048) (lf 202317723713616) (lf 202317723713616)) (node (lf 92365687947275) (lf 1044943978355015748) (lf 92365687947275) (lf 92365687947275))))) (node (node (node (node (lf 1597573) (lf 94566053412875) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 8265060178308352278580) (lf 2751782947) (lf 2751782947)) (node (lf 4765294601) (lf 138004279689228) (lf 4765294601) (lf 4765294601)) (node (lf 811091) (lf 7010510420318724866056) (lf 811091) (lf 811091))) (node (node (lf 95118293082253) (lf 8053768203) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 8855473085556978401338) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353741) (lf 1130514567479771162) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244303) (lf 7231862344203410636812) (lf 3244303) (lf 3244303))) (node (node (lf 10182836931262867980292) (lf 864776897073512476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320616) (lf 981901275053113428) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1126021967331868826) (lf 138004279902246) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293511) (lf 7674728322658879438870) (lf 3293511) (lf 3293511))) (node (node (lf 10537304204) (lf 92367030616104) (lf 10537304204) (lf 10537304204)) (node (lf 4228341807) (lf 138003608412254) (lf 4228341807) (lf 4228341807)) (node (lf 135805189808295) (lf 1103496271203270726) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424627) (lf 1044939578295173158) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 864793387331960839) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 981883681927544884) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 1130507970007253012) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 7305793433487435923464) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 131948912345099) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 138001863180320) (lf 14698569875) (lf 14698569875)) (node (lf 3178785) (lf 8191210129628363997196) (lf 3178785) (lf 3178785))) (node (node (lf 1237015) (lf 1008892086491807772) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 119853881704534) (lf 3557072917) (lf 3557072917)) (node (lf 15034212510) (lf 138004279935018) (lf 15034212510) (lf 15034212510)) (node (lf 3375445) (lf 8191210137324945391642) (lf 3375445) (lf 3375445))) (node (node (lf 14966579351) (lf 864785692227010604) (lf 14966579351) (lf 14966579351)) (node (lf 12953567408) (lf 1103478674856214536) (lf 12953567408) (lf 12953567408)) (node (lf 1630363545429098570) (lf 1130522267685158992) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506557) (lf 8191264189316566958122) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 981890281211904064) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 8043645209526441345082) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495237412451287052) (lf 134700240994326) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 6641584557038233780252) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1008911876761583680) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1130500274499485732) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309867) (lf 972858889278324756) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 8264952085320225423400) (lf 50029725442067) (lf 50029725442067)) (node (lf 991285) (lf 1008926171352268890) (lf 991285) (lf 991285)) (node (lf 123709958062288) (lf 134705745100848) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 891817184522125344) (lf 3277151) (lf 3277151))) (node (node (lf 11208532131) (lf 94564711579692) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 134705744773128) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871)) (node (lf 85770967531548) (lf 8781541996272953114686) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 1138699) (lf 1008922873824018516) (lf 1138699) (lf 1138699)) (node (lf 96218878664867) (lf 981886979388653626) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 1103496267982045206) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 6125012663782550487052) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 810733700605444124) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 981896877006602316) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272277) (lf 1130534359360454692) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 7305649325995941199894) (lf 3227961) (lf 3227961))) (node (node (lf 8043618172539944263818) (lf 864783495485456424) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 1080987063925211232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365607) (lf 138004280098878) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359083) (lf 7674611236765148987428) (lf 3359083) (lf 3359083))) (node (node (lf 88253503491431971867082756) (lf 1080958476622889004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 1130496974353940492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 202317723467824) (lf 7674521149379438624776) (lf 202317723467824) (lf 202317723467824)) (node (lf 92368305848360) (lf 1044949475913236548) (lf 92368305848360) (lf 92368305848360)))))) (node (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 1044946177512521798) (lf 155659)) (node (lf 99517413499043) (lf 7527136372163099492404) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1103489670241091596) (lf 1630279) (lf 1630279)) (node (lf 132507192074417) (lf 8781343808202534502408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155211) (lf 116557293109332) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 8486484160886587736122) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 138004279771158) (lf 6375989323) (lf 6375989323)) (node (lf 3211529) (lf 7969687071156861091852) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 810733702887145500) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 112158239965260) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 8191102048734865047574) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236557) (lf 954855486690852904) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078634) (lf 131949449314404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608643271) (lf 1103496271069052996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539307) (lf 7453340379872779288612) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1204363) (lf 98965106901044) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 8265096207105371308084) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436383241) (lf 1130488178797658132) (lf 5436383241) (lf 5436383241)) (node (lf 2056437) (lf 1044926382142177288) (lf 2056437) (lf 2056437))) (node (node (lf 112711552835717) (lf 119855827992666) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 7822338327135587500096) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329734800) (lf 1130534358689366042) (lf 123159329734800) (lf 123159329734800)) (node (lf 3277077) (lf 6272640659568023879692) (lf 3277077) (lf 3277077))) (node (node (lf 10537312389) (lf 954848889621086236) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 1035944469373681748) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 1130507971483648042) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 855768595756744730) (lf 3162443) (lf 3162443))) (node (node (lf 6375612447) (lf 7527082324569524437036) (lf 6375612447) (lf 6375612447)) (node (lf 105565935583390) (lf 1103464381204840456) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870068535266164902) (lf 134705745281094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 1044949473899970598) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 1008908577555300359) (lf 4630814725) (lf 4630814725)) (node (lf 3288670217) (lf 8855446060660679245876) (lf 3288670217) (lf 3288670217)) (node (lf 120410282221763) (lf 1130514567077117972) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 7969885227341442498568) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 126452897759334) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 105559827857472) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 138002668584992) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178789) (lf 1044946173620207628) (lf 3178789) (lf 3178789))) (node (node (lf 14563860629) (lf 1035913683316555804) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 1080987063388209238) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 1103489672657010736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 8191327230915257237530) (lf 3539285) (lf 3539285))) (node (node (lf 10625756950164884652048) (lf 918828889097732140) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 1130511267736879112) (lf 4765294659) (lf 4765294659)) (node (lf 16175177901) (lf 1103512764549021776) (lf 16175177901) (lf 16175177901)) (node (lf 3441023) (lf 1071984266475061296) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 105562176831552) (lf 1122439) (lf 1122439)) (node (lf 1044931881915941000) (lf 8855301948771138011194) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 25636487230) (lf 6493920523659648335884) (lf 25636487230) (lf 25636487230))) (node (node (lf 3288604689) (lf 756690507358601244) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 1035933474525855808) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 1103490771363348516) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 1044926382947483668) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 8043618178033072422952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705077) (lf 8855473103149164445786) (lf 8120705077) (lf 8120705077)) (node (lf 6778806339) (lf 1130511271360757822) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 127556502716448) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 981879283881033772) (lf 15235080355) (lf 15235080355)) (node (lf 6778560579) (lf 1130484879725854732) (lf 6778560579) (lf 6778560579)) (node (lf 131957436235950) (lf 7305541231908302716936) (lf 131957436235950) (lf 131957436235950)) (node (lf 774711497837576203) (lf 8781587032269226901566) (lf 774711497837576203) (lf 774711497837576203))))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 1071984267951456326) (lf 548883)) (node (lf 99517413499013) (lf 8265006135112823734324) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356253318) (lf 1130514566540247052) (lf 13356253318) (lf 13356253318)) (node (lf 132507057660081) (lf 936823494652723208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155085) (lf 116556286296075) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1008908577824047162) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 3178765) (lf 855760899175350284) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 8264979100320919928860) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 116555346788436) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1130512369261789222) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408193) (lf 7305766419586253045782) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635340) (lf 92367030501416) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9224227823600260169882) (lf 137998105485324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288199) (lf 1130525565414785092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441009) (lf 1044928583178731558) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 98965107064884) (lf 1597587) (lf 1597587)) (node (lf 1035923583082487942) (lf 954862085102796852) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1477229061658411016) (lf 1130493676355878932) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2056439) (lf 7453277314084833198088) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 123152013983755) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 918839884214009920) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 137999849668640) (lf 5839167571) (lf 5839167571)) (node (lf 3162395) (lf 7305676342096147333132) (lf 3162395) (lf 3162395))) (node (node (lf 14295408773) (lf 981870487385358364) (lf 14295408773) (lf 14295408773)) (node (lf 417827) (lf 1035944469642133588) (lf 417827) (lf 417827)) (node (lf 6376087639) (lf 1130512369530224682) (lf 6376087639) (lf 6376087639)) (node (lf 3375437) (lf 7453223280784909303834) (lf 3375437) (lf 3375437))) (node (node (lf 4228112407) (lf 810742497637990444) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 137997836353544) (lf 1581121) (lf 1581121)) (node (lf 131957033582760) (lf 1103496271471706186) (lf 131957033582760) (lf 131957033582760)) (node (lf 3187075) (lf 7969849217236121141290) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 102261695397899) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 1080962874132430900) (lf 97318121824393) (lf 97318121824393)) (node (lf 981896882577490058) (lf 1103503964429336596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 7969930263337716285448) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 131950455947370) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 105561170034752) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 16443572256) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211559) (lf 7010456383720266088468) (lf 3211559) (lf 3211559))) (node (node (lf 118757323341960) (lf 1080949680529866780) (lf 118757323341960) (lf 118757323341960)) (node (lf 516135) (lf 8053882966) (lf 516135) (lf 516135)) (node (lf 1585320401457250336) (lf 1130514568956166192) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490135) (lf 127554354970656) (lf 3490135) (lf 3490135))) (node (node (lf 10625756967207516209168) (lf 954857685714108460) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6644392003) (lf 1130514566271811592) (lf 6644392003) (lf 6644392003)) (node (lf 62129856929895) (lf 1103512765085892696) (lf 62129856929895) (lf 62129856929895)) (node (lf 98965106622475) (lf 7969876249829001691198) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 1122313) (lf 981896878281670732) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 918836586618650682) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323533) (lf 1103486372377247766) (lf 130306155323533) (lf 130306155323533)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 774704903586414620) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446953) (lf 105561170198592) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 1103496268921569316) (lf 6510288983) (lf 6510288983)) (node (lf 3260721) (lf 8191237155624174780436) (lf 3260721) (lf 3260721))) (node (node (lf 120407194837147) (lf 7822284270745919422504) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 1080983765390327898) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1103496270666399806) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7010510435711887654948) (lf 3424613) (lf 3424613))) (node (node (lf 1351717) (lf 1008900882584829996) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 1130488178260787212) (lf 6778691653) (lf 6778691653)) (node (lf 16040902830) (lf 8781280757807751200776) (lf 16040902830) (lf 16040902830)) (node (lf 918826692020633640) (lf 1071984267414585406) (lf 918826692020633640) (lf 918826692020633640))))) (node (node (node (node (lf 1138821) (lf 94565113888779) (lf 1138821) (lf 1138821)) (node (lf 810740302977712260) (lf 8855301945472603127860) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 126457193447558) (lf 1103503963892465676) (lf 126457193447558) (lf 126457193447558)) (node (lf 1085498367919390896) (lf 7453223270889304653832) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017446539126980612) (lf 126450683002891) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1080966172667314234) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1103489671180615706) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326221) (lf 972854491231813644) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 7527136358968959959068) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 981901273710936148) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610245066907) (lf 1103500667102363686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211591) (lf 1044939577221431318) (lf 3211591) (lf 3211591))) (node (node (lf 10537353364) (lf 981877085797302312) (lf 10537353364) (lf 10537353364)) (node (lf 4362592303) (lf 138000521404464) (lf 4362592303) (lf 4362592303)) (node (lf 135805726941383) (lf 1130534361507938372) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539313) (lf 7305766428382346068006) (lf 3539313) (lf 3539313)))) (node (node (node (lf 872488965) (lf 98965107179572) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 98964100268084) (lf 2751782949) (lf 2751782949)) (node (lf 58829040083011) (lf 1103478675661520916) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056419) (lf 7674701293364533772296) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 9060565092) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 134702925594656) (lf 14295916739) (lf 14295916739)) (node (lf 3391773) (lf 7453277316283856453644) (lf 3391773) (lf 3391773))) (node (node (lf 117110136348821) (lf 1008892085149630492) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 116556286476372) (lf 12550824099) (lf 12550824099)) (node (lf 15034212570) (lf 1103500667370799146) (lf 15034212570) (lf 15034212570)) (node (lf 3178833) (lf 7305676349792728727578) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 8043618180232095678508) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 1130494775062216712) (lf 4362477601) (lf 4362477601)) (node (lf 61030076801099) (lf 138004280197194) (lf 61030076801099) (lf 61030076801099)) (node (lf 3416479) (lf 1044942877098541098) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 954868683179196480) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 1080962874669400116) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 1103512760522489876) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056411) (lf 8781650052977196253192) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 131949449314315) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8855419045659984740416) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 1130494776941264932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326247) (lf 882786895388737556) (lf 3326247) (lf 3326247))) (node (node (lf 14496727176) (lf 7822230227550390878248) (lf 14496727176) (lf 14496727176)) (node (lf 4228177943) (lf 1008926170010091610) (lf 4228177943) (lf 4228177943)) (node (lf 123709958062288) (lf 1130522265537675312) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473755) (lf 909820588183601184) (lf 3473755) (lf 3473755))) (node (node (lf 2886000675) (lf 954857687056285740) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1130522262853320712) (lf 15235326147) (lf 15235326147)) (node (lf 7584211047) (lf 1130534363252768862) (lf 7584211047) (lf 7584211047)) (node (lf 1008892087498440732) (lf 7969885257028256448574) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 11342520453) (lf 112158239719435) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 954865382698156090) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1103490770423824406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3285391) (lf 1044916486805815308) (lf 3285391) (lf 3285391))) (node (node (lf 14027202705) (lf 774704905868115996) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491191824) (lf 954875279242330188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1130525563267301412) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 6125057705276382412822) (lf 3424565) (lf 3424565))) (node (node (lf 120409073868947) (lf 864783494143279144) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 1035951067651424352) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13134604253569890156580) (lf 999903578733396030) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359079) (lf 7674593222366639472676) (lf 3359079) (lf 3359079))) (node (node (lf 55528894308389) (lf 94566053871660) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 1130493675819008012) (lf 117111747289283) (lf 117111747289283)) (node (lf 202317723713584) (lf 7010438362724686807048) (lf 202317723713584) (lf 202317723713584)) (node (lf 1080956277062172683) (lf 1044946177378304068) (lf 1080956277062172683) (lf 1080956277062172683))))) (node (node (node (node (lf 1138823) (lf 864790088797028359) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 918833286741590068) (lf 3154452519) (lf 3154452519)) (node (lf 5973352519) (lf 1103512759985618956) (lf 5973352519) (lf 5973352519)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 1008926172627337306) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 1035930176930496570) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 1130517866014703642) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7305649320498383061004) (lf 3260687) (lf 3260687))) (node (node (lf 12147925139) (lf 864776897476165660) (lf 12147925139) (lf 12147925139)) (node (lf 8855234388183685070992) (lf 1008922871475208276) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1126021967331803290) (lf 1103512761730449446) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 1035920281325846568) (lf 1302559) (lf 1302559)) (node (lf 106115691405487) (lf 138004682154094) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394310) (lf 1130517868967493702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506547) (lf 7305793449980110340134) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 864793392096739386) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 8855419039062914973748) (lf 2751782921) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 1103489670777962516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 131950724382820) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 8855392024062220468288) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 134703462531104) (lf 1744981) (lf 1744981)) (node (lf 3211553) (lf 1044942875085275148) (lf 3211553) (lf 3211553))) (node (node (lf 5838659603) (lf 1035913683048103964) (lf 5838659603) (lf 5838659603)) (node (lf 11363716796102272647188) (lf 1080983764853276758) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967062686) (lf 1130534359763107882) (lf 14967062686) (lf 14967062686)) (node (lf 3391829) (lf 1044942876024799258) (lf 3391829) (lf 3391829))) (node (node (lf 14966841503) (lf 864785693569187884) (lf 14966841503) (lf 14966841503)) (node (lf 1581246) (lf 1130500272620437512) (lf 1581246) (lf 1581246)) (node (lf 1630363545429098538) (lf 1103503968455868496) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539325) (lf 1044949474168406058) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 105562176782400) (lf 73735) (lf 73735)) (node (lf 1044931881915957412) (lf 8265006138411358617658) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495239061920055308) (lf 137998775877654) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007277) (lf 666609712812425228) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 7084306414808068325404) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 1008911877701107776) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1103486373316771876) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375405) (lf 999880487445200916) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 810740298614734888) (lf 50031738724379) (lf 50031738724379)) (node (lf 532521) (lf 119853881786458) (lf 532521) (lf 532521)) (node (lf 15101264080) (lf 138004279984176) (lf 15101264080) (lf 15101264080)) (node (lf 3318163) (lf 127556100014112) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 94565114232876) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 138004279656456) (lf 14161633475) (lf 14161633475)) (node (lf 7449960527) (lf 5534653800828964536328) (lf 7449960527) (lf 7449960527)) (node (lf 85769020735499) (lf 7969903271426765963326) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 106507) (lf 1008922871206674443) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 1008908577555529786) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1130517865746268182) (lf 5436465223) (lf 5436465223)) (node (lf 3416479) (lf 6272586616372495335436) (lf 3416479) (lf 3416479))) (node (node (lf 1812111379) (lf 8043591149838238384156) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 1008918474770874444) (lf 132503030849709) (lf 132503030849709)) (node (lf 15034163412) (lf 1130496976098770982) (lf 15034163412) (lf 15034163412)) (node (lf 3277113) (lf 7674584207470803320854) (lf 3277113) (lf 3277113))) (node (node (lf 8043618171440365453450) (lf 7822338313941447966760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 126450951569508) (lf 105015911276715) (lf 105015911276715)) (node (lf 56631493189671) (lf 1103512763341062206) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391851) (lf 8191120070829955956772) (lf 3391851) (lf 3391851))) (node (node (lf 88255274414891845003001860) (lf 8264979113515059462196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112163408068740) (lf 1103478675124649996) (lf 112163408068740) (lf 112163408068740)) (node (lf 132507192107241) (lf 1044917586049024008) (lf 132507192107241) (lf 132507192107241)) (node (lf 837764092583575563) (lf 8191327254005001420868) (lf 837764092583575563) (lf 837764092583575563)))))))
set_option maxRecDepth 524288 in
private def p38599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c8708d210476448e86b9121875e0e92870d0eb033e19bc10d82a51a7e020c1548d63057a06fc6eb90c7037632240308cd301ce030434c866b0dd2034c067828f03ba4384179911f846608a2870ccd30cde086c15490e0901b2034366511b807201d288cc353191123be1db82f28e571ebc366466f8cde032c88d466f9842086c88c8cd301b60b5403f865d0cde34fc15b872b2236033c0df81bb036e375c6448ca7030e018486390df11de03041628d21223b0924114511b843643a488c472b8436446416a911300460354610821b19a600b44078ca7030e19bc69f865d056e077469082c500c600c406d90df00fe195c0df81bb08a2375c6448db9218e0404283872a8cdf308410d911919a6036c86f82d500fe0a3c32c865705420a3467e802d006201044078ca7030e024c347866b0d5e19bc1d481bf037611446eb8c891b72040428381668cdf203c67e821b051e0ebc610804119a6036c86f807f194e061c04986910cde1afc0e251198cba196415a82b901160b6c88a5117857244560ef828ca227086c32c80c701920ea418683c28e57059c06086b104db1ec434d421b8436440469f808319a6437c87580c7019606fc0dd81b71bae322465390c72196040413680db01c203a46108be31b920124057845308ca11b46dc8d970a0e0f240b3843f0d661e24395426d8202018404186590cae23bc060826b04da059454486af0a5219ac35e81c691df040403088eea223020c15e83b701ce0714887c0c1221b434435e510b828a065a884c04900f5441632c865721ff02240be50cba196061c0438c20a1d7196487583a4a19b040406088ef8d321a6c34e866b0cde19cc35e86b10d56071c0b385270281203e0db90ae901b1ebc3424677838a047435f87b10d49086e10d86590cee0eb210dc8ef043519de33b82df05aa348411d8d628cef196487f821b0cee0e9210dc657101e203410d91011a7e031c0df81bb036e375c6448ca7020243346dc9077220919de1d791010cee34fa883c453087d44166d684e113b143fe88090ff1a7d440e3e18798a203196486dc08b21b543fe87a83af11de19de10d808321f2032406682bb05be0b546908d6300c619da87ec465089943ee32b853ea1f319641d650f7811a114233bc67719a543d632c83a4a1e719ec36a50f18aca16f4877c6830ef923be32b80c7019606fc0db8dd7194e334c29785290a0e432c6dc844d11de276c0cc84650ab543b63e2877f8f6e1dfa875d0e7078543a632c90e785aa0eb2872c6d521c7030433d86a0a1c30edc6b150d98cb2195c86c50db85b60a2210dc659033e436c1d642138426006c10d50df833e196432b81a10346329c64490dd8112436286dc19f0cae033486d853f1bad436e32c8657036206b46448ca721b3042c0c050d785e6435606090d38dd243463d78698a19f195c07582f30dd219ac34c80c108fa11fc86246778cb2195c07382f30dd21bbc33586770d321b0c06090c71bae14ec2a081cb0306432c0be8ca6a19b329c66990cb218e020432c86570a0e279c4db827311e2059c0cc81970d621acc02880af0cde19dc229869b0e5610fc06083c901d2365c2368dc8a197060c0c2818718b23084864c0510155431e32b848b090e43166d690771b71430e32c80cf01a20eb2860c659018e03241d650bf80d60b7c85ec1dd045142ee03390ba8f231f242fb86818d021e4285dc65900f6031c06480f321730f0c1d450b78cce40be8178654a16b013c82850b381da01ea858c0f3063d42be32c8657215b02240c050ab89ce19521d3c7c50ccd0e961d380d3074941fe27d849920fd079e0f281e70c8542a63278660a14f13ec32a50a58caa191c851c67f0f491bd63db86f48d071a0c3d9c7b30cb542863da854aa13f102c271509d8a9a1ed63b1867f8cfe1ed432d50678256065a37bc65b20ce1bda84dc35d135d4266327833102620d1284bc1bf0a791e763ce8622a12b128430b47418f521d023a8c7510f861ad2849c34500ae0852848c7590ed21c22847c73d211b1f0c3a8508b8ea21f0c3d147498f861d22844c65907120e2c19b8286a10f1ea437b508586320c1406a409f813e0662142c2db0509420e16c8286a10319942fa87c10f861e2a83fc6550a961e9c3d48764a0fb192c27584af098d41ee1c4838d20f3022c0ef82db050d41de04683d908a141d63288342a0e71b343d786e8871b19641c65071883e3922837c7890d59161e20885870b1e190a836c331068541ae324857920d3196c3b790678f521ee2832c06d081d418e16b80d4a0c311f424d454f8a52153a82fc06701e6095403d505d80ce096403d505b85ae17b2224c08d089141662559057818e14ea82acbcf0a0e2f6a825c08d07a6412a829c06d07a21042828c067209f03d403d504d80ce1042825c461089141262e490478c7241163158660a08710e4820c50b207f196c3a8903d8f861eca81dc2dd051140e63d2876d8f6e1db281bc299206b196c37187930f7540ce2e48660a06310e4288502f8f4640b63e187c0a05740ac59184ed168d40ae27884f71621175625b84b90065174e2e985d5018140a617685fca04f0cb4812c39306ed408e0f182d90461408629384b30a15407e27984fb158940761b0836312e213c44ba501b959e13bc56f501985da0a6232ac6470ca9405e24a849915fd) (ReplayFast.packedGroup 6 0x349c8c891ed1b0247c424491f388a235b28f8c2bd010644da8f6c65d01aa17ac2f780f10b56186a8c8cd451a4e0af404180e7238a195c2288d6d23da0b84683917903ae15ec13b85e50db217c48c851ed9a8a349c15e808323da36028f7d0d918e2068c03086570cb2473414680a905760b742268d811ada02148f6c489226d47ae1468d26a3cb0e648f251e7a17232541cc90b9192a43d48f2c3bd23c719648f149b98cb226e41ca89bea3c70e6c53251c58cba022c04382b5103142e687a90b9236e324a87ac26b21ea470c13590f5238a195c32c83a5075a0c1c0df89e7194614bc4ef50f5a3c632541cd90f4a3c7436487a839b18e20d4c68382511af943d6313863b0cb226e41838a6521ea478c86c839918e20d4c1ac8d07140609241a151e387323252135d1e72386479c8e291e30cb209ac8f291e903760eb28f2c6270c7619641248c8d0686479450151e998b60d4c64751e784d619641df8a6506c22a8a8f1c26b132a478a8f2c1f91529478e32c83bd14ca0e646a283b71971476e24e86168dd709ec36d86d90f421ec436886eb22ae0e642bd82f90be2179285cd1c50cb206dc85c46a58a5619a2135c39b04d6478c8ed86a4a3c7470c8f0d0d923bb0d4c63851d79ada12246c051cd811219648eb46a5a1b2470c638806101120a3c32c8d0723ba338412581dd04922f0c1458d452396349c071829300ea301434391c90f6230f435280fd239a0d648efc35d15dd477686c91c301120a3c32c91dd215e034c1448d2705220a546a28c05049e47240a651dd8c76189c0f783432386042461e833d142a0d8452a51dba3860efa8ecc1b7075909ae1cd828f0cb2325488091c5075a324489481bb04d6316c1a98c95238a19641d68c8b037e328c0dd8c5b033e0e9464783c3062a092412785eb191a2eac10d848f21c1475e1458289005a034c85751d583a20a2a8e9c32d06f947461a78c8ea39f0cb41bc50d9836a43628e6c0890cae19648e48c3d023a060c0be817f018e006405551c98112195c32c91c8a397022432b8659006e00e46028c3d239304240c9817ea387471432c81b723860ea28e3c08f0339471616a8994a38706dc32c83c306020eb28e0c2e3075946fe196839b06f11d6e38587130eb61432380c3790d071a0c38047c18f861f0433451bd992216e464e51bb896240f282ad055175546e62108d34a36f0b944ca51b58916121c8d051b38486335a8d8c0ed22d1469e084880ea193031c06590c8985730ac8d38be7030a2fba8d3c18b030e309a615cc2b191606245f9518fa34e463c5fe5181891a122424180672326303c02490b28ce7195c69890771a5d19ae03182c301821a7433986d10d3219ac37486592302455a8d7c657089a464c22991ad806e02528d5c7a10da146a611a823d1765469e14b829319b1469636091518f421a2288dc063047a446a03ec65900fa02040418c8f19fe06dc8a85195a32a018432c865702820e941d781cd0a8214dc2958d18a34716e468851a19a2241dc687519581f604048ca519f8cae138429f8d18a33b1ba417c519b8ba20be28ccc7c30e01465e1e9847aa32b203c64751938cae023483b844d181a11946cf4ae981ce038c5d74ae795ce175c5745191a2760bd28c7c29117ed463668885811b35462e3d88690a1ab435417a518981ce32ba81ec6230cb640f43cc51878c8e45ca8c2d02d0ed5440e31191030ed5460e83485728f731ee432d5181874a0ebc2eb82f8a2ff03c48bec053015545ee8859168a2f3020c03181d722ae09dc36791778f621b628bac06322ad45ce33491718d061f028b7c1a1030e030404a916d8d321ebc347516b81ba0a5c17a5169810e012405551678cb2174454d51658092012c0cd5163891212346cd467d818219f435151618ce6457e34e80c0a2bb1e8438c515b80c60194687515983a20a328abc1d7044543f6043865721f945561e5915389c210328a8d0af05b6453e016828ca29b195c244848d2297353c83b8d4ca29316e41e585070889436604490d8a28f00dc06c90d0a28b41dc6d2514381f604044078c90a283326c83b8c9ca0bb013482e512da25a030289fc09305e644f6348913b8f621baa89cc7a10d552ba657685db15d144de07383b721ad44d61db8cc0a26725e42e8897aa2631aac3d0869ca25f091c5ef512d8d420bdc33dc67b0de144ae2dc8c7aa25302040418c90a24f1ebc3545113810e060c0c280ab00a230ba866c06121994386030803b01c2434603a80c121a21a12359c7890d6533966728bb3083a33a24cac65907860e92337c6592225086e32e8659043619bc04390e121be0b7c4ca82b32227078c1464995a1be0b7c035866f010e086c32c865707220b9488983a5075a0c1c18781bf036e08a46eb8ca7006211446dc8507132a1e44333512583aa020c23684651b2e36e402383c90025448e2bd840ca2330ebc0e25113a1c2437c0358cfd0cde444c119824522122f8a86fd0e119fa348411b911921be334a88ccd210cb2448c6b182d5075a06ec88c5123a1c23484337808704360a3c32e865905ca0acc16d828d005a203c6538081224a448c0738cd2a24b196416d866f010e0a340119113218e03540df8dd6a2470afc031865922454386337821b051e196415282a91a7e358c04182bd21d6067c0df81bb1bae322466990c700c2)) (q (ReplayFast.packedGroup 6 0x35aa923c0cf0842109c6b58d67248b0f4420752438cae1ac43d886bf2483071c2a08536a47f0d44683523d8076091403a522b806e061c04952179a7e484467e51e7858e0af46a251559b661c6683b84511b4a0f4c20e8d8e817b479c0dc81b7017a0d446bc46ad81a612142448da51bae1a462cd85ee872f16e46d940bd817a06dc0cf80d30196017c32b86590d5a485c6838caf236a472438c8cff239a0a34147802d0062077c0bf845119ae060c6888085072e1ec4348809317f6487c68183b50582090c86b43978d361afc060839703891c6605e91b523ce06dc683921702b209ac0cf80d300be020c16380c10d3a1e8438c922b1a2216e469085ef0af6455468792378b1634728e4c03700722fec8e48c32a45702f4065865720ee114468783d323df107468551b58cae46d2356c0d30d5a448e247848b218e1c568f785ee8d5b484c8f381b722461c5438c871b0f5e1e843c4868f0d3a1ab491b8d2724560b246c0923ba2b235f291cc2cf1a7d48de1a891e6a4670ed417c51f786a235b2891d1e7036e017c8fb835122453396065806f0cae33b483b845107a63392891c0d3019e032c32b8d6d20ee11446b58031078a13848918230a3ef484c8f3815904d606dc8fb85b924630d4469351f7a3ce06dc02f91f7246248cc2bd9155246a166c1a88d6aa46b0d446c0523381a6033c11885ef03ba33f2918c0852426479c0db819f01a648cc2f780852426017c2bd91550b3635ac66092311a5d48ce6c08cd31a7e48c616390e0a3ef034c067805f046608bc2bd915523de36b42c88ddaa3df166c8ac8da8a3cf43640dc8c83036e31c405e8c6723ce321c8acc0d30b1a17ba8a9d1591a71443624790c6a17333443038cd2886f330c83b8cc0843f198c69f421d9962484465540bd82b209ac0dc81b7033e034c065805f0cae08741ab80bd197235e4119823d0472087c11080e11a8a33846be92111a4e020c21b83af217217ac6c0848f0b7203046b6869d20ee11443d08d6b078a1c648a950b98c0e18446c08d71091e151c420c0c1221a073221bd2111a4e031c06980cb0cae197419191f70c0e18446c085b91ada11348cb8450843b06dc86c805f0cb2317c63880e1059608741e09119047a0ed421b839b108110de86c8c5f036e31c41da81b9190648b40cf80d301821a643d786e905f217c48f7421da1b242e45f580370372320c91681b718e20b2c62f80e1033e017c069923101821a6c3d8866d0d321ebc35e86850d1e056413580c70196195c32c80750466087421b817f0306071404983af051e0c6a21bd0d918be032c32b802f01f604242288013184a31ec21b818b012942e686c81b9190648b40db8c710596317c070819f00be034c91880c10d321ebc35e86852392309401c8075046608e463190b922f948c6041807f18d248be90f8beaa45b195c243848b18f641dc63c40bd836e034c065805f0cae19641ab91cb1972038403a86850d0e1ebc3d886990d521a4491580bd057e0b146a28d27239a487c146828f180a00b4049818302fd48ae0db8cb901c206e46bc819f00be195c9158c3d01fa05042708d6b20ee35b40428487018148ae0db8cb901c206e46bc819f0196017c32b865923920424602817f00fe060c06084870902122c8d78d6ca23335141ab8c6ca173060c86c819f18c6317c88c90b8a453196416a91d8a44f0e64532426d80260304136866c8bcf181c2f351158cb23374691808b2229489616b85eaa447488c653521183be4842911c3731a7d48860ef82b48e3f1c3438f521f810e19641518288a43b181c2f5516da2da030290dc7b124331a6c060521781c232ba90acd2306e63512909c08b23e1484632c808b05420a2a907d1a5038948361b98164985f00dc01c8c2f17ce45f461c520b818e0c6a904d1510d25481e1b98274a40b12cc293850ca40701ac85e5201810609d20bec0890cae1964169831b018e03bc0be91ffa15e04240ce510f8112195c32c801900ae014c88751fd85a20a328f8c65923e147ee3e287038f6e1c0a8fcc5550e77108464f46978e761c3434b46dd8dba1d7c34a51f781de0aa418d51f58b22105283fc52920fd45f604380ef055245f233ec67d0e7547c60f182d9051919e636e80130ebe19e28f7d0d9037217ac64191e78cc632228f2c2d30451471600c8049221f06740bf41cba21e072a135c26b0732478c8c8c391077d43ae30485eaa17b0b4c85e50b981a6031c8f3831a84d742e432c826b074a325443486270cae18ec32c9191238a0d12135d1e504d60efc11990c3078643ac16a81b70376316c1a990bd191d479e154819ca3cb189c31d83432321471608f812902fd4646135836306b629528bcc50d0f8a1d4e3db8752a1730d7c13547a78f521e9a4c6c6a1018119be64a90d918e109ae32c826b12d619bc1c88395217119be135866f0f8a1edc3a9865704d6264c4c684b30a5e143239fc7b70e7d19be32b89930cde19a285cc3bf12f119be297898c84d7195c32c826b21ea42e48e291e721b247946a28c7100c232e40d1919101a606e46bc91791a4e0a3433780311a0e114415f8d6d010a121c89b517981ce020c15e91ef1b0217ac2f785f10af643548bc848b1a0e166c6b551ef891e47c28c8d0d923ca31c465c81a300c235148e286570cb206040be802d004200bc084819d23de) (q (ReplayFast.packedGroup 6 0x88405e819f01a6032c02f865900e234846538cd31b02375c863808101821a643d78685186634fc14681df249a33f2619c0bd194e02040cf805f218e030434d87b10db21ac406380cb0cae0dcc0eb8275051e432c0b485071b7241dc2288dad07a6087620e8d9680e326441e781bb044202f432b80711a3235e4651821d1a720dcc6198489091a44568a28db29867087469c81d7017a328c040819f0196017c32b80c10d361ec436c827b0b72455210ec0bd194602040cf80d3019e032c02f86570cb20a3401881d103be114467b8db30472122434a857b0b0210446d2407193220f3c0dd821d00e246bc61980d324be496411e82392229497e0dd866323594966247819f00be020406086990f5e1ba40dd86950cc6034c06586591a4e3514144828f0bae0bd2916c5071a9d46be1e781bb017a198c64a4071879e06ec10e83c1091e02f40cf808300e2323c64a8c8b1926075c11e83b524b108762478991017a032c32b821d04d6323c8d791bd20ee114464d922b87a6107464c51af817a067c06980cf0196017c32c828d243e484401881d117de323403f82390d2a15ec2c08411193508762478991033e017c04080c10d321ebc3428071235e32bc926821ca35f123c4c8819f00be020406080710d321ebc34783cf0376198c04080d3019619646938289243e0a3c9158c04a1cb198c6934071891e26440cf805f0102030434e87a10da21a6c3d887290d321ebc34783cf0376032c32b90e520ee11342288453245a0f4c24890fd24be49840388c0d030e46ba930c0811a162fec01e8187012901c6040805f0b02455c038841d22de302292fccc1245f107465e522d879e195c0dd848f033e017c04080c10d361ec439490e520ee198c6b884211ad54396040848f0cae19643318b991ada141c1e6c5b9151211141bac37507990d561aa903c8d9b195c32c86cd19712e462dc8a8893230f3c0dd8221017a034c32b865901c2038c06c80e5191632e46668cd3196a2fcc663921f21fa32c4366ccc306e616e42838a88879f088403e80bd033e034c065805f0cb2316c6338c8301021b3491683cf18d20a3401881df18c608e44c88c89059a2e4434a80e301b248bc6364b91819e15ec2c0841118f1264603e80bd18b6088464180cb0cae196406983cf18d20a34018845118f6141c63381df18c608e4144922d0d9a02040cf805f0bde17ac2bd8b910d2a0afc63686090616317c63f855b0a8e264234ad0e504450f3e03e8221190648b463386cd017a316c040819f01a6017c16283cf191217bc2f5857b0d2a088c36a875f0d4203045c8c0e301ca31b43048c7e8d2b08f4636921d190d0f3e03e8c67058a0884641922d017a316c0408b91033e017c32b86590d2a31ec28385b915120dd462f80e101821a6c3d88729088a0f361e683cf20791a56065865720ee114463c85dd87a6107463a422180fa06f463385dd044201f40de8c670bba08f46368c87243a02f462d81bf18e208e4631921118d20dcc36680810596317c070819f00be1a5464486570c6e18bc32c827b15361b642d487b120ee1a6c63d848901811a560de807d18ce177411e8c6d190e487464480bd18b606fc638823918c6484463483730cae196434a85b90ba22a7463d861120ee31fc2108c78a43b034c90e46958cae18dc3178c890b5216e483b8c7a8bbb01f40de81bf18e2317c1d9807d037a319c36680bd18b602040df8c710596317c070819f01a6017c32b8695044615ec2ee85ef18da32242c08c7920ee31ec24480c10d321a6c3d787b10d1e1b6492f8c6906e616e413d45dd8d9a02f462d808118be0384638819f00be0b941e091e320e632242ee92588d9b034c065865903a2075c1468c688d2b017c03e81bd037e31c405e8c5b18ce317c07080810596067c06986d50d9a1d7c3d786a10dd21a5488c83c105f2478c2f885d30bd6322234ac1bd00fa317c07080bd18b6020463381bf18e20b2c0cf805f0daa1d7c35080c10da21e8436d869501a6195c31b862f24be31a40eb837304f6177c64485ef0bd6181c30485a518fe41dc23e8c7aa4bf02f40de8c5b0102317c07080d301961964144921f051e48ac5f5525d8cae12242468436a4b716e46935259859a017c07180c10d321a743d787a10dd21b4417c82230be2173c2bd8ae6a0e70afc06985ef0bd615ec2f8822320e60be292bc28d196149560df8cb880fb0d4c03e52518f6e1e6e3cd8622a47f0a3c13a407d80fa32ba8cac6570cb20e6c52e4a5b8a5e296a619c6631a0d01f605e819f01a6032c02f86570cb2038491f81bf06a6323c03e8d19236a49441d292531a4230cc183919519fe0a3490f921100622fec0cc8cd708a2061c1228d110a0e238a8cac07d0592030434c869d0f5e1e8435e86ab232930ce8da819f01a6032c32c828919fe0b248668183030a061c61990c917f5494e06985eb0c0e3472928c995247d493e14790c8a49b017c11c9249807601d291fc353247d491e8a886eca3d70404040924302c946b606980cb0cb207440eb91ea8d5304f405e81c10cae491c6b886a91ace10a46ba85550a6d1aa605e8c950202020409e81c101c2067c063805f2492050435487af0d1e1af492681c70a82129c229846d235a3012926c0c7019606140c38c3d180a0144925c46d0159492606786570a6e15546ba84df248a) (ReplayFast.packedGroup 6 0x492602f8233049209449248cfaa4d3076c0ec903ca4c301c490980bd24bf09ac8de8ca6888b16e4222524b818e032c92552538cc636e291dd1b5245f02f403892131922067c917523980e2484c65880bd1922067c5fe81870cc634e4917c1bd18d247ac1c981c4a36b198c69c5163858e48e263ac0712426032c32b844d08c243f42298c751b1f10746954c75a26631d420e86631b2d31d691782c722b202f403892132252017c63a81bd1946363c8b18c1898eb0b1c8ac80bd00e2484c894805f06a231d45f58c5b22c700f48b75159a266101c0389213017a067c246848b08fe444c6538d3f0436375c6e490fd1b0206f4610837319a632240c391eaa2a71144698513380fa034c2f5860900e245642108dc4a2474954666407d80fa448c4ca8d44887b0b1c1b9800f002205ac21e827aa24701f46af807d00e245646b186631ab606f41a88c6ca19f198c6ad407da19e01c48ac807d19a1433e03e89951972448c0389213132a01f405e865919a6322c65883c106e629942dc90cea25f0a44179512380fa26541d88cb8a19f032c32b8cc320ee114466083d3245d26e683b8db28ba701c49098d27017a44a4065805f0cae00ec0ea801304ee0f14110c5b923e501f61db807d00e2034c2f58995078208842e99213186602f4894819f00be195c32e8659224626e46538d3f244626d452e8a65056a091c86b90cf0876372487e8db8937302f403892132252067c02f89b8a24702f403892132252067c02f8d811373176412390d68ba7034c2f5807124260bb417585d31b02349c89982911afa093467045d385da478c17582ed01a617ac03892130cb2174c4b285d11a7e0a4467e824d1bb5174e17582ed01a617ac05e8071242644a40cf805f244609c42e991330d3234f412687af19b21a14924422180e201f44ca83c12426196411083b714ce2bb4138839b1a4d0886038921301a601f42f5899518660f0405e819f00be0edc8948659225a299c57685df2446360203ec0712426034c067865d044201f44ca8615078230cc4dc91230565444e8b18dad090a36e2849cd79037a31c24dcc5f1017a01c49099129033e017c3449093222606f40478199225e0a4c4dc86a918e126e632c83b5136a26e489685df194d44be05e81bd00e2484c0cf8c911a4e31a40c3839b23d51a2602f803b048601d434487a10dda0bd491982911a4d444e0389213017a067c0639093037a44bc6318ce1191a2fdc8898cd906e647aa897c07101a6033c891c1dd049a08a2849ccf7049a424a1e7c699018101f6038915900de44bc03e91230526197403891590c36034c2f7859b0be202f49099129033e017c6d483cf183a121487e8db6a28343f46b6512380e245649098d3c80fb01c48ac92131a7a197403891590c36484c8a082b521fa034c2f7859b044217c405e9129033e017c15e807d037e448c8a983b519363274242912c80fb01c406985ef0b36456405e92132252067c02f807d1b4a36cc24290d4a2a70af432e807122b2186c9099141056a43f42f880bd2252067c02f86570cb20f0489183b506e644b452e8a65087636da8a0c07122b2484c05e8659236e0f048918ca5136a34f2891d23b00e126d61da83731369088603880d3224617c405e8071242644a40cf805f132a30cc1238220a127189c31d81dd2126084a619d1e70582349a21bc0c121aa1a643d786e92466349c1488ce0879f484c69e82bd0443030434c87af0dd20edc17c407d80de44ba038c0bd033e034c065805f0cb208841e781bb00e217ac2f88c3300fa323c6578d071a3246d404080e1086e0f0468183b5225a0a3c68e82890c0a33fc2ad8d1506e6151c52f443780fa494c038407d9866034c03885ef0af6088405e80cb00be196403e84371946333404080e124be454c9308d5b076a41cc0e881d72281498606985eb0bde195c31b862f243a18242d28dc120ee11f46d9525f886e01c4110823d1ab6495e90e8dd2a2a7067c060869d0f421b4406980cb0cb21a548ab9152a2830a3469c44379866034c03885ef0af602f40cf80cb00be195c32c9261086e322c07090d322820a3401881d108a21a540428c9ca28344a464881d70d29434e32b84870916450221bd2611866034c03885ef0af617ac0cf805f0cae0204869925724b21a54243848b086d496607180e5196a1824663525781a6032c32c81d103ae495a869c0e10102498403e8c3301a601c42f7857b0bd6067c02f90d303a61a542409269243a18246e250d381c20204930807d1866034c03885eb0be208840cf805f24b249a492f80c1076a434c17c526981a617bc0658659090e122c93383b520e607440eb828d0ce5499e6af858b1a99498603e823d0472497e05e807124ca173406985eb24be4982932cc9324c748746525261a17232d292fc0d300e217ac2f7822124b2357c2c586051a9a10846a9525981a617ac2f786570c6e18bc32c921d0c12169467d855b1b8a41dc90885471b6e34f4283914586e62a0a03ecc3301a601c42f7857b079e06ec110807d033e017c3378cb9235a35e404080e1235e1a5411e9144a35f195c243848b1ada455683b8d6a986701c41e781bb18660b2c15f91459a8a431e90e8d7c986701c41e781bb1a0e0b049298d0280e30f3c0dd80711323264416682cf1a0d264669082cb1b0101c64c883cf0376)))) (q (q (ReplayFast.packedGroup 6 0x1c49099129033e195c0c28187188a14dc2a081cd07321aa2622cc2517d645f491f4c09830633040c28187188a30348be90c9247233a238ac071242648c4634463982b601f405e8071242644a40cf805f0cb2058c86287150382174c10d82c901821a643d786bd0c7230248908ccc981318e4038921302b6058c05e87150382174c10d82c900fa4314894819f0cae141c60490771986433463d4c0982b602f403892132252067c66090cd18f118e605e8071242644a403e815b218a067c02f81630e2a07042e9821b0592030434d87b10db2195c0c1815f0c7231446d2463982be060c05e8071242644a403e815b218a067c02f81630e2a07042e9821b0592030434e87a10d561a6c3d886d90cae141c31c9077198606140c38c47181e45f462590c88c7305740cf8c790a5e18e238ac07100fa056c862921302c602f4894819f00be195c0dd834306e60b1c0608c090d361ec435886d90ba60594006827b0e2a36946eb9077072d1c560ad8714a18b034c32b8ce5221a369435689b899cb17ac34886091b4a12046cf4c09830601c4909815b02c606ec1a182c706e602f4894819f00be195c060869b0f621b642e98c091b4a375c628cccd20ee06140c38db318a230642dc90c9051e09e2604c3430e2b141c33185dd8cae43122e9c15b00e2034c38a43438cae35ac6bc90770a0e35b20b1c6730a0e34e20adcc09068644cc03892130cae19640ad81631512174c0df8d271b0248f42dc8d6c8ba7195c0ad865902c62a248a491592266101c03e80bd00e2484c894819f00be18dc31781c12372086c06085db0ba249ac5438a8b2456167c0808611084231fa0b1c15b22920d0c0cf81630ba606fc92a91eb18e1174e8a49159226602f403892132252067c02f85d3249203022e9c16319ca04042ee4163a29244cc0ae85d3037e49248da415b82b645241a19159226602f403892132252067c02f816324d6030492791b98cae07048dc821aa4d745241a1807d017a01c49099129033e031c34c869b0f5e1ec435e86b102ce04046388c5f037e320c0e385410a8e31fc2558611190d058e0ad91490686456489980bd00e2484c894819f00be058c67280c12492493e0df924b9a4e0b246c0524980e2484c05e80cb0cae070410d82c91a72141c698845107a6363a672c343033e195c34c87af0d7a3394920925499cb1a743d086ab0d321ebc35e9149068602f40cf865903823394890d121038917768a480cb0cae320c2838c7b0bba11428a4c34322b244cc05e8071242644a40cf805f027a06ec8498d271b020b24060869b0f621ca491e91491ad948f61a180cb0cae114491dc41d07a6359a0adc15f02b648ae2e981bf2266174c10d81bb00e2484c32b91b523730b246348d3909c2178459e51b58ba606ec03e807103060d0c8ac80bd242644a40cf805f01821a6434e87af0f421a143558ce5030e36f431c84e1183245f467b911d848a43826dec05f17d645f491e8c6299cb067c02f912318be31d627081408ba7060c1a19159226601f405e8071242644a40cf805f1a4e360465c82c9030a061c0608c3d180a1a6c8be90c90f623384147866d0db2174a1a1c3431811312e14780bd00e2484c894827504f2075467e85b919c931068da8d3e985f092485e4c09a26602f4065865724c248ac2284343817a01c4909912922b2067c02f913322c6030434c87af0d7a0d0c6048d3f247632c2604c34318ea02f40389213225245640cf805f2266458c060869b0f621ac41b981650202108c2108dbd18fe051c07f8c4a8c4f114c2264343817a01c4909912922b2067c02f913322c6030434d87b10db21ac406380cb03060d0c3138c2b17ee0dcc20e816b001a03fc13a8c41051e01540554bf79962061461a46278686060c63a80bd00e2484c8949159033e017c899916301821a6c3d886d90d6201f406380cb17ee0dcc88e816b0c4e00346048275051e02ac2108c1297ef31d4038921323710d0e0c180bd00e2484c8949159033e017c899916301821a6c3d886d900fa0b940af911d0c4e0d0c002803b185e33645fb924f04e90d0e63a83430a8249242108cc6a49302f40389213225245640cf805f2266458c06086990f5e1af41cc81cc8687195c29b8342a47f31a45f58c63219248e60ea923e8c73017c0a04627830e32c465581d5052a09d21a1c07d2266456405e8071242644a40cf805f22c6030463a815f223a05740c1869b0f621b643368391019e032c31386570cba18e40e09239030a061c92581071812051c924834309a60fdc228803308ee07448648013051e0f2c13a8d308687041c313863b068604ea925cc590cc63142924c0c70196195c22680ad181e141c60c4c0980b2014420e8c08a47301c490991330722032c32b8cd31962333420e86cd197a0f4c228511d80e2034c06781dd223931d605e8071242644a48ac819f00be44cc8b180c10d321ebc35e8c7524c2492469f8cb1247248ec03892130306061461a80512496363a924d13318ea498405e8071242644a48ac819f00be458c060869b0f621b641b9924904ea0a3c9355249a26602f40389213225245640cf805f22c6030434c87af0d0a01f406980cf03a24924114526ba26602f40389213225245640cf805f22c6030434c87af0d0a101c03e80c701a6033c31b862f24920c7c11786110b3d) (q (ReplayFast.packedGroup 6 0x2f46068491188a0aec16b82e305ba174c69391af1a8a036401b829322da024a622cc0d00e2195c2f58c45011a113422884a118a3009406a4c45981a17ac30285071b6d303605e86570cba3034046844d08a20f4c23d808f188a0b8c2e984210685311632e8c0d011a195c226845107a611ec0129077017a01c406a80ef185e10846b891b71aa530be1a191b71a99303605e8507185d02f628386570cb20dcc05e8023003e0094068828d22a5056e04080710cba19641b98d39011647c416e828917ee0a3468c8db303a2077c1658cf70472056c6068dc082b7017c072847d02b530be0388659238235b20b1c4a101a902f62838161010201c432e865906e602f40b1808b23e20b74144828d03a2077c5fb8715181b17ac06a8609181303c415c4bf78cb2022c16e828d0062195c228471580be36c46888ced01ca1204165823902b717bc2bd8694817b0dcc05cc48b080e141c040805f0cae02f424886cd1a6232c40ad808d089a038401b845322de0aec16080b90bd51b3631b862f011647c416e85eb0bde18142d240bd8a0e195c32e865900fa0234226845100620f4c23d808f0842056c16e828c80fb10846d8407181a602f403e80e301b203940388c9317de327c87e90eb24c11aa62f586911a9a18246cf46799bae13846444671984243f46e445d39af235c460285072281056e69c8bfd1a6a141c87e8d30817f18246008d5b21fa48b205ccd230c1234d2038c07d01ca036407180e100e2484c32b8cb519622fcc66390fd198602fc66985b901720e44891850700e6264c1288cd0817301f407080d917e6039466390fd198601c49098cb1017e334c2dc86570cb232e405c837307922a2465e843508da29b205cc07d01c203645f980e5198e43f46618071242632c405f8cd30b72038c65a80b9017a44a40678cb90d9a0dcc66681bd18be04040ad8c2f1955056e02f803b03aa19e413d40bf80fa038406992590bd501f603880bd01a6195c0ad807d193641dc348926080fb02fc0ad80bd00e2484c894819f01a6017c32b865917ee06fc0de90c90ba601f433890770d521c5435887b10d36030489991d706e62a248f585df19a51c560b3816902020dcc63846a981a601c40ad81bf219202f49099129033e017c6288c45018101f62e98bf7037a06fc05f815b0cae196438a807d0d5241dc89991d706e62a242ef92348d5336b466091130906061c8c9407d83061c542e980d300e2056c5fb81bf219206f405f807d017a484c894819f018e017c32b80c10d361ec435886d90e52432c6049077181a04040b583730d5232e2606cc7118f610f42224c099ad60dcc604471597ee06fc0de871497ef02fc0ad80bd00e2484c894819f01a619642e98c0d219206ec10d82c9196231a48a18bf702ce1ac43d886bf22412fde0389213181a174c069815b2192086c1648cb100fa19cc86280bf017a44a406380cb00be060c5fb818717fa45f40288cd9015a00ec122845300ea1a143d787270bc2110a606c5d300e201f40ad90c5017e02f49099129033e017c32b80c10d361ec43588729236a06ec10d8c0d02ce003c0808c7918d241dc2228c7a981b195c606907700fa46e405e8071242644a40cf805f01821a6c3d88729017e36f4661920d088936f632b9077030602f403892132252067c02f80c10d361ec439486990f5e1a1405f807d030e36f49068445181e45f488e8ceca41b033c8924c0d8306056c03e80bd00e2484c894819f198231e40c38c0d22fa447467451b9830602f403892132252067c6588c69030e2ff48be911d19b146d634d87b10e521b643589129033e195c8da816902ce003c8ac83731ad6360483b84451ad946d60cf80c70196195c0c19159219646d46b58cb920ee06140c38d6d187a30142dc80510886114c05651b58cae19641b98c09151241dc1cbc663072d432e6698d8121960dcc147816b001a09d28accc411a4d1a8e35180c0a293198c6d9512b86e616e4283850904f62e749344c479906141c63d46399bae141c2ee44339b5a198c6d240bf82b601c40cf80d30cae18e40df81bd017e4324623912b0ce241dc34891d706e644cc8f58432a26732242448c7a8ce306f40df815b017a01c49099129033e33049218670a257484c697869118a1432686482c7059235ac3488d80a193484c6938d2f0d22458a623c0bf0c7206f40df815b017a01c49099129033e034c02f865701821a6c3d886b10db219c483b8691188a311c0b2800d020209ec8958c88988f18e405f8c450d321ebc35e81bf033e195c1b992411971311634c87af0d7a06fc03892131a4e48bc658467198f234bc6b58101241902fe62285d3017e10ce92e8cd2817f01c4909815b18a202fc0ae815f030601f405e9129018e033c02f8185030e10cc24184892326311c6078d9b22fa4324676828f0076075413a86db0f4219c40099125878a103a219c187017e05740af86590bba432c610847d087610cc14782a91b9229b413c8cfd224a1b6c866c7a10ce1314633984891a7d311631c81bf00e2484c2e98c451897458c9254c458c7206fc0de85d302be060c0ad807d017a01c49099129033e031c065805f0cae030434c869b0f5e1ec435e86b10db21ca438a8c0920ee31146699255198610f42dc844104f2114c048828f01622fca622c15f030606f40df807d017a) (ReplayFast.packedGroup 6 0x18bc32c8da50b520d562c08a9a82c70b4490f401f82c236cc00f8d79132a057603890e8803f007c0b08dd70912020402f81ab059e030434d87b10db20574909912b1a71057600f81611bae122404081ab00be0b3c060869b0f621b6468c815d1a7216e41b981d704f505760b08d19003e375c24480810356017c16780c10a1205746ad823d02c617c42f98dc106aa032425484530869113e2db903c886b1224060869b0f621ca42e885d70882004434a435580e2056a0b1c08b059e2e7432c90d5051e0a2c0e886950afa0d520aec08b0d361ec433686990f5e1a3c0b0808100be1964168921f05120a3460c828f03a200dc21b8093086a05740094161803e01c40b0853102c6141433880e101b203942e982df089e2652338c531003e05840b18505197a0b24046910d035a020402f865701821a643d7868f0ce226546a283430842189c2e94671803e443404081ad0a6205840b18505197a0b2402f80c10d321ebc35e80710cb20b4c38c8d811a1514160d680810a0a0b4c655850505a619c2282c6890a0a19c6331910d058e017c06086990f5e1a3c32b90771b5a358c210808d0cae19c4313c2930c4e10da282c66318a1058e0b0801f02c61bac28280e301b203942e982d51819141600f81610a62058c3758cbd011a195c22883d3057641dc88681ad01022de416a8505188a16048f74b7999da0d0a375c08d0cae11441e990770dd51a2606c80e50cc619c20b1c16100e2058c07080e301ca3034227c719198d058e298801f089e32f4164865702c241dc88681ad0102017c060869d0f42361428282c9011a01c432b8529084235248258163089a114401280d50d12127c2ed85d716f1141665e8d6b1a1e14146a64d85803e443404081ad0a62113c65e82c900be030434c87af0d7a058403887191a92360632b907700e2196429484211ad60ea41d781cd19811c6604686570e31352603886591a170eb46b8444f803e058429881ad01020dcc331844e99e30f4c674c0ef08f5113e22780d901ca19c2227cd2103ae0b1c32b9077011a443402f80c10d361ec436c827518a2358c10e829307a63084233844e98a3195c83b8dad011a01c42108dc90e3303dc62884508a631c640b0808d0cae14c467482db08a248ec1a14ced883a359a674c53102c2023432b8659051a00c42284cd18ba2175c8b3815f128d32f610d8d808a630584046865708a20f4c2984cab81c60394606cc0d21fa354a38cc01f0cae058483b808d08a20f4c375c663043b08746d6466b8046035221bc037012d0586283801f221a06b40408db9086e058469887191ada0b7c16a86eb0cd51c66283801f24a5058621b801f0a0e0582375c0e1198510de00f850700e2196492984368cd734446a78505847a19aa0b0cdb905b6198c6b640b9869e344200fc6570172007c05ec08d0e31007e05c801f0102017c6d980bd0a0a0aec16b82e105c60b746ad8d191af234e407181d7047a06ac0b0843b0dd5058602f86950af605842f24505817a02e42f581618c0a374a05ec0b91b6614245ce801f0102017c6e080e508fa02f415d82e105c60b7468c8d791a72075c0d580c10d361ec436c827b0b760d5205ec0b91b8217bc05c84211b4a162c6e940b9817202f416e82e105ae0aec0668507035a020432b816120ee113487e84610a62303428286051b5210746c9450580be17942bd8c451a1e353411e8504988b017c24591610d11303607180d918011a2602f86d1083a342c6a481d7047a088a298c5071b1e19ca0b0c2dd05c20b5c15d805f1a62353c68880e3047a0584282c1d70bca15ec2988694817302f417180b9068610846b840b9817a0b8416b82bb019a141428381ad003e020432b80b90d1241dc22883d3181a10842138d84981b30346cf4c2f83ae2e6e11e86948d13017c5cd8db11a9e3444072848103ae08f406086950d361ec436c827b0ad60d5205cc0bd05ba141c05c40bd8a0e01c405e85eb0c0a36dc0b1c65702c502f605e80710cae1974344808d20ee1134228802507a6035423d80ef185e1084606c41d1b111a2605e85070d1235b2424c54710911a2603890f8886f0eb46b640bd8a0e01c432b80bd0bd610dc0b1c08d08a200940b144378bd605863028db682b71964045828d004610da05ec39100e2195c32e80bd04d20b1c0ad808d20ee113422885eb0bde00c4012801d07a617c406a847b01ae028407791ed0c36163410a816119d233043448d4c82b7056c2838c471b6210846cd869106ae3442400c08d004a11420adc507003e01c432e865900d2056c2f58609086e058c6988d4f181a03540438c0f056a0a4c4004c0d9a9e34c41c8865d0cb203c466183c11813303c15a8715852626d20b1c657011a058c22644378cba19640458289051a03540ef8c0882b701a41c881ad010201c402f86570cba02f413482c702b6023483b844d08a203542f585ef006200741e980d70be211ec05080ef0c3647b42c6821502c2367c6878cc11a9a120411e843682c306b4040805f091610846788d15198e354c11c843682b7141c6d885ef0842366c2c58db6817b141c0d68081017a2fdc05cc0b90ce502f632c8d31011647c414681d103be1c5200fc161017a007c06882e302b635e200fc0710cb2007c1d68d78803f19641b9815b1a72008c00f828c817b057c0b0808100be))) (q (ReplayFast.packedGroup 6 0xb04060869d0f421b442988d2f00da162c213841107a234aa298c07105ba15f42f7857b0a611de6040805f0842040c16080c10d361ec439486b103b2007c32b86590bca1de41b9816b1516003c006849503b610fc8d04779884217942bd85eb05ba020402f80c10d3a1e8436881d90a62162c69e45bb8be20e6417c41038b9a076400f808100e2017c32b86591a8a35345cb81ab20ee15f46a786911a46485468185d303ae2a240ed80c10b762a1c34d87b10b061ac43bc816b0f6e0414081879a988b17445b24c398be60f325cec65d173922ae6b685b916d51aa62e88a8a879b195c5b585db16cd09e66368d57028e30e20ecc01f00e2195c17283cd00d6484c16981d904f231143548cfb197a122437580f701aa177c4554cfba21a33ea622c27905a6101c24286eb0e3215fc88946eb988a36c213cc47f090611f42ee8691188a366a0ecc3cd05a601c46a483cd05a601c432c83ad03b209e41e682d3242601ac172801f00e21aa46e28da921921baa6e2cd71197a03dc38c8dc501a9432632b865921d11bae8728d3e86eb198c1ba41d9879a0b4c0388659075a09e41e682d32426007c040807100be076462580c10d361ec439490c90dd6141405e46eb8102017c1e6921305a609e40ec8c4b018201ac00f80710cae196437590e986e6211433180d501ee3722864cd271ae232f438c8b991ad909e61e682d300e209e46a4c1ab1a91431629f81ac84f30f3416980710cb20eb413c4b8f8a8e227a13cc3cd00e2108413c8b8f1b5243ec6bc4dc5914635b26d4d21319f7007c0388b9f8cae2e4629f83758cae19646d28d391bae41dc1b98b911b6509e6040805f079a0b4c21090c901821a6c3d887292426007c32b865904f22e7c1ba427984f20f3205ec01f0102375c69c80bd173236ca5cfc5250cc636a2437c45510dd2e661e5844494fb2d642958b3c93cb195c32c8a830a5629f21bacb991a4e35ac65e90771ada16e4862837515111bae33186ea835b06ac0d68d7884e712442a3855b04e50e7665c82c7196109ce32b865915062d64139839d1a4d0f3603890e9079910ce2a381cc879b007c038865719f610cc6b880f7079a15fc8eb88a122a90f3621980710cae0f344dcc53f1af10f3667d84331ae203dc5cc801f010201c402f86570cb206b42bf8991197a030434d87b10e5222846b5806d20ee35b445180d505a20f3469348a38cae022c92d88aa914332f468386570c6e18bc32c84070b0216a445088a316ca2a1c06a85d105a22d9c69382ff04e227922bfc2d721d510ce67d80710afe43ec32b8b9f221a375c2468489137210ca5cfc65716f20b5c2f590770c1237042438db08aff141467d91411b8a06ac040805f19f645044c880c1003e195c32c857f080e41dc5cf911d06e60e5c544511d80da01c43318dc11a7203dc8924b9f8356020402f80c10d361ec439486d90d62007c32b86591b921bac2ee80f706e6075c21e843f108a05a413a84530122060c14780b1184115fe00f80710cae18dc31786590b5210cc2bf858111422d9454383730cc6174469c911d16cd15fe34d87b10d6206ac00f80810cae19645cf86eb06e605ac5438105020615fc81e514185ae0762899c58107362a1a898ca8902d616ec0828103207944ae3d8872899f7141467d512581160b4406a5123811a113267dc01f0102017c32b8421224233ec6bc8d6b035a01b483b8d6d2246264465e80c10d361ec439491252189448e16b85eb0c0e35f2890c657090211f488a4cfb99f60d3c6e2511d85a243e267dc0710cae2de416b85eb0bde01b483b86070af643e467d8d1d0356007c040807100be195c32c82cb01821a6c3d887291b6e34f421f845506e6307442280ef01a933ee67d8d1ca1f31964045828921970c4406a4cfb802206ac040805f0596030434a869b04721ec46db8cfb0d621b6421e92111a794316222843f1a4e11540b18c049b8b34643318d209b7b33fc0b18bfa9b5312442ad801f0cae19646eb8cd30dd6151c8a24d8f980a058c6934d898356007c040800f079605ac1b9807c9b0b1af40e64d81818244c40a041618c6e18bc15d85eb0bde16943028d15057e354a00fc65702c2007a6a4c65903420eb465c4d0b8cae43da54ec5f10bae2a72676ca9d0bae2a8254ec65922ce2a72536c65d011e115423b8a6b8cb229b42ed8a6a99d301ac16980d4995732c40b18bf29827304c0b18d3496f318dc3178b7898a309446e241658d621b643948164973b0b845ce85ea988b023432b845107a60094226865d05a61c6467480d48d230b843484c0d872219646a68cc107822e4e1da8a64971f0b8434885ef0b1a36a213cc2d30d2217ac3038da883b7017c2bd8695047a499a0ecc5eb0c12181c6e2416586e60b1c0d580810cb2142421e85b9088209ec428827908a600340ea81db03b20a3c0b28183012240f45c78b9300a602ca5cec5ef0b1a186a5bcc2d70bd617bc30385a48dd71a643d786851a7e022c8f88d21249a485a344c5ef0b1a34f2338c6711b3634bc23e86cd1b3d19c6203848508fe34c43668db08ba70b041658d028afb197416e85eb0bde162c0ad861a8a63017c32c8d0f1a5e353404582dd051a08f40e882228a0b195c0b0c0710a7d01f62038d310d9a01f200fc161003e02f632b80bc803f058400f80e1199910d668c8dd70c6e) (q (ReplayFast.packedGroup 6 0x40c0b0808100be09e40ec8003242630cc060869b0f621ca434c87af0d1e007c32b80bd1ae232f45cc8d6d011a43f43138c04817b056c03e810302c2020402f827903b2000c9098c3301821a6c3d887290db21ac400f80710cae19641b9884502d605a400680ff030609d4147829305220dd421e86630a7e02f221ecc59184233f402b877886eb196432b8a890cba185c3548dc882b701f40b0808100be09e40ec8003242630cc06086990f5e1ba400f815b1a7d087603591f482b7349c6198657077a0ec4123919b15a901f60b0808100be09e40ec8003242630cc060869b0f621b6435882e100fa056c2f7858d1af9056e170806b03b2007c04080710cae19641b9884502d6003413a8293173a17bc06a858d01e2307203ec2e124261a22001c16104f2007c040805f0cae01f44c880c10d321a6c34e87af0f621e8434286b10db21ca4368821d02b6000c6b58d07197a41dc11e8d6d22ae11142bd83c920a6359a001c01f020626440b080810cae19641b98a8902d6003413a82932326000c8d18d2080070584040801f06e605ac001805f047a01d20adc21d02060584040805f00fa264413c81d9003e01c432b83751ae235ac6838d2700da41dc0ad823d1ada032420a808b01821a6c3d887290cb215ec34a81d100220a2c21f828f08a643542f884a886eb01f43bb821d02c2020402f807d1322030434c87af0dd209e400f823d06ea10f429880d10af61b3432b86590bb6175c544839505f11b3620a8dac86eb087403e801f1a7e14141ba45318116030434c87af0dd2196434a81d107320a2c14782f2887b022c13c86590879087608181610102017c03e899101821a743d086d10d361ec436c86b104f2076400f84070a621b3410e83731a0e32f411e858122ad087631786370b52007c04086570cb22a24422816b02d22a1c00680ff0306176c13a8c59043a0a3c149805918421de607880aa8d9b18bc03e8637080e16a44c8816104f2007c040805f0cae19643668d071a4e32f411e808b0b022d9434a81d10ba20a2c14790d48d9b01f436687779a42141454246cd803e0764081807d0a6218bc31b84070b520584040805f1322030434c87af0dd209e4038823d0d9a056c06485bb0c5e18dc20385a9003e195c3bb8581188a0f323bbc01f03b2040c29884070102017c060869b0f621ca432b821d209636e41e587768d9b195c32c91331a7d10f621e82888a6318bc31b84070b52195c32e8d150c2e37242c08c4516cd01f60b081d9010201f429891e70d9a1de468381d703b617943cdc6051af91de6040805f01821a6c3d886d90d6209e40ec801f0cae19641b9884502d605a4006818304ea0a3c14982910ef219ce02f80c10d321ebc374823d0ce51b3608181610102017c0ec853123ce030434c87af0dd201f413c8d151ae208f40eb867383b616ec2f2453182c201f40ec80710a6235ac2bac57d1a4d14c62ba816100fa09e40ec808100be0b0406086990d3a1ebc3d086e90da214c43398cff047a16ec040805f01821a6c3d8872903b2007c2f585e50192076c2548011220d05860d581a1197101f603e816103b2479c13c801f0102017c32b865901821a6c3d886b10db21b346838373108a05ac0b4800d030609d4147829305221de65fd917f19ad1b3634e87a10da21a643d786e900be08f48ab857b0bca17c430282f9073235f20b0c1d90206007c32b86591ae20dcc1de839914b901f6203810303b2007c040805f0cae15d436681611a4e06ac060869b083a1ec469e8d2b0d621ca4302904b1b1217ac03e80c90eef10fc22984a88aeb09e408186591a2a34d46b882cb01160b7414481ab087b0a3c3cd427983b226540ec857503b2040c6a9827905c217ac3028d5e84f307646a281ab172e007c040807100be195c32c85d301821a6c3d886b104f2353421e857d1a464854898427983b235140d581031aa6007c04084070d9a48540b5842301fe040413c4103820611fc2829120887b195c8a5410383b2265424881d90cba040c30b8421003e01c432b87770ef2484c455843d0cc62e4221ec1030ef2484c625808100be007c210849103b2197430b8777115606ac060869b0f621ca436c86b102b2195c32c843c8ef301c432b90c5020626443bb849103b2197430b8421003e020402f86590ef232f468388ab0be630e411e808b0af6435434a828f23a91de608189910102017c06086990f5e1ba43bb849103b2197430b801f0cae19643bc85f30cc62a2c1ca82f9047a141468c47798206007c210849103b2197430b87770ef201b421392451b2d22ae32b8cbd1ad6349c2f9907711552a163318d188f37020402f85dd847a0e6486b443d8bba34fc911843d1516125421f47798c6e18bc6d685a918711dde0ec81030aeb35146b18505219d040e0388659238212440ec8b9d00e2195c86284210206076400f808100e2017c32b85751ad6341c83b857d047a0afc6b68d270182075c34d81db0f6217bc2f286b10e52033406485f121aa0a3c1498291180a338402980af0156114c0c1844304e205a22bac4910842040c2e681d9003e020402f86570cba196416080c10d361ec435886d90ef2186c3cd8373151205ac213800d04ea0a4467d8a870ad6160c3bb87c30ed615d45424cfb8b16076c687479b83b2124432e87790c36020402f84210206) (ReplayFast.packedGroup 6 0x21403891050306113486c805f01821a643d7868f0d0a114428291c901262fec03a82a523651416042805f051e1772228cc6d06ae340a1bad0d906ea1b3213cc00300e2329c3cb8c93193a326c6478085091216ec071800300be030434c87af0d0a09e4208c35718b509e611e80e3000609e4083911b184d09e6036808b0006017c9268075191a00d401e81df00660f4464c41db803e01cc001826b03b6484c3cb90d9089a189c8b185050f2e195c32c808900e2060407d90d9080e444c001826b00be09e404280c10d3a1e843558397082216e433c81408823017c63a8d38872f14c4644427980be34c463d8db3010613846c042219a9e348c2dc8d6283b71c6432b80710a7e007c4c8807303b6022486c844d0cae1964038818101f6101c889805f072e030434e87a10d56114400f80731322076c86c8397089a101c8898221223247341478278872f18bc20386370b5202146dc8c7b1b664634270889684f308f4203862f0c6e16a402f884321ae43542c0839322cd08860ed844d080e444c02f83971882210c6a7808303ae46345cd41db8006474200fc073000601c432b86590442007c0358b9d05c21a4464d8089220a060406a81090e75007e38c80710cae14fc0398221003e022403886570cb20604010802f03b6343c91b841083b701cc110801f011243640389105089a195c32c81810042042413c82dd005e174c338877708221bac0eb808303b6121c1ab8c8284f301c432e85ef0bd6035439d861b0b161de200fc5d3000601c432b8c9d191e14fc0018071193615f464881d7010a324c071801f1946434c339422180e601c432b86590442022488281810042042413c8b9d05c2035439dc0f1033909e611090d90e3201cc226827905ba0e5c3884719800601c42ddc6570a7e007a226c0e101c632d21cbc3cb090a02142e986570cb20224038818101f6436402f80c10d321a6c34e87af0f621e84342866d0d560e5c226845198ce467c0a0444d8cae196404480710302042407d90d900be075c009803906ae30921cbc6570cb2022403881810212348c61a911b19fd09e632b8659011201c40c08021005a436420386370c5e17bc2f580d5051a15ec2d280d70c0a14fc2e98003003e1c4402f8085090a108469a8d15185e354a110c003193a088413ac2e10bde1634652422180e6000c64980710cae088429d842323f23282110c003191e08f411082dd1922075c24280850582038c02f801f01821a5434c857b0f5e179437485ba8443101c00186370c5e17bc2f585a50c0a1cea0ecd1e71866348a039c00304d601c432b865903b209d464a8cbd01120604017822104ea01cc1688d2684eb076403886570cba09e490982d304ea1c643cb8491011a11342288cf119d10dd686c800304d616e434442798cae01c429f81d9000601c432b8375011a114401790af04f10dd60ec800304d601c41ba827505a231041cb8843a1b21b3213ac6570cb209d23cbc00324bd1c66001826b00e2327c65387192379056e331815a8ef3343c3bbc35718f11c4668886eb86ae31ea366cc890d530d5c690468999fe19c61ab8c688c4f06bc6448c7b0a6316e46344375800609e665386631945076600180710cae196416b83750afe0b5c00180710cae196413c81d90afe000c22284210a620b5c2f5800300e201ac3488ce9210a326c18b831102f914c616b85eb03b201c45bc806d210a0582222c6570cba0224043808d17de11dc4378c9c88870b2c67f41d985ae000c03886570cb207641bac275192907662bf82d7000601c432b865903b209e664f8275811244140c08021021209d406a41d9800601c432b86590842076434882791935076632b857f06ea2de483b842105ae17ac30381d9058e020c001807100be43ec00f912101821a643d787371b6e181c2f8857f06ea1734001826b087241846e9854721710dd607080e5198d076600180710cae19640ec9213192209e6044910503020424674827581de0672039c00300e2195c32c8c951a4e022403941d985ae01c45bc85ef0bd601b42c590f91a7901ce8a78180803f06bc0d98c8321b2328a001c003132a0574001c00301c6038465a837500e2007c00180e301b203940ec827501c2035c32b8279180a32f404390fd1ada16e445380d500e6264c17d83030602279c5b58ad507721c443898797205110f66838cbd0cae18dc31785a91ad616045b242798cae01c400180d70cb2007c1ba8373108a210c06a807304f2259a1bac00301c6038465a800301b2038465542798602058213ac6570c6e18bc32c8d531ae237246098373151216e42ed8db1150e41dc37585a883b307642bf800301c6007c0b48d4483b3000c07280d901c6007c32b86591aa635c4609837303b201cc628896680e701cc00141d99ae20d3c68a400383b2265400180710cae09d48d789b884eb007c0ec8169877a05861cc919482b7195c88a4103997a0f0466983b5232902f68a68d6280fb2fdc2be8670800707644ca82790206076400f808100e2017c32b81610006484c61980c10d361ec435886d90e5201f40ad80bd02d235c465e8d6b20ee35b445185b9088a110c007801108a6059c13b8183051e0a4c60280f1016105a661981610102195c32c8373108a05ac0b48375001a03fc0c18275051e0a4c148843d0cc62e7a05ec15b00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac04086570cb20f041a78cff1a0632bc1b983b501ce20f45328a5d0876141c0608d190d3214ec3d785411b0905a634f80c082b7197432c82b50332056c1b981690526141c666871518310a4e32b865914ba26dc1da829317e505a632b8659196a30046ad81870a0e24320adc6571a462ff46588d39030e0ed4283891a817b3464283816880e7156c32b8d23196234e469a83b50a0e151c568401f8cb201cc06580d3018e067c00f8c95193a323c04280630596498c92f8ca72422058c144828d091232345f7828f0036010405e85b101b6322a05ec0031756114c22a8c9f20a20c2c254401f80e6034c06580030cb2007c5e180bd1a4e1aac14640bd803e104465e80731a0e35b40ad85b9017a47722becd711ada19746028477033211540c38922817b000c5e180c7037a02f41a1444d803601ea208c01f218e01ca00fc01f1a221bac226801f1b721044039401f889a056c03980d3019618dc3178659003e189c14680310afa104a313c01f089a189a31cc5b9244d189e32c868906e61b342dc8399077e29922bec6a70b424132298c5070cc615f2226c073243a36dc039921d0a6211342eec357190d0d5632e865908ee066434483730bba0d5c68a8caf06aa2fea2eec65918be31fc1aa8bea8b770d5c67f453180e614c428383bf02c114c60de925686ab061c22a890a82bb156c00186570cb241545ed8bd3175e151c541415b80e6056c6b6835502b910f61a98d0686ab341c5bc8cbd1ad6160431786370b52195c09e90931972141c21e85b91a4e363c0b18187033224c20adc07316f210d40ad807316f218bc31b85a922b6020406980cb0cb2007c1aa826924220a24146828f03a214c46878c67195e36f466b83cb0202061c02080db0026189c049453180060d5c5d48531190d0d5631786370b52104c29883551a39007e03981bd077e007c0b0415b80e62de40ad84359a2236e43758411837a45220adc07316f2264431786370b52444c8ad8081033e195c32c815b0822023c0b186cd06aa36f468a8caf06e616e407485dd15110d561ab835506e631a2208c62f0c6e16a433986cc82b701cc5bc89912226456c04081bd0c7210d48ac9211077e05842838cf71b8233340b18c1908aa037c020916e80e701cc6478c950b761042039c65902b6022c168828d000601cc5e186ab9afa1a9e0798023003611121bac6370c5e0dd2039d0fb077e01ca33cc4b3208519ce226835718fe2fac1cd8a6c8ce303dc06a45bb8cb2056c04582d10b760a3231cc00317c6198c5ed4627a19a1a4a2ddc02d0046050a2d8d16d012d056e0ad85b10b7632522d8d0fb0359056e0ad850502b90d0e0018bc3080e01b432b834300f6012c0249165185624ca282c34f089b0d4463343558cb20d5c63c8c89072e0d52222c25b00f5104e0018bb706ae2ea21bac07b04b616821b8c3710a12113a0aed1dd1a0d056e209844524be0dd487d84070a0a03cc034815d0cae056c6b68cb9068632f445185b901aa442c2268933030e30120add0fb080e497c89485b102b60dcc87d80f300d2195c32c84890b72213454488510a0e059406a8ccd0f621a6c06080db089a30622d8c37321f6101c07980690cae19646698639108a0354885844d121a061c610457d8b62375a1bac62f0c6e16a428280f30cb20dd46b68d071ad632f445085810b72189a1bac6570afa36e433183748afb195c29f843586e615f42dc8663086915f631786370b52375c283857d0a6216c62ad85b11b91189e54d815f2216251a2eed21b02c916c632b865906e6198c541854719a515f63318dda8a63096c30885b08a0b000c32b865917862f3c5f183730b722a2487d9054888b15fc16b806900061974282826b193a2eac64f8c8b01e6035487d8087088a156c65184770872151c438450585ae104c5bc85ef21f6162c6e9857f21f6156c20382d700d2000c32c850520aa0d0c28380f306e636c4661884901a914162bf90fb0ab60b5c03480030cae27941b98bc31ae232e40798547113e0352228cd7101d232e2221c003175e03a45e944138826110a226c04901e601a4885807b05f645a2221c6570a7e4562209c57f1a6a0b5c0018bbb01e6324469880690cae32c487d80d50ab634e42838b8e82bb057416382c51a0d05762218d268207474464a40bd84b635f2039c1610172007e283834f1a31000e00f8995000501c63c486a6803f0574001c00300e2195c32c801f192a02240c0802f23e6000c00f866f192a195c32c808900e20604010802d00e611348e5826b010a02f468392131a4e07642dc8cbd05c209e408181db80be076c0604279890a1a446b541db80be1a643d78685223e01d205ec003003e19bc05e8103834632e205ec073003e35140018c950cae196404480710302042461e844d22361a143d78699057e021402f80c1090e26e200fc01f0cae41dc00180711a1600bc1e990af1932107464d401f803e02f490987970cae19640448071030200bc0ed810304f2366a1bac53f1b6509e6035840e8207007c05e92130f2e195c32c808900e2060401781db000609ac909806b020616e42078d2e820701ac6d68ddb0b22104a05ec1db003e01cc4c8827921b202f40d781a518bd02f6039801f03b6264413c90d90e22007c4c8807303b609e4001826b06ea114405e84890876040a228d1cd051e) (ReplayFast.packedGroup 6 0xdcc6ad8ccd076a176205fc01f001a0f040b281ab24260764894806b0cba0b8434881d10bd617c430280bf1a7a0dcc0ad904f0466092c0b082b304e60b1c0e080c1068632d406e8bf28687039c06d8c00858f121421d8c0c84e71964032883d226a35320e0c0f50cae021c057849d0a6d030606086990f5e1a3c0e08cb519ba30040c38041052a024a0e0d18f21a9056e32b865d0cb2012c0249165009e30ac23c890d122610e448540bf85c217ac2f880f50d2206ac1e0921303b244a4035815b011e021c06a81c102c2141c05f8ccd1b4a1ab41da80e700ca44b4147917a83a3007c0068b9c82cb484c0018bbf03a20b845ce85eb0c0a2f7a006c01f00d6000c31b862f05a609cc0068bc3049e0b1c0068d6d003e484c6938273197a16e40018bc301e6093c65c806b221215f2006c273003e0b4c03580030c6e18bc0068bcf049e0594163c40f058e18442cf822b003641420b2c00d00062f3c00f82730685003600f9213225200341398165049e01ac1aa840f01e6093c169839d0c220b1a207c0f300f60074207439d80d618dc317859f089a08aa1aac01f242644a4006827302ca0d0e32e82c70c2603cc12782d300d608bc149801b23c90b1e079824f05a60efc19141658356484c62582d300d6000c32b865917c62eec24485b906e62144544884d02ca1ec434d87170182110c33881bd17520b1c5e583430006484c5dd83730b7219645508a9d0b222f7a163c48900060f2c16383438c222f7a163c659109a000c32b8aa10bae103426f90590aaa2f5a139c01f05a617ac303815d043f03cc0d6c24f00d611348f2415d80062f7a006c01f242644a403580030cae06b40068bc31ada349c65c8d79049e03cc243850702ba32f462585b9114a0d0c6b58b990e521ec434d80c101b64424602415d9af2121c0018bc31972484c2bf86911ae211446b582730a8e0194060869f0f121d7429984e109b631c40a48d74801b007c909800d1b6634c41b992531b66330c32b86590afe156c6d88547150614bc53f400d803e484c00683bf02ba333469c8373076617620aec21f06e6198c2ec83b319a500360d6801f05a6484c89486570cb215fc0ae80f30d220d5420982c7049e0efc18d8323051e181c1ce800d01d232c466683730a0e2a3452e836b12cd0e7632b8659198e370469a850706e60ecc52e400d81821a6c3d886d90d62374c2838d3d06e6481c006816a858f0b1c1ce8d391a6a141c139441385a6121467243558ab619640328d2f1b4a367c66083730a8e211a0aec00317760dcc0ae4103811640ea00fc01f020501f656b836116dd007e03e8d07003e351415f80631ada020432b8cb90342039c1aa8cbd23ae030434c87af0d7a1ba421a83b704760be42f885f31ae2104c82c4435997206840408d4501ce341c03182bf23ae030434c87af0dd232f41e08d6d00062f0c32b8d790a0e15d407a8d7d20ba10d467081d3076e1a5417c85cf15a915d66bc8cbd1972351432b865d0c2e35c42ad85470be62d6a1aacd451972039c0d083c11a0e0afc0318081076e08ec2dd8d7906aa03042428d6b0ba6075c8d685748ba7039c031907321f50d5607382bf0d321ebc37482f90be20d542f582dd1a4d16ee04086570cb2121c28390d710ba297456a828f04e240ec693450985ba17ba21ac0031786019c119823500f6013467043558d3a1e8436886990f5e1af407381a10cae17c41aa85eb01a617721aac2bf00c617c417785e50af6455a0e5c65906e618e205ec509207901f603e81cb086a072c06980cb003e0f0403e8659017a06f42dd828906aa0a942ef828f02c2174c0d580810c4e0ed407391e308761a243538c6700c21a82353d1e300c61a862e8912c8d13348467e80630ce708d486b45bb878202e42dd85df8d1232ba2ddc3b523c60e5c35485b90b75176632b865914ba2994283827b8b72375a0e5c01f078201f42e981ab0102000c32b827b179e34446a78db91986018c1da80e724a636cc0e5808f0a76104c36187890d3e1bbc06091810bb208cc91941cb9a9e330c07380810cae303c0cc8187123e14ec2ef85410395177629d84138a8207321aac08b0cba196488b828884f743ec05e4221830e246c4848371123d0746001865917c62eec5d785b906e62e4a05cc65904424854913407d803e02e404582dd0cb20a340ef81d10046006c03e80c70bde17ac13d83550526097c03d435580062edc5d78ae92352018c1da907284f700c4011801b000618dc3178bbf0526103c2d2407d8cba022c16e865905120a340ef82b900460a3c134807d0ba606ac040835504f6000c5db8baf15d246a403183b521ad0d560018bbf04f703b406a40b9803e02e413d8003179e034c2f585ef018e033c1e08cc3082219cc6db427b8172034c2f585f10bde15ec06380cf003e174c0d580810cb20f0405e81bd02c20d542ee83730826012403d82330c4e09ec657918918ce0ed4919806114ca1bc421d90e284f70dcc0d5808100c6075c8ab86d50da21d7c3d086a10db609ec21d80c101ce1a261ab8c5e8ce7012414945dd837a1a221aac01f078202e406985eb017a06f432e8659056a0d543028d3d0c4e1774657871517f5189e88c8d02817b007c1a780bc852716ac03d40b9852602e222ac6570cb2297452d8db2882334c46a7865d0cb23022149c01f0ba6)) (q (ReplayFast.packedGroup 6 0x1a3e3d086fc879f1ebc1e746898f5e1c9a33ac7130e1519be38986fa8cdb1c4c373465b8e261aea31cc7690ecd189e3b487588c471da43a745e78ed21d122efc7690e6517663b487248ba71da435c45bb8f261e0a2bec7930ef515d63c987308a671e4c39145318f261dc226bc7c309ad148e3e1877c8a431e2437f451f8f121b0a26ac7b109a914763d886c88a371efc32d45078f7a196a282c7bb0cb513663cf862289af1e6431140138cea004a26ac66d002505f6070805f02f9134e03591e488ab022c841428581160a12228c0f5095502ce04380b2815f021c05743478ca20d1a114c06b0451112e046844a846301ac118422d80d608b2115c06b045508be035822e851b022c146428781160a1a144c08b05110a2e045828a871319641c4444d8c9e1352221c6570a3910f632b851e8877195c29044358cae146a0a1c069028502b604380ac8157021c05540b1810e02c220bc64f09b1105632784d28827193c26b43458ca20d121a4c65106910e3e32c838e871719641c543878cb20e1a0bdc08902f505e6044817882ff02240bf44118cae148a207c06d082901ee218807a84e7022c13943cd8ca241b21cec3d920c90e5e07a905c86eb01ac811437180062f6a1aac003179d0d0e0018bca84f7000c5e3427980062efa135c003177508860018ba883b3000c5e1418185c603520bed20f00e9058e3c986e282c3038c88d415b8b920aca060d13b0db102fe0188218817301b420b407b801a48a400682d5010a19641d690c121860e94065819f037606fc03d921102c644041398199051e0c3c00d85eb043602e41ba80bf030209aa05fc00d2182430c16a8659075a0e9403d9101061e17ac0658273003602140cf81bb037e48440b1828f01720dd410d80bf02b502e600180b9175102fe00682d50cb20eb41d2807b22020c3c2f5821b019609cc00d830702c6066490881bf0376430c860800320aa10e41aa837514d647a40af81d880f7003416a8659075a06ec1d286570c6e18bc03d80bf018208840b0831504b617ac5b585a102fa086a0b0c00d05aa19641d681bb06e20882060c07b068609aa05fc07b04d6003416a8659075a06fc32b8199017e03044998c2b072e052c2ac8a7c818309e400640bf8006415405f407b801a0b5432c83ad037e06ec1d290c321820884060804902c209ec92f85eb062a01ea0b0c00d05aa19641d681bb04420e9431b862f02c2003416a8659075a06ec11080c106e3012485d427b8a0e495c13d40c1801a0b5432c83ad05ca0304932925e8183003416a8659075a06ec11083a50c6e18bc1a180c102c30c5412d85eb02c10306006819906860b5432c83ad037608840df83a52182195c06085b921be15fc2f5855b061e0dc4486827111e10dc61b88396818303046584397999a061c60c43718cae279413889e30a5627621a1c00d05aa09e632c83ad037e06ec623850706a63462110c00317520d4c5db41d98a0e10e468c8cf7046e23820c0c657030207640af8cd11295076632c8cec83030f340bec5d716c9059e386872c82c3168410d815b8ba20f32060c65719fe2ff40c388e3046e34f482e8cd8817f000c5d7826b0cae06645d18187126502e60018bab175e41545d98ba3020201040c380db0126059c34787af0d5d003600690d9017e0214006815904d602e41a1815b046603043378cb91a8a01840d191e11a0e484c12581d91a4e33842dc8291197a09e489b40c182b608cc00680b90686056413583bd02c210ec0609213049607641a8808521b2317c6368221076a05f20adc00d068600340ad80670302031c03d43558cba414423b4181801a056c03380890cae19648828181021242cc0ce4343a1b2000c5e1835117510b1e03f80dd052e01040494221a1b2317c6368c63034a039c1da90d7051e0a448e68c6882fb484c032886518f21a441cb40b9801a0564110817d046643d412780b882fb0884909806b001a056432e83bf02fa09ac85e91e5056e02e400d80ef00f502e6110921300062f3c5dd80b90b722f8a13dc27b1a7109d60178019080109ce32c91fc844300340608159087a19ba0e5c0f30383019c03d4165821200ca0adc04b0112195c32c91c48183003486c8504803f013482f400d803e484c006827524bd02fe8fb8c7a8173000c5ef807385a616342f3400d803e484c03580030cba00340398bc31ada351469380b9197a16e405f80f5018201ec025804d00924594159918f185623d2060c0031786094c6be40bf80e635b400f92131a4e003405c8cbd0b7232e46a283c10cba185c6b885f3076e2bb205cc2e1173a1e6c2f54073801a0f0400f921300d6000c32e865900e62f3c6a78cc31a6210441da8373009203b45328455017236e42e885db14ce298c149861481730124909806b0cba0b845ce85eb0382413c12582b280e700341e0801f242601ac32e865902ca02fc03980f501820dcc0ad807b04960acc05c81cb19a633f414889b483a3077410a40c181ea0f04909806b1a4634fc65883b50182012403d82531a7903066588b950cae19640cc822117f901ce00f9213001a0f040b2807304a602fc06081cb1bb501ce00f800d0782059490980bf01820dcc0ad807300d601ec32b81ab818e14fa060c65d0c2e195c32c8d231a7e2e546588d35076a17cc5768ad706e2299a039c0730a62) (q (ReplayFast.packedGroup 6 0x2240ca4cdd86a23dba66cc64b065a330266bcefb06a63dc2669c3f320d51c560d0871499a32d9c5e94ccd83f20cfa663c7b3073640b43334cc387362f7a660c39b0e2532f60f7906a9973136465ac5e7098d32c63238caf8cfe1e948534cab89ee4292653c3ef098d329606680cb075a0efa63fc15f18fe146a64fc5c5193d1be629886f89947045c0cd4ca18a36196c0c84c9f811a021c24e8476993b10e42854c9b8962132264ac08d0112325264cc4390b851d1e3378746992b12d421d4c93806e01d2648c5250a1916162c28642991f141434085f4991b171c15a4c8b8a0a14c42b84c898b7616fa643c5650ae5316e292918698b3021c0448c5918b5320e25885292085316662c8ed503123a3a62dcc5b1e4d31fe33a91be98f7007c1e14c79804e005c328864f027531d6294850c98e3021c044819898db1a843e34c698d021412633c4b118c724c43dc4c5f96ce131a62dcecf03163a0262cc185030e39a2628c1891d2d312e16c81e30455311e02a80ae92ff261c1f6897e988b187427143a78cfe0e9a389c2710e2507ae0f481eb0c85310681084f10a4e1d4c3b1854c987b0774126822a987304046024c35825a0d22619c051185530be61785430a923d92617cfff0a8e3d8a615c0ef054602ba613c1b7070605e23e0c7c11c6208fc7c947c18476091c71347a38f821e8a612c3ef20d530862b28576983b303406a80890719306634087aa982716e42204c0fa412024a606c08b05b60352604c0fd02023972602c0611b0130060ea829524012ff606485ea97f7028415a40c1857a0bcc060920097ef17cc17c4bf3836a042c0a14bef836e0e0c484428587060a125f5c39104d20e1a5f1c6270f960c962e88664863b0c94064831c97bf09c42e88fb297b70f0c338855e97af0d447824bd3895e13a42644bc7895e2f1a5e7c7c50ac61db42b94bcb8a561a942a686390f952f1e27486a509921d043e34bc387d611625dfc12906892eee0988344976f04240bc4bb38ba2199a34cc6990ec52ebe2dd89d897570b6c1d54ba9896a1052465c55f0ab20f0c33883be912f225c4654ba38ae22e7e34e8780973b192c5cdcb67099d2e660f79074972f01641ff4405937211721fdc3fb003a10125cac2ed09322e4e28286810bf92e463c3866d20312e3e07880ae96f301545b5c46707a60ff25b3c5e70a0d2d962ba845a912f4294279889695d314a42a64ad7896a113254ec33107192a6e39f876d0ae2187426345138a5e144a546c73f098d2a2e25a8412950f0e541bd4a858cae1982541c331068d29fe054819c94fb0cc41a245c18f66148c2e04a6d8e82133a535d035053929762828a5b8b76170a36fc5230dbd2796328866093c713243d6c5e70f5a19524ecc5d10b8126e6291872e936f1d8c2a549b587ca10524cac17308852646294850e92cf14444a5c4b1128f1d54498c7410991243627b865492170c541e1490985b60ea2478c65b0a3504d609a841291c713dc26481170339238617f90ca915704dc1a348a582561132451c2ed0535228608d8190913f19b414e4871861e0f0a437c30f078121961be885da3321ad2428c7b3065646641be484da1461952424c5750ead211e1988386908b0c3c30b484386560df241ec1df050d1f0e04280830f5d1efe09b83488f7b1e9c3c047bb860e0ef224bc49708b51ede0e1818e8f63128c06a47af8aca170a288c4b10a211c7616d838323b10026031871d22ba43cc8af800904451ea60428489079d084600c82108f43448c8cb90f68f3f194410b479d9d921604760479b809202b23ccc1b5021605e23cbc5c908f11e4e18d83210c0e098a3c4c2d50e520c7a3bbc0f3009e1dda3c1c3b5034a05f23bec213042a0ccc1a244d180b213423bdc2d506410f761ee83db0c851de635087550a151dde12d81c08e030cb438047719e8616047a0476f8dee0cfa3b4c2d507551d9e0dd83aa8ebf005c0e0475d846607023acc3d10e9f162c05c474d81ee184425447458c1e198239dc1bf07451cce03481bb01a91cc62e382b68e5b0e8406a467185aa06fc33847298b8a1982393c10702851c9601c8074830306ec03481808e4715ec2074719809a070238bc3d508011c5601b818702f91c4e34183768e2300bc0a1470d86de0eb2385d1a5038d1bfe19583768dfb050483780128c17182c33046fb87a24192378c03107fd1bae0df818080e301c400946e78dba024a268c4d108011b8e0dd81428dc30b8c1d546dba0d215da36cc0ed03811b56078846d015d0f5e1e8840087ab0f5c1ea8642855f0abc33046d1a2e21992366c03702f91b2631c854a8d87037402082970d711aee2ef850683b701ac0ed40bf803a02fa35cc07f227d16c603f85b08d2b018c34a458780da161a35bc1a321c11ac616092328d5f02145cc46ad8cb241ea355d01f20350a4e0338292888b01b422246a980da19c221bc07f086d000e00190548d4f10ac838407580be01d22bbc6490aed025e03f809684ef020c13b416b810205aa049c07f012511060428440881b0194206422380c6088a0a0c061028110fe042843e812b01fc04a433f8c9a0cfa265c64b0995133e32584ce899b192c26644c98c961322263c64b098d15e632485788ae319242b845738c9215ca350c7a90f391a7e3d4874c8d3b1ea43b7469b8f6e1b8234cc7b70d6d) (ReplayFast.packedGroup 6 0x1ffc77284050c160982202c453016202bc024805300a2201c6238619080a104c32087e70711201e0c180851f02385c7708f751f0e08f47b18f4c880b021403f80830ffe3b942d588970ad6201c20285c28e6b05cc21e4193a0322d943fa86e510e6114c77480f12246112c018801d07a60f7c22188d1117202cc0c98413203221cc22980b304321cd2774c87308a638bc75bc0af1d070074225487f82e6204e221864107191cd643980830e6a201c7bf8f7d0ab63d2c2a388af07e621fa403c80707d6220a403c1f9100d1ffe0fb81f310251cd6040808500fe020c22e8f350e5e1cd40b991990cda388c3ff4e2f91a21b96439808500fe020c3724e238102020c42148b98192227e14388178062112a3facb65203221cc042807f01061fd4372c8170dca22e23fad01916ca193403f80831d061fd471181ef0a36227c7b84e23810602147bd807f1d6219344398fff08a638bc05980511c4538be042808301023ce403f8eb10326388e19e8ee88feb3a0c80c8b6520da19347ff808500fe11543fa80c9050e0a2400d803103be1dc430680ef1d8d1dc6040808500fe1dc47428ea110070e0c401477190e6114c040808501da02cc3f38f331e5e38bc77282610b5617fc44b80b90ee11f9e0c983830fcd1fd680c864d16ca3ffc22a8e8320da021403f87f51e763adc1098e231d8d3cee03f80850c1a3b1a75bc07f010a3a840408e850372383c75b82351dca388c1308067181a200a749c2dd01a9200e042807f1d763adc74983c1076a41544014e2380fe02142d585ff112e176c76447f588aa21cc22980b1015e006c024805300a20a1c16d82d10fcf060c042807f0106388c7178f3b0fea1f9c77290289e771934042808304c23cde2d5906f112d3b963fa81f90fcd38be7178e17047a3e02717c235047238ba711cf751f323b947c88f531c46090c7b14e83a0322d9432688731ffe114c040807f0106112c8918031003a0f4c1f083d90a323a0c73f8f351e6e2e3c20c8f3aa0df15ac52e4e83810201fc22a828b050e032416d82dd015e0e247458e831cfa18d42c085a9112d41b632688731ffe114c2e54fff8b8e3ffc45e4f7190e6021403f88d11ee2204a468c873010a01fc2e38f711179205e46885c7102d417e1c88668900f0fcc4034b65a03221cc326808500fe14145b2849510e5416627e8556a0ab07e443047ff80fe020c425904d0ffd413e3268504a09b07e414e46bb8d761172372c1f9053a3dbc372503b82e63c9a81ac64d21dd21d65b2850490e721d432688730b8a22f445c90ef010a020c4ec502f8f8607e444f8786a0530a7436f87c2a03707dc2b94875a036193443a85c91ffe205a811c2e5078521d63268fff10e9406e326807f010607e45355019905a20c43248fffa1de1f0a7b8c7c30f0a3dbe2ef83ed08b934762b28d1c9ecb18fc2d24f6380721e0a7a1c33107113ca6124920298a31c9c0ab487987e6308241dc83b118a1f9443c811b07e630fa0c2c18518a23ca2705c0f70ab936de2108e0a8e3703cc19146a78e3639443538e548e3736dc38d4c0f82362f1a28bc037181d044e08985168f3703b43cd48eb91d623cc1f988ec9e83077c10a4f27896a110a792c1b9176d3c1681786649df70e341d6445583c61152607c0d9181e01d2474c0e100e9237628c853a91b7236c46e88e903ee23ca46ec1f303ea240a46dc8db11ca07e446e4ecf83ba08c2136c055015504060408101035209b243dcecf10fa13c443d4ecf89ee13b44494ea9865240f26a2c5811a893a5e25884c69b3f074c6cf47b58f6a154a747c51902f53a1e32784fe9c63068c0738c049c1f01fc0428ea8830b062c0c28e869c1b13840a04e0b9fea109c80540958316025226ac08303ae135204ac0db012937f67058e0f083238326edc07f057e03743514891883237f2110c525019e01a403380250042195c1108d0b215e138400188908e171c2c03a4dd7852e025a33ec67d0935374e13890269b93175c6e2c3990ccd37067fa8429201936f620e8423200136e66ce84271b0536de2118421202536ce0eb86949b630b148ba4dad852e43526d4ce490836390a6d2c5c70cc1367e11a8d4e9b37068c0e64d97804a00546c7c64f080101ee03d83549b131c2c926471ba01610ac80646318e364574837915f000e05022d3c60d0b69168e2d386310b4536160d18f249b0318842714d7d8b9202a423d48c9804a232261cc1a9187135e60fc85789193171422548998ac6427c2b8876d0e95222e0128015080201b40358069111622ec464889907de102c78d83531f3d35d625784c69ae319a436487ca9adb0a8418d4d63861e08526afcd15136d356e3a487609aaf1e7c15b4d53803608a26a7c2bf0d29353631e864103d935260e98d45859a088a69fc0c90bdd145e28b90ac83cf079c1144d3d818a030c1e98059006534e632890329a6b127c2ad4d31821242b2697c06900ce053a695c6590cc1349e25b83fe9a470fbc690c5650ae134761f685709a3314a468c861d0b7a43b43324d198a522f8c67f4d1589ea0fbc54d44c38c3a130c2bb4d118332065c02880ae9a1f177c3b94d078122340e282857508bd2e8e2e88565174616f267fc5290a1533f62e480a9056933ee27e8ad699ef0154059478f8d3a1e3a678c0370b6133b62b2918299cb13e48524ce1810e)))) (q (q (ReplayFast.packedGroup 6 0x19ce28287b30b7646641be8817142906ce23384470cae09a40468453051e05dc1c182810cc206cc443803301ae00d433980f701ea1284364c2b90fce082c2da8ccf1af6374460d8d5d17ba37640d382c100be123c2d8467388f6016c15c8311061216d4165452d9822305c2a38bf08597333c6e885471b8506ce2188453002a04ec339849108c21b24296806d00d6019c02e8a710086046c1ae87e08087313c61d8c3f1862310c5d281b300860b2c24580d90b6129c6035806918062fa41ab8bf88d9320944158811105e209c2b285c30a561b243c246739b2e11ea296c35d111912066278c49187630c45d2848101be06cc1658cf088cf111c04782a50546119c23280a7014214b4339490f97ee1934538864d103e243a5fbca4311722912339c08d02b2195c1348431051e19843228803110e2d943398a7190a229c2339c1591006191413486730236243e428890e8ce72a1c5fb80d305760b7416c8bb718ae30c46168c4f189230ec61b8c29091e018c0d980eb0ce52fde543828d01aa00b40f1819f027630c46148c2d189e312461d8c3700c60b2c07484810ce70ed43394b65948622bc522488784fe05d406a480390521f5c40f887c8a5b0a8c04786570a5a221c40148d1a3f6199a401c2690862200c46e48658c9a1ecc428852313b229e2401c64d0f320234543815904d210c433083bd10ca152428d88d110a2196c3db8a588a93185c30d82dd0bde163427f87ff0a87200c2a185491995219653b8929157a0cac43287b6950f0b6c61381b70042035248ac64d11df214453b48dd945228ac45cc649115d221e134808d086205dc14080330ee3221c412864d115e2202296c64b011e056413484310a5a1dc40bb88b891a321443d989150a4627623b8c13b0ee122e640f885112262444457c56514b9227e1b38944912f0d9c4a64873923e299408d832b10ca06423b8c6570ee2198240fc64b023632823ffcc7d1a260d5c6b747e785ba17aa3b8c79d09fe200c6dd452d8546195c13484310a5a00b40bb828d05ba1dc23cec4e70f3a150c2a48c2f098a3b7a3cec7e71ff615147b0437d8b86187c2b2837d14011dc632586170f3914b6151852d0ee21ffa40bca871405204627b84e9146d201e4108361106d1ffe30b864b04d210c43cec79d109a1ffa401ccc90a8e372a3cec64b09ee1ffa3b8c2a305ba023433085eb0bde186c2c6879d09ea1dc406a81b509fe345c1a98c808f3b32ec2a38d8c8a5b14b4613879c8fff295c52a87f5a1de27623dec6550aca1ef42e147e7898a3bc42a28eda8f3b19846b78dbf0cc6371a296c2a305ba309c147852c8ee30fbc415452d8cc20f046628d6f1aa236fc1da81a501ce0b042f5881f0be214b4896470b81c21c2a397c1bd02851ae606e86b88dcb197c6ab46e181d62fda36cc0e711dd1ac62488db68d5f01046eb460380c6376a26ac06309a918066de8dc08a27174468c44458966144a21bc0e70d61101624286ae86e306e446e434383723a3a04ac03f01290a4e1cc8668851306fc370428581e61112130c0d9086d088632b865902fe00bc87f90f7036e00320e3c0cf00ce01b41a18657044214fc1b841138372044a081c0490db102ee02d83fe816322e475b400196ca4064372906d0fea000405881c700fe0214762901916ca1b9432f865d0176040c3058ec6817701fc04180851d62171c22a80c9050e0a2400d81df1d4202ec18b8770838f171c040807f010a3a140418eb11d8a00c4143828505ba3aec3318ec8820701fc0428ec3038e3b042e380831d6240640818ea10426077c130828705ba0b4430c410380da01fc04180851d62171c0408e850176040c76482610c3244940db86631d7509862d580b8838f01fc04180851d62171c22a9019038e3a840ef8219009a10846f441c7880e383c2e3808500fe02ec081879d112e16ac2d141038b8e020403f80851d0a020c75886031006040a058d01916ca21cc2298e2f0162172a0c9d123089612d41e98412816340645b28e2f000221cc229865f0cba01fc04180b11172112c1e983d91d5a3abc0c9860b1d69064e03f808308323aca05ad123089600c41ef8995051502c680c88730c9a021403f80b1016a124443a40b580024064439845300fe020c759844b07a60f6475684191d5d02c680c8b651c5e1b9443984530cbe1974042807f0106115474180b509221804305845b08961cbc1ec80b0816b40645b28e2f08aa1b944398453016a071c16e844b07b2064a0e3c87308a6227a0c9c1c7010a020c30685a30325071e04280830c320a4c0c9c897206a026205ad01910e6114c40b901916ca38bc00086e510e6114c03f828704320b74168844b0c320f6405a80bb1d463a7c2108de081771ffc77240b58c9a02140418f368163168c2918897013315ac2e14001a0322d943fa86e510e6114c0c988d10b960004078855b01da03bc06486e511a221cc229808500fe020c0588099016a3ef47dd8f570a8e204481788ae816b03243728455050e0a2401881df0ee102c6042808319ee02cc00d82871f6a38a42138fba80031b94468887308a6172c439865f0cba114c0578053009202c40c1864d016a000405d808500fe020c1308fbd1ef638a43ff8f5700ea1a2c28f81c70a8e21d2130c453015e01440298049003602c422a828705160b6c16e82d1100e) (q (ReplayFast.packedGroup 6 0x1a6458c892916422cdc0e18529132213ec2a88761a11a1d8234cc7ff036613d434c88968fff247c56e8ae1157a2b5408d852907de3bba3eec7ff0c35153e3a890f702b20f4c382865904d210c42a7896b1d0a1f746e0860b188223fc48089030a52400c1f788fa9b833a1427f8c411202240c47d84f507de362a620c8af1476290c5288c41146525ae15c828112d6186a620c1c318812d961b5895c92d700bc0bd81b5003a04ec10b87ff84b205323eec96b1411153e3a890f707a610c45158a3d120a285452285110ea61d8c2a74751893a1e822a7c1c308f612442a74467806a43dc017817b036a0e0c00e813b07a61c1432c843108ca1f742ad87ff08cd1ad632688af14da1ad458f89270ea22c5a35ac6b51142227a35ac6b5211a14441b38b6294db2b6c48e8ab914da2b4a3ffc55b04d2185c30d86610a1216343ff84ff0a8626623a8c7b70ea22642550c91f15ba2af456a8a6d9322296e3a888a088cf185c30d86610a1216343ff84ff0a86119c590496b941a284428888518aca296c3ab47dd84d2185c30d855b0cc2191428484ff0b1a1ffc2a18b648e0b09fc046830f21ee00941e987050fba1964330847b0c5a128439683888fbb196404680a101aa19841d0862d07111c161c183c0806b111c01a80a91d863b1413e819902b205c40b786830d92017602e864d04d210c442887dc80bb023477080a90e0a0b44892828d093e0172382c0a904d20ae40ef8eb70416016c4b58d7d09221c12364c08d088e02a4762819902e23b0c3648ec7057125ae32688508e0b19345508a651b8225aa364c68301523b140cc816f04fa3b84761912501ee29fc23d81170d920f94326815904d210c43ee8eb1175e3acc38288428fbb193445787f5152d1b261f2815904d21f7462886c91dca210a382c4f714da1c12772c7050e82245427b84ce98a30d9c53246838152066413e8ec31d8a056413486831d0a314202ec01b00b93146134843111dd205e62881548d0728ac50a864b0d06205a763c1df051a3adc0648ec684fb3b14223808d04f91f7632687dc84fb3b840548a7f04fa0662769cee105b63b4c0db81989dc3008c068828c9d8f016c2558d7c84fb05c40b78ed304fa0b447638eb69da70a3406a81df061a0ae2763c05705713b0e761808d088e3b14054817102de3b1c1468eb705a20ae402b8a7e9d932e7c2e14ec78046077c47082b89d8b05cc761d04908851f663ec80989d5b3ab45964ec18ba23c12477c8af11de170275dc3ef20f900d601a8eb49d6f0a3406880329d6b110c3158a8495c7193457183671d6722bc3fa8b869d6322bc3fa8b2a9d5f22bc3fa8b4c9d5b0d9c55c4ea38c9a3a8608d8c629d3f0d645724e8f86ce247a6dfc35915dd24ee49d8db71b7e0d8448e4dbf82362f1c1b38ac69b6f25146078b4e98af315c55e8361166d315e0d98c4f18ae0d8448f4c5782362f1c1b38aca989f25346078b52987728d4489c4ed0ca923be2e88a4e919f27642e888c78b761f24333486580ce0532415c36114a100d61a680348ce7376c55e434d869a19cc6178be90cae10c413481591c5202346168a870fce20ac330482f929e046c59c482b8c9a20bc4578db71056046c432482f8c9a244c415811b11dd20ae6278c3b0cc6315a339c34d0cae09a404684310cc238a43f3882b002a1dc45f486728fb31a843c0467380d618a4312806d0b5219346df87d9119e231c08d85d718ad0d360ac826908620d3441786729d0b191c3258a2e9c5f175c333467391ba192c3394e29893a156a417c08d069a30b454383be869b195c134808d08620e0c330834d105734d4443434d8c8a01a4415882f104a159441385c3095e1e04350834d069631ba70bc4a10622383e23d805b05712ebe4578505175e2dca618c36716e906ce5bd804386ce2b7201ac1b3006a0564134843100862fda4ccc7d712772dd4401c36715b51f5e32688ae8087010c364c64d10a22a42240c35d16f5119e49c8b71168a046c1f784eb1dd90176200847a808719344578851151d00d60d9865704d210c43308645006a2c7c4578b20806b0a041c181770366119c223808d08a60a3c24084610086221c01980d701ee03d425080350d91010e0ac801500ba019c035806d10521f5c4018be90236010a240c6290c4a0a041c181770366119c223808d0862114c147847b07ca383c44380331a7a016c02782b906220c2418687e70b6a385c4cc8481189641942cf44818902046c49b8ba3127512065f28c3100c612024ccc99906ca2b7270bca43148a2e8c5234e0f82b2005402e806700d620a43eb880317d2046c2404de983861ed26f0c3671659376e1b38b3686fb146c28286750b760df24c3c98706d22cb26ebc699113d2b8e45787f515c537061778b929b7f22bc2828baf117536f61f78c209b6f2144488491390a2244a3eec85115451f663ec88af0fb91f860e1818c8367119c0d98c2f1a321f826cbc35d1659355e2778b0e9a3330b46178be90f3212ac27f8d190572077c14682dd0c2a0e5c0a74d19861607040a7469982361a6267bc35d15c933c61b0890699970b7430a46998386154c34c818c9943078c16c828c988f046c0e18ed307623b52617c01b00320a340698178985b0324063828d005a05e25f4c109027529c60e18af0942f285c1b08a568fc3119c23d84470801) (ReplayFast.packedGroup 6 0x2d7c4998b5909ee19543d287090eda18742b9901b03de264c18382b8928724e45b68b370c9a02a421887b3211a250a509c4b1151a1d543a084f514252a262578ac294ef00d43ec81b29427132408b8a7e94230d84509493984d210c43ec8939142229dc3bf89870f1a28a449f8a2c94ef170c2b289d9149d284651d8a3f140327643c5c93f0a461e2a4c3c0a908621e1431389438a2205640cc493f8ba22e8c2fa83e5092235f249cc0a9086228f45158a550332056428887550f4e30ea499c08d0f7734d43dd492b945e24561b08a0892230d8450848e586c2283a3ecc27f0fb1238e1f28d2090a329444288a489087159427b8f348fb302a404690f7004a0f4c6be84a10f7703540b681988e131e9439f88e2888b12c454687550e82238a0d9c035036609a42188a0101321114384864d115e1fd459589431d662a5a384c64d04d210c445787f516c111160d98a01086211143848929096219343d9908d0a1614bc495470984d210c4384864d14ee3b6c54a470982be210c38486270a222452222c035036628041348a8912662c6408d8b5f065619343dc87b3210e466419f86ff03ee0e441ca89930f762b5204cc64d1406328483b82690862111445789390fb229cc493815f10861c1c2dd8099164e168c2d589868fb3111421882690c9a22bc49c8a03194241dc2588a9112220cac3ec893f0b4616ac472836912891f662b587d8952310c4134864d115e046c7598a0308622a644a38a8f093a21141b38a6092732d8c1b3887115a5111613484311d3224e453b892902be210c3848627088a2c3a49cce99140609a42188a91129a24e44228e8e9273127434c8938952310c408d8eb315462a546288845093a118487b8a91005e007429483ef02763bba759c15f0a2242444214eaf8bce1dca74ccb6d06ce21c456a4a0385ba2eba500c1b3006a0df6134843111ba192c3d9908d140622bc1be8a011476057c4814a03940628f4482815f0a212ebe146803121ed2cf61b38ad48aa7175c85b41b3836600d4218855295c72b8c59e864d0fe92cf674288ee95c72b8c7428ee88aa709a43de86590cc219145d78553167a19143fa4b3d84d23acc75882691dda046c4578b3d16c212c44f14b3d89da3aba2a9c553166e3cac42645539d322cf44a08f330aa61952799c4ed12552cf608d8b3d09621ee43a084c91e57139c2ac4b3d909a13b459e4e9996da12c43d9908d0a1614bc5a94baf91de2954515894b909a24be2768a348f7b3a643268f2b1d6219345d7894b12623ccc27b85130f7a24ba799c513126924c6326811b1d6629743dc84f70c3a24c24a5ceed0c9a046c75988af09ee252c5b04f2b8c9a3cac5908b37109a13c45874f2b8c9a3cac5bd884d09da2d12795c64d1e563cbe27b884c9e573b5c5b64947951a12c427b89469d333cac74c8f2f148629243de84ed14613cbe7978f3309ee1ef42898a3a9e6b170c3c087a70ca93cce2898a409e5f28fc527885190a22a32795ca55147a291434c8a2a9de31934457889f12393bb632688af12853ba64578a4e9dcb05641c44ee18ac6322a76fc4f51297252c5464edb87de046c2588b6796ce133276cc64b1daf40fc5464ec9864e0e22763c77f1d6f1e342fa4e99944a28b42898a269baf12c47544cf1860e0f0a623cb350bae2cba618c35906b625ea607c3a1077d2cc62e885db16612b761b2899c951b12c467f4699896233fc27b869892d7131c27184190a95259e2588511211e131a480c5651d9215c2415c935181e2d022a9c3ef15361e92233c05b080106ce01a84670aa606ca3ffc82b16f5154e87b83d3054602341858311005e007409d827f0cb211ec3a2862d03820e24399814c836700d423381b3054a1d4487b801d0502085c017813b07a61c1413484310aa619343ff8967115e30c421882690c9a22bc87b802f003a04ec4808927162e070c2948e991e56062476f4901886209a432688af12020e4449d496784d2311a3ffc3590ffd20ae2948b6c8aa71d443828553086209a43828e8515ba3a1421882691055154e5158a3d120a28545228a4d14aa12c40e184f70aa6185c30d85ab0a11154e24885530ec60fbc54641b3886200d483b870521ee0f4c017801d02760ae4232855b04d2310432681b3188e22bc618896b1bc106ce8ef81b31bb6259c1b0894c988309a47428dd715ba3a1467882691881375e5158a3d120a2854522879d1b8314a467bc1c32139311e32688af19ed20ae457882a95bb22bc508496b913e259e08d81c31db23b5c20c8eda926f0d941b389a09203311c44f4467806a43dc017801d027605ec06381b508ce0a8c1858751038213fc0a747dd86ce2af235cc36312f11a6684586548aa31ae455e454f8d3a348a233c03521ee00bc0bd81b507060e140ac8705050219641478467008b0ae42a785510c9a1d4487b802f003a04ec1348431042e011445787dd0922378434c8b5716ea24dc28884b109f2046c4a3469989ea375a022c2330c9a1d4487b802f003a04ec1e983e107be09a421887dd008a189430589990d321ae64578ab88d3313d434c891b123a14a41f790028d33193408d88af12ce2b4a022c64309fe1aac6648c151b1631346b98d55008a062c16086b88aa3153c15c90f7005e05ec0da81590e0a0a043a890f7005e007409d83d30862085c3ee84910ffe))) (q (ReplayFast.packedGroup 6 0x19343ef8ac7123a20062578ea08fbf1f7c08d889e8fbf19341b38b4f0fb712bc63146b58d6a2b841b38b848d6b19341348ef102361ad45638cd115b51ad6134836707321ad23eac3f31ae91f46218852d04d223743e886828fa723e448183f312011f4632587cf149a28d4510892f095e0fcc62f47cf8c9622bc3e6c67f14661e94489479d83861dc6295909c8d930f6422546b58d6a2cb445c86728d6b1ad46278b7a8d6b19344578db716e91a0e52888b914a915260b984430c5634aa296c03510fe010a1c2c36513350df61af8962808738a402140a7909a2b02021c0350086078421880a706fa19343398385162a2c7c5858565065212cc81e43858c9a0e141cc86b4870b2ad434185290722141c1c5862702b2143a1beca251412289c51785290732461a053c0350ee2010c87b83d3014e11ec047801d00620784218864b06fa0e1429686c9072206dc1c683270a921e74258893b0f7b159481e479d86ce2d72053c01d0062119405382b506161b92296c47b011e14b436483910c96141c3138a8d06c220aa364c38b02b21b22296c52d02b20e2c1c8864b0a0e1ecc313902d151a1a9456146c98c9614b440f85070c4e14441b08934870b00d402181e1070a0e4462b438583c243dc1e98431070e0e2c3168159014e11ec047835915410df6021877121ee00bc00e813b07a600d40f087bd072206dc1c6862d014e0df45248a390d9228c21bec79d06fa192c1b083848f7b192c87b83d303c210c41c3838b0c5a0564053847b011e1ef45078a3914620e6456a47bd8c96146c283865b0c4e144447f87b714191dc601a87710f770e343168d2a8ee3010c54a46c98a5e461a35ac64d0d060d9c1a68b1c8d070d3455a454995a22b54562452d8c9614b41858217056e023c283881f0c4e144448d452d85660ad40f7808f19da29b21c2c9071b8229021bec64b141a0d36294917283c3196418782b3056a0abc87b862d005e0e341c381b702f5029e32c80a6808700d440981e1008509f600a8023056a0adc185821683c300545f4805c814f11943a282b480bb01a44324043811a00d4409817502ee111c470804300ba0acc15a81e108ca0e1c17186168133213450c405d91c200cc05382b4808b16ac10b404391c22fec06a403580ba01144db803500ba010c022403580ba01140548035010201fc04c8a03127224fc3dd8909215a3a0474586631d11026602e87d90089017602280a9006a02042238ec31d8a09f434186c9033205c40b7805c808b01141a680350a5a09a421880990a920df204cc34d006a011429682690862026435a434d869a00d4040804500fe0e1423286570cc234645f6452d810201fc41887df1112213c450885d1c450e161a6803504d210c41c2852d11de152632688af0fea22f2296c08100fe20c43ef881f11110e162188269006a0204022807f121e02341c28eb5086209a4040807f121e02346168c2f17d22a1c2a486b50a5a193445788828a5b192c45787db10c214b442546b5917220b22a4c08100fe20c43ef888910e6213c296c1c302360e5476a43858cae1984187862b088630b43cc8a870a91011601a8269011a10c413f8045069a20041c28465093a127c06a85eb0d6a2b8c29646b58cb201fc33083a1182e1dc4601452d810201fc45488310fbe222452d8510870b156c022434d869a3ad2022c659006a020403f86b508ca01145f68660808b14b435a838521ee00bc0bd84650cb200d403f8705008a1d143088c1a8d6b1f342968035010201fc134843121ee00bc00e83d302761ad4620438584d210c43de4045836a0e0c1c282810cb200d4040828f00891ad635a88b111521f7c44488d30236251a3e6c52d086209a438287bc8a5b3ad41c18177088e0a0401a807f04d20234218852d08ca34ac60b8c030f9a00cc4438e170fce1dc63318c1e8a5b3ad40bb84470502196401a8269011a10c43b887cd0066029c330807f0a5a22c44cc8bf68f9b1f4c45c87d48ee33ad40bb8447050200d4134808d08622c6c3b88033110e029c1868e0e8ee31f543e787d10ee224c43e64b1b9d6a0e0c4374b1988c2105425b84b521ed2c5e3278d2a962314bc2854ad58a5e45ca0b2c08d082a11341e98164952b24fc0bd4a918a562cea09ac3f90269280615183ba936b139c4da48ef91de22e43238a509327191c3248a50900f201c1ac878b86ba21aa0d9c6470c9a20da01ac035036602a43c58992936f02a44c9c939127e261e856819892870b44146493f805e43da49cc0d3175d24ce3258f2f16b10ea60db83a8921b1d4c4db48a786ce0da44b94843888a283a3eec01d042d1eee054808d061e3b4c1e0478b836600d453b80428e130d9c56940438e12010c13f80a9100209a421889330f7609a43ee88430a2627643c58b1e908709a45958b230f5e1e14313902116211f7658d8a01162d1eee0548801126602a421887bb130e1ebc4ec844516e51eee3dd89d90f021dfc3d3878d127e24345ab47bb96c2210c5ad4709808624e4326826908623ac4021826908621c244c385c30aca27645c3470988622d8c5008b6e808724e44a187090fba24e44a1870904fe02a4400808d0862229c22287bb0085229e4a18939167a1c2613f80a9100224cc3848b35163241fc59047098e1202a4218819902b214443aa87a709f21952384c0a9114e) (q (ReplayFast.packedGroup 6 0x12445e9855b16e11ad621886b50fbe19cc02285c70b8a15f441587cd06ba2512415c7df0f9a1ad402285c50122207c0ac844307be112a3efc7cd0d6a01142e2888910611f4608d884518411b9e41587728bc30fcc32590f10a0a22bc2f085310aea21e422e845903f6300406f86e68d6b1f4435a80450b8e17143e6835d13911f4602285c70f9a0d744fb47cd808a171c2e2857d08621f443e686730b8a339451147cd943e240c048864b0f991f4602285c7136601142e389af0aca171c4d785c5134e0fcc4d584ed109d160e29586648afb02d443f40b18f5615f42c14045816238a402247b589221ed2022c0450fbe2374326891b1246249c3e88b36924f249c497c4f3161d249e326888709f62c7a491c64d1246213459b49238c9a1f44326884c923f0c541de491b93ae248c42648dd8862011405887df123602344128a2b145228247428d2b11ba18ac31690f104d2110c1c385cd02ea0e7c842909501a9246e48f891a9247275c27d89cc923f376c48f864d06ce1f4248fc36713ad246e5138a2f1d0a32ba311c6390c46179c48d491d8a5645ca48dc4af0a5625aa487c64b18bd1f7e48787df008a246c2a4894c9237152448d8907111223da48dc5491289245e32585050a6236f23efc0450fbe245c08d864b19ca2e1445889fa92330c5430b49178fbe192c487854f06b63a7c48ac90b1339244e0fc8dbc921f0d743ef4901a10a0f0a3efc7df0b822402484c49d0aad24066728a5091ff19041c748fd862e0c0c06a48ed89ce21323e7c45d1a1e15da2b0c5311a4102c6058887f008a15843e788fb11da249c49488f38c9a221a477c56503f215ca3e7c0450ac21f3c4e98af5012228ac2188b290c9a23ae7b785068f9f158402287ce917b014c05947cf8f9e28bc326886193ae1f464438b2c8f9f0d7432388608ac302c443f80450ac21f443e78045016221fc2b087d106ba1f4421888bd11de19cc4a248bd8c9623cc47588828fa31f44482467387e6192c28387b9115e177c34e845d052a21e22b0c0450ac219cc35dc11b0c9610c447a86bb117923e625784c891eb192c4e389f307e6141c2f384cd095e277a45ec8bd160119ce32584310ce51aee04887cc8ac3158402286ba912f0d6c48589508d77192c21885070bbe0d7444b88ef01221aea477c64b110e2c0a44bc9c90d6a27da444c64b110f07e4676456b8ad6176c2de48838aca322a2b0c561008a192c21885070bbe294451189b307e6024422e47cd8a0e177c35dc3eb08b91ad61f985650c96322a2b0c5610b83192c2a7c54f0f71158632587cc8163011405885610b821ad4494817303311ad613484310a9222e449345c18ac2011413486bb0c9a1ad4326845504d21b2421885c08d7710c4134856111b91ad64e98af511062ca22e0c8b915e6273c048906f0b82146c2838b270b9a19b42ef85a3053a11742d581f312fd1586022845504d21b2421886b50a921aec3e985490ac224944a2888911ed1aee2a486b5008a1aec3e9c9050f9f23d4491894103f2334a35dc43106ba09a4695862b088605cc3e946b5808a1aec74180b104d2060c09d86b50f9e225c3258886917b271c458c1f911530ca43b7489784d210c444b489f86520cfa44bc11b0c9622bc69589f7160602445f247cf886221cc3258431115e294235ac26908620d743e788728ac3192c2e08a5d115e17342b089030d6a05cc2d48633088522262b283f30f5e07e45cf8576910f27ec5838b85110707e40488a6a90e7192c33946bb805e112a339c9b1149a28841f980910d75154613e852d910e28ba13ec35d1229011613e852d0a92154402286730a5a152413e8551008a21cc441888786b22b02441c64d06ce2a9c28285311a3a2ae2439ce8510c3286c28285311a3a28a237cc6f9067d21163b987750cde179c400c873067d09f6296827d108a14b42a48551008a192c046843110ce2abc409817515c20fcc4708800908b192c21887df06ce2e1458383f310020c2c49b47df8c96252c52a427d8a5a15242a88045086209f43ef8921122e24742b283f3109e13b448c47df8c961f4428385050bbe14c41b38945124a0fcc3ef47d1920e218427688fc86d30da44ba427d8a5a1544046881302b205d43e8881f011e0ad413e88e08fa3192c21887d109f22132022c30f05660ad42258053006202b406480f1108a186c02285ee90e7188426647d18c96294451185070a0a0fcc2ef853108ba1f4461048619206218447c486581e202b2430c56510bb0fcc427c571109740e432a482b8bce133a3efc87908ba1f460f7808f056d19ce3398a2a8def0d8c4a945518aa21f7c3e886f70faf0d7459b46f78c9a09a421888ae8aa31f7c3e882690a9210c43eb855106ba25322a8c7df0a5a154418787d1086209a43eb884b07e6193408d86f70652141c19f85df1055212e1ae8b068fbf1f443ef835d17091f7e3e88d970aa21f44134852d1062193421887de90630d74581482b88ba07bc04782b89003141c2ef845d011e32f415c47df8b82141c2e685df108a12445e146b5949a41bc52545518fa2193413484310d6a15446f088b91bb51ad63e8864d04d214b42a484310d6a22e43ef84f9129a2c1c5a9811b07e612bc5b347df917219343ef8acb1002247a3efc8b90c9a225c08d8367160e0fcc5cd46b58fa2152421886b51e56) (ReplayFast.packedGroup 6 0x10e01a864f086212d481d844302b234ac2e385c502ca010c4c98907144606444d9404382ca00d425a864f1a56171c81d864d008623dc4a281f90aca1ee4194818c8087059401a80430232193c69585c7112d046601a816511e604620c7c7b9031b421c34e833f06d615da08cc64d0c9e34ac2e285c713ee2c0c0488b030862046427e8b75092621d20b2c0350c9e34ac2e28704823312d42ef409989fa232a021c0352076078425a844301320634326818f0086178432685c1086212d4221856b08a605641b7811911e627ba08cc64d0f72141c87888b90d3a174c16487b70fc2045c08c844d0826139c1f28de91842037c0fc8c010dba025a021c18f006a40ec0f084b5088602640c6864d0086249447b81f90f721a741f68c20808700d425a903b0886063c2b281e1013206342188043156211744e04043806a12d481d844302ca063c2b281e101320634218804313de2bfc22ec1f901220fb43e74043896a110c0ac8042831f00d481d81e1096a110c04c818d0c9a27dc0c7856b15ca40ec4a2864d096a110c0ac8b750a0e070c2e987e1022e11345a784e70ee1063e572894502b20594581836716e906360ac8431132626cc22e856b120e294450c899314921ee4283868303861a742e9818d031e045c14a841307ca308222ec907143205640b28a2314920d9e04885070ba61eda04cc03501320d9c3d341ed844a15bc0f6436786ce1f5c32384b508b91f5e658856b15b51e9e01a8705896a15342efc41515ae0f4c5cb454d8c8e23b20c8c5070122174c2ef81908133191c01a84b520760264481845d8aca1ee43d3869d0caa26d42b8409983c200d425a844308ba153404c856b141d026632384fb0131153632387b90f4e1a742a68705096a42ac47184148e0b290c2b5c49d20b1153632385070ba612d422181590ad5117632381590862059428385d30bbe153422e856b8fc2045c476844c88bb281c22e89a482cb112c0188025003a13f40b2454d935a287422ec091032311740c8836b87ca045c20941e18b8e2c5c01a40438c9a141c31c85d30f721a740e187e1022e113420984e707ca15342958b4f067a308201ac043006a1f5c51540a786ba28aa022c5db118e15aa01ac0350086011442280a70c9a07841ae886083c317141b5870503c10dae187836a8d7709fc67e40a7808601147428a2f0d7632bc5134035910e011446e804310a200d42ab84e70c9a029a01ac85d008a221c46e8851114e448c32680430a0a00d429888ef13ad229e1b38850806b171401a488780862144022888706ba2b02443c64d08620d9c58e8b250a0e189c8108b1290e70c2c15c485d80863ab4428c0431255213e257836987de0da2421ccb50ee5200e2578b408087011402185c522451f7e0fc906a86cb167c2d485ab0451010e0218365008a10c43ef8ce51db22dea3efc93316d91f661f9890e8ea313d465347098ed6348a35dc8dd0ab51a661f78ce28bc323dc44389448b83221c4e0436586ca010e7148844806b00d40218d7d01520f4c23382b68afb176c332454f8962243a1b2c64b008a10c41b2854f19ca213c2b28dd70c96221c4f4456187e62a6a2a7c64b0862153c5288a41149221442b284b1151a14a413487550c4e1f2c33483910bc21a822a7c5c1086228ec34c8a42888b0d8c4af438587e60da62b08743098d0d960228365061e0da4891436b8fb233f21b4c043006a33f21b2c54f008a0dac2be836906ca24f456f88b514ee33f4185838486cb01142188043006a02a467e82b7061607bc3ef8365151a1d5434e8dbc86cb2b641b2899686d31114021803519fa0c2c1b383688bc30c9c1c34445808a10c40218035015233f4222830b114d15f6147836f086215f435d8b750bc22bfa35dc28f0c961aec76b85e115f91aee3258b6319062c0a2bec28f06de15f438484b110060d9c35d8aaa8e132bec2f08b568afb192c27b8ed70e1215941b3885d15510dae02284310afa010c1b58a41142629221b5c0450862010c01a80a919fa0c2c1b5844516ca210a1b5ca0d06d6256a2bec4310ea229445118a41149212c4408857c8ea332ac5218a1d147212c435dc4f90afb0fcc26387430a6215d42dd887908ba1ebc0f7808f04d20ada2a7c57d0a9e01140c1864b10e6046c35d875111d622c421888ae91d72dc45af84311dbd21ce0c1864b086228f443987510f6629148468a8c91bb127489148af93ce3b7c4f6457d808a060c02191228a9f3394422857d0236192c02288af093a155c273854f0c96319c5b148af8c96153c218884e90ff27a454689ee909f192c5ba8ed716c5211602291228fbf2b745724751a1ee00743a88d3501551f4e31286290b3d1ad6193838c8afb192c2a7864b008a10c43d9908d147612c4285852f1465116e1d5838a808b1ad402285c50b8e10c42be87d30fbe2bd449489d301222ca40fc864d0a0a141c0b185750ba60a7414f845b04d20b94248881302b2156c59087b707862af23efc7df0fa6011435a8b2d11e6171c4eb47df86ba1f4e02285c70b8a15f435a89a9143623ec0488a290c92171450d843111d51f3613487ae8d6b01142e285c7086215f435a87d30b8a171c32587cd10e6046c45887de906314143dc8531210e20ae19f861f0ae51f7e08d88f48f9b192c5808a4d13e6024408d85050a0e15d42f3845b1696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a45b68a4103f215943248ae30f71063632487c50f8e0634928450b896a292a22ec205041a00ca1b2c36112e50cde1b0896e816b0eac17182df0b45010e0218b75165a2e1432580b50c820c9c316863f066e19fc3e2836516c612c422e844f15510d965c28173132a10ec292857d064a19945c08b870b9a04643648364816b010c5ba8b2d0c962e1433f87c5016a2d8c22e8aa90b6e02f45a740b582e60e241c886a5169d010e02189ef13a629240fc8b7b122e204a021c9d31026192402189b313f6159405a86410c5a292c4f484b115a21d543e3887f154210e44fe8119139102d605a89e9096214a4285815912962b443aa450b87120e4419481e198da19a205ac17307120e440c889ec808702d440989d3008618b419386410c92078433f87c50a16222456e8b6c8a1707e4324851b0cde0cfc08b8173032d07863248a550aca292c52084b10a521a843aa87c70a162a8421c8a570232288a021c81313a619240f0804316da14a433f87b30f8a42344a581590b87417c1c440439112060c52085c302b2010a2e1c52907120e4433487c50e7e28920f0c64902e60e241c888b914aa07e40f040b58c9202d42e189fb13d2159422e80bd13c1170e05a881313a6170c19389531022192425887bc8b87192440987b3211a19fc3e280b512262db44a5815907120e442e149139026274c05a86490f661414298908d161e05644a5891314812c3e05a8b0e906b20d45584b0f8c9219fc3e2838907221a941a68b40816b02d4585c6411495170e3528b52816b05cc1c68389072219242e18ac50169170e4948173133228f42e185489603171423d4afb8ba20fa2409c9d713a62bec51741e182e60ca40f0917304d214944094afb91e62cda57ac35d14651c163828a48941b0d841ae8a0c95e727041ac89b294b70d6452a49539b7e295241ac359144520462f08a4087eb15843d243e98c9219fc3d98ced0f1a148c2fb829114d501c607585f305864352021c649146e290441c883514aa20442578527240a15944a980430eaa0fa41fa813f0e821a840388bd2943f296c21d48798caa40e4643484988621eba021c0430a19116642484589087210c43c469b872217e6259852f22f219a214fc5650f8a1f243b6869b0efe1a04610829f0b7a287c2fc40a5814a067252dc173088e296a571c3290c922b440c6c4ad03192b762948adba32219a245cc17307120e44324867f0f8a0e3413488b908621cd4292866895a30ca43504ac58a4a45ca510c4f514412b0e519920502b2065c08b812b17a628a255bd185190d2abe0c88bc6817b1ecc846867f0f8a1a9490280bd072205647644673887219ca555c05703a1177e29485de955314a432586d0954314a41924a9585de17da50fc08f07ca10c450f4a918a5214ac59f48838c92220a546c5d114d52a1e3e28a778c9219fa535c5650b7d0a760fc829d14d6321a536c38d14da02d252dca5b119529b649b8998816b05cc05a843c94d719b43ba4a5b824e02940cd4a3d82e624a44cc85c31479292e0b98995126e14f251ec43d145711a40cc4a2589ea0fbc74b4a218932357a50fc49108e9284e24c8d151d6d269e28285651911259e0b989ae8087010c2724953934e254a3e6c43907e63a5c4b3874302b216ec3e6838c941f0fcc4934a098c9233b2501ceaf0af127ce325906910f126c60b989b093db2f1c4f049e78f2a152a4efcc190bf9274e1988bbe936f0bac2fb49ab8a5212c419884f713561d543e3894b0cd205641c88f4293571d044d549b5a13a0ecc8b949ab935613224d8c331135f1ab41e649ada11a14324d5c1170689269e3aa87411d2d1e5631c8794934b0fac4874999871a2eac1c4497585a20e1a197c5d10da104761f5907c80e30cbc038811c92d7077c46346b584d21ad24a9c4b10a19252e2588c748def0d8437b494786b626224a0c4fb156d24fe49f8a4909ea28ba49fc4fb09f2289a49dc35d12730d641ad897c926f032c2e1493185da2e4a493c4af121d249649384f509f62492493c93109f2249a499c19717e60542498cb0b09e62c92495c089019603341d588ea9253022401485c0924f13ac5a4492589de2c4a491c4fb09de28da486d2050a4e24323b0c54b0ec2143a48dca3d0a4e28d2482c5a50b3e089c2f54903866223d609b834486fb0df450c486188722182477c43908b923b65f9814c91d70e241c5808b1195238e044808b071523764f4920513c1232e19b83390065231e168828691631ecc8469030915f0f4c22545138872144a453c527121a408244bc12b0339221e1ae870490eb41942d245c381a606fc844445d8f66423428285bb0a52264467f81590c3a170c8b9826908b92186259852f17c6142a422c4b31621078632687b90a0a421c0b1833f053a023c6514191822e065a021c69f0ea900d64228035096a110c0ac903b0086193c21881e11a56171c4308905144226c44c9819090c3193425a84430c9e34ac2e38159207610c41ae8b07129a06444fd485d8b8e34aa0c7c1f9031d21462948a908087010c422c1e122451f5e1cc8ad88f4f0eac844470586b22b7a36ec05101de02aa341c52f0a522d222f0c35915b1177e1cc917286cb170431a85a906ca115416f838a8b830e341c482db050d15be09584128ad718840c6445d87220e2a0f0c03502cb193c08cc5c51a55) (ReplayFast.packedGroup 6 0x15942de44d982e6240c3c044d786c20d7450a41198b6e046214ec45d20e906462588a888233010c32c81910c820c9c3168331053a046433084d70a1a1364296866b06b6242c4d0466b8c92159433584b107de32e2335c35b1216265a296c6491446295452083f30aca12c465c44d982e610ec46484d88a1b010c4eb888d166e2bdc51781f90aca136458e843907da1be43e78117238d136663889950a6a240226bc62d02320cc432487350a5a135c6df85651bae27a43358afc853b06443168659053a142a26bca2314aa26cc3398a408997295c57d89b2853b0cc431683270c82196433087090996143414e89fb16a607e425783ef10a10a7602186490aca0a7424084d709b21cf431384c9022e06740cb846f02b232442ad450d82e628ac21d44cb98e20cc4589888d166e143458e84810a5e132a286c6410a191c263248a2f14aa28dc2b284af09ae1c223d7c6490bc2120481e47a78c92290452a84810f791cd6320804302e6265421d8535011a1e9c0648d108a1b05cc50f450b8b961982263c9fd03f2295a1f4c76d1d6d0a6e285883683230a6c39a87af0fae06445a98b0716da12bc1f9852f098e1cf4846850d02b21e020c8c6490aca2efc0c887cd07e627a45a083e91481064657e8af91446120429781908faf0a6c39a81730f011ebe14d87350c922cdc57b85650f0205640b98b1d090240c43aa8ad1177e28ba3c0c5c1071a066400d8c2b07851cd639a878111ba120432487af0f9a23ba3d7caa115f11e060b98a6c8e6b1924589873515422c7239acac102e626bc1ac8a2e8cd707e44f943e9895e07e4421429f82da24da14dc29b1206192414f8b5315422db214fc29b053e12041f483691625170e4d687b283232b44194875509b214342f3815903221322265c5650c922ce451785d10cca2b443e3429f92062c7414ec84f16810a6e14d8aef06b22efc52a429b80860a6c14f89230cb217144f2849d053a28dc47989e0853b0a741f4c64915410a7604789e914820a740b6853f0ab50a761c6826905390a7e2e2804302e6152401185c08537192414d829f07d22a845aa43e98ba2170c1f489e0853f2b644f48b6f05da17442658a4103f20a7c3338391070e09a45c88a6a899727a456c87d70ba20bb43338b99053d0a6e14d804302e60e241c6826905b619ac29a89950e6a065c2568431022e1ebc3c0874107de132a14dcb1313ae2b0459c82ed05362c742978a4703de07e483a8a2e9247171424e86df8f4211da2a4c1730a920e241c6809f0a6a303214dc04302e60e241c6826905b619ac29a8735033210c404787af0dbe0a6a48dd0230bed170e29789110cca05643e285c30719244629784b322f21992481c17307120e7c1d0866b925205cc2e0809f0cd523d68b88dc491df2cdc3ec8b0691bb2d045078afc90a319242828531121e308459b450b86b221aa240c4b109662c4a0c7c5cf07d1029e24f80d48087029c0218b7509020cc40c74481814e010c5a180a7008612045ab8b750c8e2a82240c0a700862dd44d8818f86ba290a021c0a700862e140c78903014e010c5c28b2909022d7c4d5818e8903010c0538b85149619044b3818f86ba2932021c4810662190402180a71496063a240c8510902142c02180a70c8e213457a85271449214647a8481814e12040218bbf031f21440c7884d06ba0d8c4af890b149e0c943e2873f0ea62b0a426c35d14751206053804302e60e241c889b106ba28a45578a32831f010c053818f0086029c05e88f5014e010c05e80a70086259c1b08ab913562b4a0c7c331017b0d744884043814e02f4528864d0086142c5b1852911de19fc58187c502ca0c945c340bd86622132053c0bd0662029c0c784811489063e05e8641031e246c491835d11b9248e46e818f014e02f41988aa913d9237605380bd06622924320818f13de0c9c46e418f92e6159405380bd06620c9c3248a27155246ec51c40a7817a1904053818f1237139c452418f8b6e246c053818f017a0c9c320864913f62aa45b6852922e622e43dc83510c3a1a7c2728b529237029c0c780bd06621924554891b136a2854095819707020efa053c18f017a0cc4021892309ee029a491d0a500850fd61fa86548df307e437c8c20831f063c1ae818f017a0cc449190a495532c2c05e48dd8aca22e20c7c0430aca02f419386410c92292c0c789e113d212cc3508755139623720c7c649017a0c9c198856500861904525818f146e290425986a10eaa48144e5c15920cd22e6324818e817b02f445c89cb0c922d142858b59154314bc51248b995420d7445c4aa1917202f44e5850b16ba2d2425985650c923aa2523c5d105da0a7c3324a258966141c56a8627143b0e44772850c939722e44b9c35d008522e605e8973117223d452248b9917202f44e5891712e6142c05e89cb117227b651c8649146212cc2978ec1148e05948218a1c939723d44b9cbbf017a289c67288b8922f13cc518491387ee104a45cc0bd109a2922444c0310429213647a8042817b02f427d884c90ff1884286484d8b6e02f22e1c2690efe29aa2dbc649109915ae27884f7139502f62db850100862efc32480bd0f721ecc84685290b86056446e850d03f212b430e856a8b87192433f87c50b8502f63248a55146e15942838627017a4082409c359138116de0218bbf0a16)) (q (ReplayFast.packedGroup 6 0x34d42af846d033937066e08dd71b2137066de807920ba37046eb8ce29c1f10a42158d869bf30b3415f8d609bd3074c15f82229bc30cf449f4ddb8846360a6ebc4c51625370619e865104fa28da6dec4e7022e055a589c64f04fa2c4a6dbc46d07f5365e3288d899d3e294269ac6511a6909f627c864f0ca209f26afc1bf0ab134d651b864f1626046c496487b90f6226a68cc64f1249345602783d69a1f193c1eb4cd18206055a55bcab7176532e618482b896170b9458545158452079483a43df87be145487b4cb5864e41d2658c43b1e4a10d2657c28107191bc600d86f099570ccc83a4a1583722852653c05f00c201946fd4ca3835206846fa46c3876a0b043614c0197f6090c6004c9d8c9e2a12076c04901d932460298b8e92bf257c1e9800c9913348c27c884a9907016420a4c7587360cb41bb4c6d89663272633c5d10b7d317e2328051171d315e24e847294c70e6c5314c5185be08a2627c2dd05193106620823704823e4a620cf8304763de261dc64b0cfd30ae61583c2987339cc76881871db930be735841b1cd930ae2af80f50ab206f40348c2b004e006406a8301038130b64ce896303f225420f9c1f303ea2942615c72f0ab12fee01d8bfa983f0b8c2f5440980ca10241e74c1d80560ffa60cc0370082386260bc58d0455300692382f297fb469403a4bfb848601d25fbc66108d62fb63a28bcf81ee12a25e3c0c709512f0e27e855e975f06e40bc4bab8106020473f40c183aa0a440604b9f8b8a2ff25cdc0f307852e5e04182bd0522435a5c9c57b03a6088a5c8c34f1ded2c7e1a98b1e96df078c16c8228940f0d841ae8a0696cf0b847674b6580b608625b0c8f30066047c1a249e3895e13b44f1478f8bea1e3c2b84b5f82620d225aec84b0af12bf61c88afc96b30b8412f4b57979e38ba5a5c37504bd2c2e2b285310b762c2c2b9491b8ba20efc1c88bb30f921a0448d4b41a3320de259fc65713c916f676385bc967b016c4d549a78c92269a59dcaeb06b2294a593c3890c5a0e2c0458d2b0b92422258ac1dd04512c4604582d901a920de07a8555094d209e18582188f471cfc390415382a60d7441b415382a6209c29580cf0a7a20dc2788b110f4520de58a8836963f0d447cb4b1d819e019c40b4b1b80da01ac0348f191e0616047874b15819e14f40a9889b0a5619348b98b1180d601a41a8834f1e0d224e08d84ce82a7054c44948b38a4a1e8a414c5cd216d054e4598153105121f613183070431054e0a9806900ce053409884fe82a722cc034806702a6045c58a8b1110f92c56034806702a622cc098882986ba20a2588c87b161f12bc4f14b0b94d607bc13482b295fb0b941de4af590f6223427488b28dc30b0c37046198b5618623cbc0a90f2d1abe06e86ae932719344c9479385ae1e4a571c0e11b1118c6030863095bb1b4c3458ad380ea0014111430d861a0bf406a4ac3841241d2557c13115410ff602c83fc955307bc2bc4aa189fa11321dcc2ed07712a2610483cc94db13f42ac47a38f461952526c5290cd1292e06985ea948f021c0468478946b180472a46198606178c30c46338c6618d408a40ed81da02ba472ca351581221e44388e491db0e548b9419591da06522ccc5990c8529160a58264947b12d425c90ac90871a0c4218b5c85ff0adc15c82ff051928ee2498a398a56428251ac4eb159d0a661388298826b13e409a495d89f62572519c12b19f50dee134815906f528ae248842e944b0224045838c935702344d54a1f8252067250ac1bf071109e613c91b700190c6e06180cd0635283e33091ff033127ce29e843c93db09c41bb49b5818e129a4d8c0d3241526be8d383be935b06dc8564211805a08424d5c3d30065265618782b892e70b6c1464903920626ca13bc5b904ed259e018802d101e257e685800c92a719041a249418c9a3a1249cc49d171d17be17185ee926f138461c48ef81de23ba401c44b087512062408803163905be0b78442925f262427a899a909f0e64427492b85a61682494c72f0299248e1958712920728141388a548247048c01948f386660cd401948ef9a7e185a36ac0550da923764f784f513ad23260de815490a30e641cd8964909f0e6c53448438a562d023ebcaa30bb62a7a3e7c0a908ed1f3609483488f7b24fc1ac87af8f5e2b0427a8ade8f5f13e44a047a787362962396c98909d6263a37bc4930ded1c2604e819886fb17841be46f787d613d47fc437d92720df22f0c35d0ded13661cf872c853f1744840409f8232027c02184e70ab20a7c2af853f02e613640cc862d08de34aa04fc11909ce010c04f829b893a157a04fc1190536027a265c4f314690a6e2738708813f274c04f811909f209f20c6c4f9125d04d62798ab2813f04644e98af312a6139c14d8135013e132c2f081f90aca0ca41ac818d159e2bc42a4c52f06490a6e3d386590f7a0a6c2a486410c5a14b423186608a93010c51e85488f4f254c2b287a706521eba3d3c649146e29043d3832715411ef602184e70abd1e0678e8df908423c6a39acbf3032d14b60b9843a813f05cc81d83890b820e3404f829f0046303208cc1190a5a1c268338bf30256054209ac641082a04d41fb829b1256232a37cc0c9018e0eaa339c9f903f2294a0fbc1f903ee2542335c5b50b3d14b602184fd0231128e2518c1c8a1b) (q (ReplayFast.packedGroup 6 0x39bc1ec874e8ddf07ac14645459aa6067c2a28e67049e37743778f9900be3eec7348e750d16454428f8e5f01c20ecc0e68f871d5a150472d8e71036a39740408c270c1239e47c1848f22bd309e06384aa8a8b1514604c0e71cbd1bbe6a981bb1f22396a2a2c5450cc70edc72f45459ff6449c0cf86630dda1bbc8a8851f1f76377472f81cd0a8a309c7364545981239a470685451ce938360de8f748a8b397c2a28e7306a23cda613cd531c1a166c73c8f91184d38360698eec8cc70b946a98f7f1f7a198c7368f971cc2099c2c883751cca0af489746639f7a3fec8938d531efe302473482c105e63e5c1728d531cc2099c14883511cca396c1ba81bd0b1a198c73a4c09833e06ec0db81bf1cb630247068e749ff71a147dd8fbd1bb91b6615e82910db13ef67998d529f77354c73b8251049a399c7308fb581c62fea7cbc24d1ced3e4e1288e769aa73e4c7cb80c701a6354a7c9c1bb037a39a473a8f930cc53dfe11980d30452006c06381c11efd309e72d81bb037a309a7bfcddd01a608a40ee8f7e9f3306f47cbcf871cb53e4e0698f57045d3e467998f87827a05327c1c2cf1cd206ec0a64f81838237727bfc2451cc13ab60728eac88670edc2194f7d9cee09447334f7b846e0904731821f1ccd3de63bb8db29eeb0d4472d46638cc639e27b8c34f1cd13dbe1a78e629e573cac7314d4f8106075c6cf8d4f1cc208cc11e87191bb93d9673183571cd13d8e2f885f3095639c27b0c41f1ce5088e0ea82c50472088a776ceed04613d5e2c68e769ea70d4c7314f4d884a39ca78cc23301ea1c6478c4f4b8b2202e27a1c06701e6035217bc1a505820f3a0e8c06508fa02140748419083e39ac739804f0eee399c0f18f3b079e1af43748f3909320edc17c82f7047609041478e6303a2398279dc1a31e6f052472d4c179e6e39d20f1c2bb057a0afc1618e651cc639e40f18253182d3ce61db81cc9e6f138426d8e5b029239ca79ac5911ced3cce1298e769e0f106c7354d539aa607026d9c4191cd5309e7838e68838b020c6d9400595ba147c1a981c51cb6060c1a78e69000a020c0408e651cba042c6134005879e1a54342800511d13cbe11a823d1cee39846ee8f2b072e39c2795c4211bba107c792ce7302923c6a457c461115d3c761718e770c0a17aa78dc3531cb5074612581d0881302040ac81bb00d23c6c6ee81491ce6397c20f841b034239c47358e7701ea0e5c85a8777181a398411982531cce39941488e63057e039c36c8db108121ba278dc1bb084610742108e731cd639c42aa872f0a720064017810f07fe118421d4f19846e3982783c6631ce9393e3318e688b1316041e3848d081916162c485849c83393c72084211ff1393e20c841d1c9d0b2e2e3830b059529861cc839b14c1298e1cc8a629e0733bc671845717e93bde5de83b517813bc6560892102362862777c0ad0561184e2d986129ddb00c405c4e7f9cfe36ea774d24d101a3522772c05102752dae02a864f16d536de3278db69dbf016409d4edd8a8213fa76dc04f0381236e185830f11b53b6602a8d0e9daf0f4c2004ed59ef209147134ed3871a06dc1c34ed1873635c2767c53b13e60352764c11102f13b1e21084191c853b1600d8ec380621002646c13719c1209e0948ce08e631cc44138c8c934b12bc4d24c39993e27ca0c2c18518711cc6043808b0e61209e00b8029104e085a4f9c0cb011a02244f94ea98c9243c274cca9d19493a1631a863f0b3d3236043808b1919116e06680cb0116022422d4d978c6a3d923afc0c30ebd2a760458089153934d610487cc98c300bc25d8baf88762ebc21a484b909634825d1c47b08ee0f942188ba282ef00cc0bb88ea984b0adc5fec0ef01590b2e10482b284fb09f41ae82ca94632ff40e742cb84fa0cf41658a310786193c5608c2515c928c608b8a3118c209540a687351a69318613e833d1462045c63081971a6931865f9814d18c2093c7424a3184fa0d6c4c742cb84fa0ebc19e864f0ca215446128d9684fb194451b827d059619441e18a0b1d5e193c74c83b71462332274cc64f0ca20f0c5058eaf1aaa28c627f88b30ab50b2e1b08ea91d86156c3288a310596096c74c4ec39d52156c08b8ec18c9e13fc0ab4eb78c5218942da85ad04a216a274fcbdd1d3e370a759c1491b993ac618381029d5309f43288a0b1d520efa757c3b3076232ca756c547034e0732130d20904c13aa61c888b29d4316a42d64dbd8842109c6de8da69d3f10846d34e9986c62562747c359159d3a266308e8586a63352740c3611415341620e8d8a98cb3194682835318dd39fe2108da098cb0d441a78c64928f193c3288e7f128e28ba73fc35d0c9e19444abc36312ad395607280e31aa130ae92382f8962733a42d0493d89f6261246dc65106f909f6273811702ae045c13e84e702a2193c5898c2b124909f613e84e7022e1314081819d127a157c85a8cbb1b22131427381170cbe19440818e550b6a067449e855f216a184467188db180d24f63278651127e046c27a84f91279236e0c582b911b53956328804d042e077c109865f0206007c15a4e2f8c2216d270bc46501e212a26f0d1030ae136f66c8805b1a1d09f613e84e7022e193c3288dbd0786054400f825b1856378467c4dd797623706673842119dd09f66e0827d0c9e0fec2738117124a) (ReplayFast.packedGroup 6 0x19c004804f1356077441b8e6d1e5639dc72f81d11cde02342f982c300ce11fc03280e90a8a3ccc010867b0292396c0d183b7131a1fdc48087ec81773cac73640219cbe0edc3704005804239dc00286050176398c1a98e5b018300242a281428177032405d40059cce18142a28005021634bc06a808b1cca030405d8e62818308ec739810b0c0a03ec33180c081f717b46d840c184760afc60491ab0dda0bcc1488e61072e377421484231cd61d6473640058c0a12ac73385551cea397c24381a701f6398c002857b018217a207dc2e1017716342f44005876e30242a28063057e08ec6a780051cca377404582dd00ce0352010ce7717ce2f9401081ad0b163774736841d17ee39aa010ce770c0a416a008c0f720c500262a28027004200bc0048e5b021e39b408a8e5d00221234245848508fe39e473a8e6f1ce214642248371014e0b841718f648023002472d8f53002239d405d82d91cca0b8473c808305760b4c7338c090012396c03082df1cd206bc351816701f60f3c35e85451cbe0ed40d785dc81f7045472e810f1cda140428c84051cdd02ee05d8ddd005a3ccc11440bb821e39b421080111cea1c7c08a8e5d021e39b40048e5b00c20aec0178021004e00b42a28e711cbe03540d180f51bba03ec26f8e730aaa14e428085191cde02141e5921903b644ac01e803b087e39ac7308453017503ee0088e75022a39740878e6d0012396c15d80fb180a021420e8e6f1cd614648254011805a05a4731801105be08a40eb8c091ef9075e08a8e5d00221c7473280830012396c0d8810f1cda138415d80fb180905ae2458936822b002472d8f53022a0b7c0084115822a00b41184115805a004416f822902d6399c0ac801105be1c7c0048e5b035202040878e6d00c20aec7ab8e79022a3ccc246824d1bba0f3c730868517f505ae0168f9309a500460088e68822b18cc742859f0c7a04520b4c0091e35043e0048e5b1ea63cd401780b880233dd4004c009002239e4085c2e11cc603061718f70802300240088e6705a6398c16a8f708023004473181691bba091c0858e5d00120b7c73482d91cca0dcc08783b11812030436c410f8216397400480111cc60b7c73482d91cca0dcc0b48ddd021a091c1c782e50762043a0b4c10b1cba00240088e6305be39a416c8e6506e604341c780c900321d747348e5f076a302417280c11cc2092c087c3bb12c9004600480c900320044119823d1f010046017859d00c630240b4800902163974040810f021a0aec017898d21e63dc416d8e6503ae35140088e6c82d3042c2cc8e5c80232f9c5f285871ced002601786d70b0a39e460b80270042151406a80d70c8639a42c98e6300c6042c72e8081057603ec2c0848d1cbe06840b4840900121a543598e7500221034297870d02d516163218e69021e04345f38be50b0a17ba204c063010226348798408982f043c086802f17ce2f9473b8c170b0e39b260bc0270a8a164c7318f2f1cce3d0c11f8ddc8b0b161473b4b978a0214fa588c44321ed1c7e01080270a8a035c06a46438b263dba2cec48d0dad164e087810d005a2f9c5f282310b2639b42cac5950b3a190a2c9c02d0452164c7998ddc8b27009c010854501aa035c5f28be7021e043401682310b2639e42468065045208cc0858e5d01020aec2cc90d100761b6673b824d1cc116660d08e5e85770aec2cc8e79005a1b647ab82308b330b0c73386d9057600b47c982288b27164c2cc46d985760084013802d0a8a398c16682bf058a39e47338e65050e23842f546d7a0ca39b2164ce6303a639b46a286d7235643cc38f82c9182e398c3698e711e4a107c73642c9891a0b342c080631cbe16242068e6b0016013c1648e750da639c4074841f131a3cec73942c99cbe069c8af80d701ce0704733825b1ced06b607b825b0da639d42a280670ebe418c73c87771cd60e5c73081ad1cc6074c1648e6d0d520b5472742c98da639d478c841b1a8a39cc36b81490e3e396c2708588835b03dc0d64277859209da038ce5f03a239bc046854500e2399c0798ce90c0e398c2c08e7880e315ec03886d9106f090473046d9a0ba032461e823b1cc501c672f8f3b0af601c4730905d0192052461e8f531cb501c60f185f10af6397c0e88e6f08fe03a4032806700e220dc7328d3f1cf216047318253189501c6046847f01d201942a280d500e2398c2c08e790dd60b747348e65076a2e5a038c54516220b847328e7901060a4403846d388a239b472f80f50db239cc79d8555095639dc1cb86111cc2399c1208e5f0c22399c07386051cf20b0c24683971cc217c407a806500ce15143698e631622399441bc08305224352369c6111cce181473c82c3072e398407a86d28db339dc2288e6d0db2399c3bb8f068db30e5c73080f508a239b40f18837216a08cc1298e630da639e478e8f708da7397c1db81d301ce019c2a28d450da646ac28f86ed0db20be47328f63181a150473481a5039920de61784518a8a419401783d107b239dc142845102860542142c01d050a399c1ec8e6f010a0f447358e7108fa3d340f18e5f01ce103c79d858b0b2239e473185f300c60f3c1db823b233911462aa883708a2171423c40e981d2397a2f6c57b0bd9121e24584871cd915162a28d531cb515162a28e6303763dc26a9c5451ea5121e24784871cf2)))) (q (q (ReplayFast.packedGroup 6 0x21e262bc40b10b130f626f8f12985f19247704c2b87da341a3bec05b0ef930762eb8fee982f3e3c11f8e2a98270cd46094bbb82620d245dd83350786304e00f814d0dc60efa604c1eb02992fee0988bfb069130161268ea097f70f0c00f815685b70b6c41546b197f61ac47638e4897f739447fe841d2015276e0cb89cd833a164e5f985928ad715ac4ed84ed13992fde32789251b99092e241848f09124042114d1c30019013602681dd049608a2567d001201a1064809449b9126046c3a34097812e126a472c13511c9003e895800e85df057c2fc42e985d20bbc4fe46978c92192c59640978d2e025a0b5c08102d5137e26f84e109ba3f5a26fcfd909be3fa24b8cbf7159e0d8c4b84bf786c20d7c4c74ab589662ad24c5c4bd097600ca4bbc977133a0d7c572497786c60d844bb48df91be0d7c1b1892091bf239c1b088de89ef13b427b898a85db268c4a882ed12f92f9e12288e883c7078c0064be5a0562df45aa84e9167106a65f281a103523bd25f2cd851de52f8e6518e03034637ca5edc20906912eae0458e92870306dc1c08ec896b7038c02f82c3091a4342568c35319b92aa68028fb70b723fda538c06100c63c22114c1c1019208a252ac3531e2d285e53e83a4941b3c841a98fa8940f06ec1df89b0932b03dc25548f1893a186c23b80ef04d91f8647887e089b7136c26e8f0e931b06e4857802f1a15260631a863f0b4109b623b826d08e51e8e275907d0f4610b24bfc6af227a45aa4b2c01718391f9662c87e4827700bc00e813a926f057c258875b8eb6473a452c05b07ad221e06c8c9290ff2ddc2be8b7a90e7127430d4835940e20d2432cb7d14e2253a41dc4f914591d1e3a3833e906f293c1ae8b86905718d4316863b0c821bba408c35d149d07ae08686e282ff18fc31a863b0c8207ac6508c4f0b410446088817e89c712cc29784e28fef193c39441d78a4e124c0eb47cf824204bc019462389d6188a3c7c44718c10b4e2e48b3e84570b4c115475f8b8a315a3aec5c713291d3e03f8baa8c6f06d486e462f8c5e18dc2f285a50cae41dc60f800c8e6b35ac32b907700191c7e328883a85ff171c17f410180c2040238ec64d15a11c365068810835f01840d7898c8e1703746d646f58a3243da117c22f1c82108c20f841b1c7d08be11786f50852109472246f59fe210ac71e422f845e3fca370c52b1ae11b662e390a88daf198c02146d386260f0a362c52b0d7b0e6c8b945458b8e0c3c2a289948d67171464e46a38c96318a34dcbdb077d1a5627e88a48cc7172469544cb94aa132c85243f589f20fd2117c22f2011190e2ce8375070d18f602d8ec3043118ce1fd840100aa11da318ca1706b20d7457845d78bae2e2c2ed8b8c8baf17442eb8b888bdb01fc02f914687d317441f48d2083b7175c0ed45e986560cfa2eec1730b81167616f82308b3306dc1d5459381da0532260c4c1207916260f787cc8b0f07e43b686f5105516161f78b9c8a8f0e5435245458426085c2e392208a7306640df853f037e0b8c0b983ac86f31f14381875310fe0de20bcc17902fe06e421a400f8912003a243c48709162602287c3dd20c912e60d1870a89170fac4bf448787de25fa22cd1851a4108ae127822a88a3038c47483b7185511267a48e8d052a3d42219ce7d1e620a54796440d84861e0a204c19900a2065a058c4f3081602c432a44058262113432084b7097211741a343cf8b8e32721e4c10902f50ed6028886486e7221c38243719daa08fc11b8e18868700c414542f5805a006410a420b8b8e082c43942d987f2104a164c133068d0aee2e482b885230f4c87b428595222d6a117ce41084e391a116c5c70b9212a210dc43917c6143a0f1cc1f0435076e2b1878e83af10e422c8c6c838b0b140e241d18b9e17d20d6c38d070e056434d416987ca10c43cb414184e231d2087c3e5155103ee39a814c81d300cc2ea8912818303c405540bb8b921f3a038c18b0d8500862328e83171d003e1e48c12800b030472d80051f0d001e15e800680171184254400985a235b2003c29105e9001673b80c11cb6075c00280211cf2001c73682850e9d001e0028e711cbe074473780c11cb6002400384e11cea002c0408e5d033a0d0a005c0fb1cce078c0608e5b00c2397c0d180051ce203a423f83cf0d7a001c2708e750a8a3ce42a0853c800f397c0608e5b000a39c407480fb1cce078c23f81a30c62001c7188419001e39ac2068edb0af603241178f52800f03ec73381e30182396c0028e7108fe397c0d180e90c62107c73980211cf2020c003800b1cca050420682dd227215ec2f486c100e210cc73a4021800a39c40878e6d1ec239b40028e71004202ea087c0051ce2120c07d8e6703c603a472f80c11cb6068c03083b708a239d42a3810f0d8a1af433d83cf0dc2020c11d8e6516de398a07dc75f0182396c07980fb1cf2007c0e08e61003a05440b48e6d1e963d4a0b4c0051ce2101c0108f7b059103ee2a280fa800b00140d68e66800b030472d800502d2075e1298f5282d303d408ac1c102170074832400583c630240028e790182396c72f86d31cea123c0d18e6d0216138400d804f0c6239ac2c483c71cc61034129857b0459043e6048f388217001473c83971cc203d40e0823304a60b2207dc2d71e85008672f81d11cde101c7bc8e671b66) (q (ReplayFast.packedGroup 6 0x49422e834885b30ccc09282d90f152c2e1b08b0a956b30ec5594a79956a2aca034c78b00d1160e2e8858280d31f6c016806893ab2cd44ea814114f12d2e0df90e680d701ac53e4b3d877e2c7e40b81bb02a92c761068c3489e32dcc2788b4c83cf190431a81e71301082e051820a963705d4587843d0c822852587c17508752c3601a843c94230d745084ac986c22b22099c381036e2edc1a2405d82660834102805c826741d41a481330f1501763c5805d06892c2e58689ba8b330cc41e68b0b0b321ab2586ca5902822af2585c331079a20f41c34af58c8210d2568c2cb04120c2c5a54a978f9e2b5a541c5c92151276e09589da8b27164c0cb4a6b89fa0a6a05ac8470d5a06dc05a4a5589e613e458648818ca22efc09487cd0c7622024d8c9b1123d278e23583fa9363242c1d249ab99b22a5a4c5c3a10dd524f6076819c9203014c02b819c91fb055c85a855e91e7034c478c0c7063d13de27b893c91d714d42ad48e19d9a3d1c0c38f689197128406a48c18c9e04ac27e8113082e157c42e86d50339048e32c8122917705440aa804b20a11f3e25a8cb087f3197c30d41398b8a23c2092c13902490a7614e844d082a0fdc3e7429d896e0a743e783f9082d22de29e81b9087522ae23b843501361fca42cc2b310b20ad244dc8db13612256641844c8e8f06fc06a4125824a00ca264c4af02361d1c264488d86ba24fa1bcc39b149a14a40af837891030cd4440440589fa1012439c5c510e5222e2e28b3e910b0f0c1df887121ce06fc0db855b1c5206642048b8e910306746d28729192203b443ec9290ab521ee094815090f3171c18582b290d702a40cc4867873640b48cc86690a4a473c0ac8f268f5f0d843d740c58ba20312431cc710d371a6c2ac4637832e18dc0a8485f86c204d20a7c19d032e040c31b814e90b3014c10b48578c92322a429c319212920a636c8042904b016c14e482186260c0406a481b8ed6148c53543478262113420b864107ca32f41a3430985f60c2406a4805971e157a3fcc12b09fa06742af86d5082d03ee12c80fa839f06dc0e7855b08de06621e4c1b7032d044e34a812b09fa1564089819685eb05ec1e482f51505005600a8baa8fe700544c547cf802a1f3a34dc0150d351fc600a88fc880b005420247ef802a2cf2008c015002103a600a80e882ef00540bb47e9802a3b3a186c01506191f6e00a8b608f6300544d544d9802a13623c5c01511e5029e00a80a68947005425146eb802a240222ec01508b91a6600a88ca8ce3005447545f7802a303204cc0150131175600a88e08b4f00543d84563802a1baa2a9c0150ce1137e00a908481ab005406a4033802a00ca14ec0150ba9073e5e3855a836704a40cb415389ce0a6a036c56500d9048e3288728819f172405482b6818b1a0458585f680db0cb4350406b823e01a600a829c80cf0fdc20a405d802a04cc0914025883a3e82011cad117223be200ac023214a031400a84e7039e2fec0a94015802a158c06280cf004a095c4108023163a139c32a87a50ac60314012830700ba045c26f8067104a20142c3888080cf1e9439f84cf07de031418a80c51176246c45b4025804a008c02e8117163a139c26f87f3161e1fc2011c06700d201b40a68117111a008c0d98b1d09ce01aa0e3c3ef19ad01b60118b1d09fa054a011cb1d09ce158c01287f9002a095c1a48b5f022e008c446406b98c612bc44d40238fb6226a00ac06d0ac6031401287f9060e01ac0338263002a008c4608219163a139c0348067029a045c0988585111901b658e80c5077e139c2d38563019e01a4033839121ce053484c811700da01ac0e388290b45071e42b80c50ca2158c01281c70caa154c3d2873f11160c5439487f10fe604743f745a78ac603140358067002a008c43e802506ba1fa22b1c3c30189009606283630466071c012801500460f0c3c588711036230410a856303ea169c8548661111a100434c478b846601ac0338015004616d41b8878b042d056e0ad8eee89a304dc26888aa8f1703140e3801500461e2c4f24821879a201e87383be846b08d45da478b87860aac10a41cf95ea21ea0e4c1cf016e07222b1c0c500d6019c00a80230f82358c1b844df89fa2c72268c64108990e8e26f8f14872702a415d40d1826e254c20940c5818a0d840628b1d09ce201c06880cf10b20e8c42983930f16158c20e882100d2019c01284d102992086035806910423c3242cc3cd14fa42640f78117111a23041f78a03099d1f6e32587da90af22544f188848f1701b403580690f1520861a98f948f172c7c787456380d601a40338e1d06a637da062c0c50f162082062c0c50ac51fae11d8e148ac71fac2b185b4818b01a4033814d018a217c0f7813110ae0fbc2bc87730bce41f442c40c58ac60344062806b00ce09741908bdb022e217c5af886310ae13ac42c486396be161442b47eb8ac60344062806b00ce1fac19187c0907f171c4f246a786a20d3c784457794aa3e722b1c86b01a2033c036806900ce1a9c431878b1042158c41f83a3073615dc78b8df71e1e2c6c30284211e2115de43586a710c61e2c4108563019e03441d1806d00d6315c58f4563879a29f484c81ef022e215c42f84f907de158c37385768d4f21ac036806b00ce0d8c3f585ab04c609942d181ef0c12217c43386a709ce) (ReplayFast.packedGroup 6 0x179428786b10cc2172c23189b115521074434436d81c204cc1e183bf05aa29cc02b89e7078623f4099c5ad00d216d2070c0e106920f341b6814b02660f0c1df8d5f21cd04ce0708349025a0db45cd81c10296051409989250786093c506436d875e03841e68349025a41d4199813306761b9c119826704c60db41808313060e11543478521046202ac360868b155a08cc31f8635075e15041df90e7183e24140cf839d157226c2373c349022e41d41998b3d09ce0f0c26983710dcd0386508820d041227441e183bf003e0924539907906822cf41d783bf14e6150419d823306da1a3c3608133028e23c42eb85e51ed63c8c72c80e11b3523c61df83c30da602ac0998ab3026623c2559d065156923c60ae83010a8208cc1d78651067615b455988f107a22ad660f85a291e300ac1b685210d161a3c36088f1156a17ac1ce86a91362067c55cc88714623a6a55ac5eb0b452ace28785a4942331ec1e183bf05aa29cc02b813311fa279e10a831f006203dc20090650d61274663d8aac92d70a844b546e793121b9c4ce48fd82ba1944155866091e31ac41ce859713ce26c2099c3c311e216d41838b1d062602ac128825b0b5a08cc1d7833b06da1484345868f0d8241d431f8635079a2ab42a083bf026607ac60f88fd0b52284444383d713a12ab627f8b3c91e323c42da4a0797360702501c155140e205a4f3c6b1073a2ab450189e6955b08fc60b8fab0b723e92553c247048a08fc7b649d18076274253cca791c492a467b984211eed29e670f84191c4129ce604834482d737bc7008e071ca6392c72b80df02d50096012842708423e7a012c0251f4529966f28deb0832379a52cc2650b3a0ef2518c0e1039928461b685210d1623a44438e7b06a63a32505c781139f109c20e8f1e92f3221c4bc48fd97c623f44e780db0399280e345852106d9279e4438ecb084e3afa4e8c03d1d39273e6ef83531bc526fe44389bd90d2108476549b19c9a38ac2dc8e5892f33a542108e9091fb37d41a98e088d73126435c48f184ae0f0a002c8870e4a0012300c6011b5121a680790070b723ee2424cb4f0a5e2d8a1fbc3f713a10a165488284907f18fc1f1480394e609c44e746e787de1b9c69147a384e2275a142cb470a5e0a1235cc9e70bf9173e5ab8b2e8b6f2eec3518b3689db13ac5a944c1898213d42758b448983355c590440587de280c75d43118c96141429883ef0ae21874487430b87860efc87382d511e10bfe1f587a2814704ac0514299896a200c1e9843a815b0c4405682fe83eb0ec414c40b186c202c457084c1061626fc50881f5157a42942768aca83eb21a409884fd080a2b2c20b897907ca07d42798b5c89830d84058830b0982191c2db8a6506c625e4034810f15ce331a2dbc0b106162a2435c44d78ae2187426644c186c202c41858d350d710c2e05884d6856f022c04382b6826b0e9400640b186c202c2087c10f02690b666468131117e0b645df419181860334190418f89fa23f420b40b1941602c45638ab909da429209ac6510b8e2f6c544820906162b0c394812d05720c4405640b186c6282c2db8647026a064405885cf0f4a19542768971137a2b34034818f159102c62b28363016106462b286470322173c3d2865509da25c456183270982220a2e7c9b1095e2ad20c8c56501632acc55f896f00d22aec2e780b0826b282c2db8191026a15943b68ab514b2321a0c8ca0b026a28442db8a0b1092191c41f8191136204d63d281350ca926c62b2876d24a2321c1938b98909315943b6877f0ae2321c1f281ef079a28c44d888490ebd29660f78647095e32d49284a318e7e1db452c8a308323064453c4a0b8b6e2d34508495392a611322dbc0bd06ba282c27985b694eb29dc3d24a678aca378252cc4bf1a462962051c19d014629fc34a84fd1a4e105a518ca311571296655c8ac7023a2ab2518cd1d154d284680f90a493a30b641a24803896a200a41fc657107d01f603e87be8f171e2c83a4943856e250c15c482b9afa1ec405d477d8f7e04dc3be80d08623171c064831110560aca4ddcb831b922dfa0e8c49903a126c652c82711375262e4e88dd314e90436086834485b3190416c491389fa218a035c33100d5214e2e2885290531964414417f8c5a05fa46ec49d16011a5e01d8be686ff191c34b42db86fe0b6a45fc4b7122509ce32e82b904e60ada42fc05f21a1216e0708a308e3f31e438f4451848e1142206c03b0819122e229848a85ef039c17b417791c605da3e7c0e3180115ae5088b3a8acf15ac46e43e787ce159c2b84347844e0bec12e406980d233c4034820916be0d1a385c5c9014232e21c9c0cf07260bec14644f188961f3a22ecc4f0b45043e31d8ac280d301a40878e99123e262c4d8410f821e42641a3410f80d2043c22e90a509f2191c3d9919916151176098840509fa005c0158c9f07fe105a087c45d214901b603f870a80d301b474c8b1d00d200bc1e183bf0dc615340aa821f04b609541e6907521ce292c4c0407d821e0342036c85b00da01f41a3c85f214901f620284fd068e22fa036c06d20564292036c647213204c43dc90a509ce13c456b836100fa2bb45338acd096601b25b0c0a70ab5216e42d8bbb214a246c0c6485ba14a13cc42d845c969b04c44a98aa090b7217c1b0885b080911761b0901e824b))) (q (ReplayFast.packedGroup 6 0x7fe0138a890cb2194428541fd963e0ffa0eaca61185e298a099c20514c619241f78ee0815b174459c4027804e2b0c31d8d390159043e0ff8266815b009c08780ad004e2f6c08b820916be015c1d283fb026602c416d81d50b5a175c2f2900483ab2b0c19986350c7619045ed8209163a194419d857b03fa07547c241fd8a4207f41da82b083fb03241a3822d0296157a0eac28f04660bec5fe828d1d723eb402081d503fa1b1c28e872b0d0e36c44438f95043e38ca290c2b9076b1e6c1da82c500f5135e61282b2899f16b460e443389fe249429b88431fd102b601380ad158618ec69c420d95361e32099ca61109e081409983ef0f5a133a056c02704122d7c561833300ae0e9458e80b1015a213c1fd84a5041a0b6e33b868b165908367e6901710ca3d6a059c0b1109e02ca08fc5cf1669009e02b80b1004e2d341bf884f01662d341bf87b90e821a74058884f023e07bc5048b371d762d4a08fc37f069241d408b8327023e064a102c3990f4d06a683583610ced04ce42784f906c21e9a092d0a50cee41aa08fc3ef09ad04463258d2510062ca2059ca99170a0cb429040278166083410281ef00ae044408f884f024a04cc219878f004e1f6a099c37f0265049605982050516047c02b884f02220e941fd8125124a3f3c0d48fae826704cc50482da835306a433b868b1005047e02b81110c0102ce092907506660c9c1a4812d023e045c02b8111074a0dfc306884f0516064c0598433026614842c2851b0ace13d433a8141152502ce1fd80b30d163e1475c8fcf0c1e3eb2345c3eb07de2c0a33bc3ed07de2bda307c2950acd183602b86018f5e42922a6ccd91709148654c871313ed064e29089d6824b13fc088c057074a04c45af8345040a190419a854d109e1f9409288bf032622f408888430a6e35dc79e8eeb1d7a06244968ad51269064e45f8193175d1536098854d12a5104658884108b6f01346cb45979fbe3ebc2dc8fec8a432cdc3898a7a8a1f02c442744f78c92460a276c0d3018e0c8226ac17b13311346463845504c9118e5bd852b16a511265c68a09170d10ce3c789f300650ffe198838917e605521c2c4af07090fde4fe8b8d154a336459c42b18dde0ac21c0c38107de2adc59043ad951e2dc466189ea86db0db44fa438196e60fbc591436d965626ac5c142f9900e0f0a16dc94516c631fc54c42cd89ee24ba099c7ff02650b16133859104b909be1fd86b084c72fb42af40ff81fe19da10ac601146901ee03d8215083a109c7ea407b9f9a38cc2108fc880af015c03d8c7b0691015e0948056839f06fc0e7425f991a04dc1fb424b87f62594378813709a220942264231984e129401784471c2e261a03dc057025201ea110c7f707fd085671a84191c6d015e5dd805683ff163412e416b970a2534551816b16d9079e1a98781139e22446fd40cd8186033418f416b8c9231fa082c3a1077502de80b8b0916721bdc5be406989a631441e0405980b2100202bc06902d602dc034865100f6015c0969075066618ec1d7887112160f0c1df831909a60e0405583710e520fec2438f671e7e3afc38a8e4280af01a403d890b00ad01ee53983be80af01a4438836d0ca201a41e184ff016e21c4555807b020a015c0f3407b893a183c3308657224601ea082c069016e21c41e18aab0682015c3288215020a0e74832859700f60f72082c069078621c405b8057155619440ff8104842b168c10a8201806241920ffc60f0c1219842d1839d00f5079e2078105820a1ac205bc069016e05ae63d83490096242c50340b780d2242c1e180b720ea18ec034860d13c902de1e180b700d23ca40b5860d073a01ec4f2416b80d20c3c02b810506823ca48be86110c0e183411784ff077e051c0b5822113c905ae0128541194e0c3c182883d075e1ab43a78ca504622f8c53281e71bfa07fc26f81bf11d608040b54231804a0d4c50542018f42092a0ffc0db1081079e16282cd1c5906360c68353069e3c4a0c6cbd71f3501d617c924700e901a60c6806902ba0f0c1df801f01e641d41a4821f03d6012c0a581c104b628320d4cb3707d62c1a0c6c3bf14e6045c034815d031900960128a78831b42945a98b37095e16da0aec18d09da2cda099c94d166e2a8c49b8b6c820b222420040e1973a2cda05bcc13068901a607080b7026631ec83a8349066604b45cd81c100d204141dd859d04bd041663d8349025a0f345cd81c1029605141278301141a24941df8d5f075902de070815d20ea0ccc09980b700d2099c1318301046102de070815d02660d24096907506660ebc1e184d3016e0dc41fd8bfd090e0efc7b38ebf1c860e0438a8f3e816f0d24096907506660cd4193863b079a191c1d786510676134c1b881a90a820efc4f28d3903d60b6c1c082d5194a1e243ed80ef01ee0f145cf81e7081e1ac41f28d3d136221a44df80b7137a10843438a6718323efc7d38f45020a13520d4c92509fe3ea458f834f1fd504ce09980e0816f06a4100803b03a607fc28e84630d0e02dc03a420186a63bfc2108efc835306a4548803b08c607fc100826f089210cc38a8ea688c71b2c28e851f0d0e28c44bc436d963e280c1dd42f381c60afc17986ed22a246ac569415d86da082410680e100d204cc0ae8651077e29cc83c834108c6194c38b446380d204cc328815d0ca6) (q (ReplayFast.packedGroup 6 0x182c23983d91f9201ec05b858104a63e520eacb370bb62cca0e8cfd31f6606a61f781d8823f00940138d3500ae02cc058806b0b560e94328811f07a60f441fd800d026e1efc3058345032e09641938159026601f603e8b810bb62e1203ec7d700fa2d043b541339fba3f9c2108e3a823f02c4068837f01c219dc77080b791062e22035c0570a1d009e01880b300ae0e940128027016e08141a1811f02660f9412f81d500d6074433f87c5042a06a20e8c3a51fdd04ce05980b7026607420d4c1a906d9074602b83a50162133a08fc027004a00c40598205068602dc02b83a50412047c12f806b03a2009c0128031040a047c12f83e504120d0c02b87cd03de15e429883a503cd08562c4906a83cf01ac28241d9966e1e8c53d411f804a03441048027006202cc1028343016e015c1d2806b023e07461b683ad0a0a19fc34087c5093217d40d4c5d113762b8208fc1a9004a049405980270062081405b80d104120d0c02b83a5023e3f4c7d68fcb03b216e42608310823f08240138025016e0344018820500ae0fbc3e681ef03a2321c08f41d99662311a0d4c025035207620e8c76d0f1a1dac8cc83ef0702275408f81d103cd06a601282090462015c1d281a8841302dc02b813307ca0752099c057004a298405b80d102650816104839283fb3a145df40b7804e009402b80b301620e9442780b7024a0f443cb80d1124a13fc1a180e10b2e3f3c1f78b36816f015c01280b3004e02c442783a50ca202dc12f83d3001a2794819846b06860fdc49284ff0b2e3f8c24c8b7a816f15b400e802b0062034405b83e30fe610ca05bc4470865009e01383d1004a034402b83a5094a02c449284ff109e02dc7f141e7823e262c55d4027804a015c1d28027001a07f432881e683fb009c01281d983b22efa0f3c3fb026e2f6c28541d98c8220fa0d4c1a900f5009e01283d307c202cc02b80b1109e0e9425280270bae3f747f384191fa506a6012819384b21f32013c0d10326009c2cf419381a2009c60287cc804f18d483a84ff004d02ce01280b302bb209c02e40b3804a04a4059819707a2034427f8bf310f5049604683d900b9038654c89f70a9a2cb205ac505173a243c29884c28167015c1d280b3001a009405a89e501c211c450f40e1804a2efc09486410c7e33841f1805c81670094046805d0062313c05a80e10596015c05883d301a20e94328884f177e18ec193837f032602cc0ae83ef1fa103860128057016217ac170812500ae0e9442780e113c904962348a1e81c318ec31781d904b241d205ac057004a038405a80b1109e0e9402b8d35016204a4006865102ba049406882db1fa105762ff8660816b00943e680b5004f12941258026816b139c01287cd025234d45df80b5024b0fec4e69066816b179402b80d10169044616b832081c300943e68129011a01741e980e1004e129c03c815681c30094046805d07a6034427f40b5894a02d42db826e816b07bc1d2825900f60494530406b8c920442013c22f04b2079a012c0570ca22c740138659153a0cc4544909900d60f340178025035203841e883db03fa048c05886ad0b32032406980ab09aa11d421a849117e614942aa828d081e02d440b8595003e28340ae8205015a17442758b54840b19943e48681056217d457841ff942a14f2070c1a9004a009c54e806b005e0cc402b812303fe13540a184bb086a089c132828d00ae02c454e806b0662196432880e10ca616b42eb83d5201e405420d900481c3149454e806b097629f408b83cd03de42642b683e307ca08143e2866501c208540ae40e1842a0382146c289002a0e1a132c07902a9089e01281fd0352009c54e806b00ae00bc19881ff09aa12ec21a8525024629f408b83cd03de42645448b1d09ce15540588599019202ac23a83e501c208143e28665042b174422442058eda15e461d8b2c83fb06a40138a9d00d62a2402b81fd005e0cc426a84bb0a7a10d20ffc0271512015c0fec0d30b3106a60128027153a01ac0178a890662015c223859901a61352012c215004e2a2454e806b21320cc432c80570ca200941ed83dd0352194c2ca80b105b60cc41e686ad17e60dfc0f7822702ba14142988c21169e13ac59641a9804a02d401383310cb2194454e806b07ba0f6c53e8a8900ae052c329859504ca0bec01784ed09aa172c54240b5804e0cc432c8651153a01ac1ee858f081d00960139099042a0f3454e806b006229f4544833100ae07fc01280b5040a190c0fe801f028a0f340f7822711ca0fec0d482db1ece0edc7e241a983522952113c37f0ab21494146917283fb009c05a81fc840b015c10285a3044e166205ac02503fe009c53e83cd153a01ac018909915120cc432c80570ca2052c137874509a2291405a8642804b07fc013909907f60f3453e86590ca209641268025045e19643054025828e182c01241e7959e079c7fe841f1fe90bee181859885633dac1db8fc6842b009c0ff8a9d00d60cc432c865105620bec10a428d8722063210ac28d004e42641fd8a7d042a052c1998925159d0cce03c84a6842b0a34013909907f613fc10a428d804e2a74035833103fe0ac484c83cd0cb2194412c828d05f7194c1ee428d87f613fc146822e85632a2402b85990192129c30c428d936a205a102c5e30b31079e212841b201500961fd81e70049) (ReplayFast.packedGroup 6 0xde43d9886716d113ee1da84d509e62c140b28a9f05da2ddc08e894911160de45b444f386ee2e041768b77092619341f689f9023a341c4a444d589aa27e21dac3b506ed13565c58b8115f62e221dacb81023a0ed4194833b1666192c339876e85db047402b8a530c9a0ca45c0867305da233404c42ed876a1dba138c35b133d04761bb82ed067604745c0867309e61bcc8cc89f9171213541388a9e89e70ca4466835b067e267c08b83bf07860f24278c30109822d8208ec2ed09e2218c27e811c89e319343dc411d8e820472176c9f91712010c54f837705da2e021bbc05714a509c6195827123220dda26dc75d1202151226ac09f170102ce19880b287470e8c61e403f806e00fc6f844d186b60d8c51b44cf931e0d744ac422f845e3a3c51b44c38d4e15da260c3bf037e31c441044a58ac6021c29c41f7842633e40f9cc2d094a07cc0fb89b2896f23cc1e044a5933a07cc4fb4475a1fa000a238c4b30a5e1de20a0c14107362342234c397003e185a22ec1d10161077e0ef8219004a3d0222cca150a7d1126316838c83eb07e4195827118421dac3ba91990cda07d41bb44458b16103a219c0d308650e8e26d83a28867031c19140b381660b5442340d181a205ec2e043ff8d5216a21fac64d12450fa63968983131226944c743e381e63b6a08ecb511666047458243e189de28ea060c4ef01810f7663489b687b7232c58041278f6211da02ec5c7118202a424e812700ba23721ecc11b0a361ee4337874107de20021eac4af09d61a8a1dacb33023625221d6c11b13110bb6138832b0c921c4c57e82ec82d30fa40b485bc8753356c2724393814203e205ac649016909161228aa70fd6384a122c241046e091470d415f82be29021c0c45917650db6275892686d712bc2758368868f1264370433587de0cd219bc4990a961e542fa40c1893228e2029c05301810cd632487b90e82141429885710c3a1d42199c39d0df611e2146c5c51196035469f828c85f707e4324883085eb04ac668889685971db42c3836b1af10a7e08181c1009e11ea145c2450409079e3208894814b100402c80a483a3015c0b7c16f078621c4183828b044d05be06f816f077e0f0c63889db05961b4c68881b7104105be06f816f122605bc06f812b032e2fcc0a884e70086079c1f281d107920efa0f3c84b06ba132a0b7c0df06660efc431839109ce05bc4598e2882df037c04f833301be218c27383c305ca0efc17c81bf039e156c0b78491053e19543d2873f06ba079a14fc9df0ca905be8739047037e05ba0e8c197147a104a093c1270149054e6828da0826700c43ee40df81be054c012813302a6009406f8b4d14ea074432a4153a14a037c279822e81bf015c852835d01be015c85284e70376054c1ae84cb14da2f0c14d852509220a7c419869a82a7054c02b835d05ea0bea0a9c025214a223401290a50376054c1ae84cb10762bec67884f913510cce44690a4860b1b4c26c83be85170d7414542fb86ba255a17acc89099509be536826f17850bb632481f9206d0ac6256844c851b246430941e7947e28b41f781e6845f0d7474041bb81620a340dd8057045e4292146c35d214a06ec01280de837706ec158828c85970ba41ae82ca851b015c14642cb92ae0fd416542e986ba1112146c35d051a33944ab42cb86c62552146c1bb051a0ac627e8bc314da07ac026428d86ba00941468ce514510a36146802519e2191c6728a1b11f626a424a8c2a851b06ec0128ce514590a2e48d84ca84df13f45d490b5009907ae07a84a88377242c1df83c3060a0e4485284e718b6157445d81bb21ce07ac2514067896e019a132cc050b69098606188aa84bf022c26c90da821306640ce81091359053e09584fd029d06ae0d58e0a84b32a5c56b8ba907a613c2125c4fd14da2a5c29f4231829624f2113c363044d08be1ae836312b9089e1ae8960842b06fc29f420986ba037e27d8916812f037c04b420584c2221a0fec1b901a9074627c81d083cf13e474b41d98736057c3ad41d5833e180a0e8c363066d04de17682e915e20ba409b41a99036321a0c9c331004a0e3476982f482ff2ac4577843915b10576012877c826f0bac4e04133a03a4292092c6490db5047e4fd888313ed03ee00b802b0802291a070c3a90e76110a068c0d3050e3b4a05bcca108b902ce1c38ed3075501f607b877b12ea0c8203dc46b0b9501ae01b845080bb3b5c23b404d9192205a013cf5d076e3f02012c025004e22040268331177e0092026c04d0bca015c05883a5109e133a026c02513a600945df8057074a009c01281830c820cd40358d3502521f34638805d032e2fcc0a68151009a09544c08d97068604940588a4b109e42b421a855514e23f847af8fe51f623c5c7e181a308fa4442035c025025203ec3e64027804a274c012815d00d6009c03d8ac3059605fc568407b80ae0094059806b0162213c1d2807b07ca0f440fe807d06fe038405b8fee80fb04dc1a28197064e056403e8fee80f700c4145805701620e94068884f01c2249427f8fcf03523eba035c0270166015c1d280250ca216ac0358d350162047c03d83e504be0f4c1e8837f01c200343058193026602de3eb81d51dc227e466c8b8880f7009c08f85c5004a00c469a805701660a2c058806b0b560e9432880d101c207440ea83ef1ace))))) (q (q (q (ReplayFast.packedGroup 6 0x192428d4001800221b40408839004a0d7c3fd408180020d64436407f88ca2e3a000c8c30002234c3e187870f0a19d4040807f10aa2c5c44740818102020c8e9407f813a1f8c040808500fe174c31388a10a2220e459f88ac813b027446943838792035204ec0571072125c1df8391079e021404188c30f861e1c33a8e2310aa19641d0839f119e235c6d285c7061e18b41c184a3013a156c2528616892f234c40e8587118601fc041902e879f227445a83cf0aba021404088ad092e223c28887550d3e1d042748d750ec21064271455d879e22d429488ac892f0f3c45a8bbb107222b404080851322189c140400180ae00021e7c0571072234c1e788551c461c1c2dd87c311850f3e4698057079e1f8c45a804302e61574384849711ae2174586862d0b1328543f4449782e60204042807f010617c42e88497119e21dc1c880a907161f9c7454497810a01fc0418497137227621e7c3cf0b0f015c41c43cf8c9a0f3c40e851b0cda161a1e7c589079e223a2c4c08100fe207a1e7c64d010a020c1e788d70fea234a2c3c07f01064134461434b804a0bca18bc34b062d15f62e291da826b196409a40bd817a36220afc15f140915de91082b8806700cc34c8cae8ae325f447381c3133515364f081d113b914fe25a853e85770fec2008055057514b627588f88a3313ac751450982ae040c0c2c15117e6061220bc35b044d08262848209016229b404c80cb192a14fa12cc04d216a105c09790508497244c5368bc30a7e092c58c82588a2f127c5e1450988ba295227ac02512e10826104802509ea2eec80e44f5804a0d8c1664479860e27c222fc11d03a215aa1a3c4ef068d0e6e24c84ef07361b82224c4ef1471111e01888c688230e6c33343db8a2e117a1bbc3391862258219cc9a306c2015c4bd43178c92299a174c2e90bc10bce2a68a56842f259c88782168497244c12542d3847a0bca113c9a3044e0d844bd422780ae089c4d1428d9c7208fc7ce406780ce2922141c5d10995019e52181d106e50146028806717f90a06326850684c30e6c2fc422195e218c4012835f134507fe38c83cc83d307a40ff8a9283d300940f441ff86ba27fa0f4c96900ae0d7c52f417f97ba05de6d3841d1b2105d622981ba82732dbc85f82b281370d6c5204053816205fc38688350872296a011c17700461714016865702e6026a016c0230cae17144f28177017e014c01686f50137198431686ac805b05dc01186570b8a279405f90a90b8a00b4233847280a7195c2e289e5006a07fa016c5c508ce014c23c40238b8a008c016865713ca00d422386f5013500b60118c3903d200b425080d302ea0a343a3843c805b07a44658023005a195c2e289e502720e7c1be41e98b8a11dc0bb8023044209b407786170c360a042c681e9086a353413041e98b8a11dc239802302ee088413680ef0c2e186c3ac91b1005a195c4f285250cc204e41c88dd7230e07ca09cc6610c5a0e1a016c1e902ee17140118221005a04e44f98283062e0c0c13688cb02ea0a3484b843c850705dc2e28023044207a4016813913e6185430d8283051a2d64465428d82ea23fc58742838942158c171843d02ea232a016c5c5004607a42d5802d02ca34ac58d80fb0c5a0e1c1cf828c805b02c401642818b8a11dc477826c844305cc3dd402d8b5607a40bb85c5005a11dc477826d1a5618ac296402d83d205dc24e80430cae17144f289930b561acc016852503ff411421a402d8f6640b408e887f0afa00b20f4c0230cae17144f280350a32026e2248660805b253459b8aef09ea33da011c6570b8a279404d802d0cc23ad4011862d142a0e242fb81e910a626620f4c08b0a1216ac375837c805b195c28c86610ca200d2011c5c502ee026c1108283005a1154223808b050207a4091853510e6137c3f883ab028602c40f9802283d305dc04d85c5088e0a0411081e903fd0a0632b90450821088614388c71995026e2e286570cc217143158b0f086a026c1108476813718ac21a8b0f0136088624e853c813718ac29681770b8a09b423980c90136193c761828682ef171432b817716360b4c330873111b6088415c82b3014209fc00a88cb0c2d08860bb85c50cae198416987310fee2c6c2b8822104fe0a941bb422191b618b439885250b8a0ad41c380a10722158c30b8491093a13643de80b11ae21c120bbc5710b8a195c28c81770cc218b446d8a1507120e342fb80a109420a020bbc571088e146404685c5005a006419c8177142a0e342fb85d504fe028415c83db0032195c11045718ae210d431585c5150915c616980348503171415a82b916020a043f741698ba217240b44383856a066414083828adb0664204822d81e208b22aec27f073e0e2a2a6ca4f02df05bc3184009801202ca2a2cf291956134a29cc3a5217e0f32110c22108cd1486592835d06c6289c01289848a3b0f0c1df82d5063d142e524835b133513ee06482d716250e0e1c18972845b11bc1168b8e886f10dc17b86e889e722dc29b44d5852e08121dacc5518a619820b4c56501522e8c248816886ef232c23b42e982de0ba2138c4eb045d079e4178a5680cf019c1c481e70ce1047608e856b04e200944cf4271823a0d7c575411d86ee0474678827085db0e6c1a6411d823a25241768b77076a13542798b0502ca2a7c27d8a530c9a) (q (ReplayFast.packedGroup 6 0x6c027819502d7034410c836902d5086632786510fbe28ba045c64f07f60f94172862d0cbe194410480b108ba0c5418088110caa1e943d5873f0d0217f4248849908ee09bc1e9855b077e0a4437a88eb1df5021e047865f04aa022c19980870051022e3278298810f0954047865f083a021c23d80c3052a34ec0458bb8818733e45d8808b84b638ba043c41b083a0a3c32782db0376021c14a8cf304622ec2043cd3704622ee2014cce7052a34b200bc64f0ca200a404580170056021c20080c3043208ec14f8255180d0a7e327865f01f60a6616d828d8412429212acce3052a34a211dc0c30c9e205440c880b06d62022061c02b20ca08ec327865f01f6030c46d82b70952095c12a8e9e8477005c0458029010e1b943168a25194a0c6a108c23b0c5218940fb88db06460b5c27d821084df193c2908d751685098632882e884b3213c6bf42478ca20dcc328852b045d091617481f319dd090632f829e847f1944579419189da0644314862501ee004449583208477226c21942378c9e197c07b823701f612a211bc6290c4a00441ff41f78ca207da108c5d71bb1083e17481f2840f109c6c841ff976a2f242c08be083cb083c16441b5853215ba0d7cb87129e131c26441ab801226720d0c1991a6206720c7c4670575061627f8bf682f713041e14027804e0ec41d98f588197032c29e415f8f921a0454a415b8aa20094004896e827b18a47504001800210da09cc0010df904be0008b5a821b00040d7410180020bda07fc00110bd03360008d9e8193000433e40138002004a063c00121a9014600086b68013014402b836306be08cc0048b6f00a214e406380c903de211c4278af115de2adc57240c986c60d7c07f80c700120b84064805104662dbc29c8847019a0d243e6812d02b6035a07fc051001208cc58a851481af2bc44278a6913822f7c57740cd80a20024119854480a30334119836306b6031c179805100ce035c1e7839b09a1035e004823309a607941ad80c705e601440338b6f070e0e441a38360819b08cc059c3c306f90146059823306fa09bc02840b386b6031c179835b04660d8c5178361095e132c52883ef062e0e02025c03f0f16081c3ed403f841e30d2004c009018e08cc2da4009818e012c11d8237069e0024059803f051a007c7e1403f818e012c11b834f001202cc1a9823b046600fc3e08f0b028a03340868210819b00fc025823b06a61b8c785403f818e012c0048353047e08cc16a88f3019a0c7c7a180d701de37fc6f68727009608fc708835f06b637c401f818b020238140d080fe8203012c11f835317e637fa059c23318820dc47c482d5216100260258353046e0d8c1ad823300120dc478081451e9e0d240818ee31d4a062c0ce8906801308cc059837d0166012c1a9823b046604040048a170f82051478541018166012c1a7823b018e0d8c11984c3051a3f0c0a2871b068a0b5c7f789810bad02ce02b83c30556012c11f801f17ba2a14028404b80960efc059404b8166015c0258391048e031c1ad82f309962ecc2e887908167012c03787c1018e08cc2198769009601bc76a87c10466031c18e82a106c60d7c1ad828d143202cc427404b8466012c1be804b1c4e0d8c080814514fa0e944278f9c8203012c713823309860e9437c81fe8097015c7138b9b0466389c0818eab06b60d8c0e0804b1eaa0674773818b120d031e06380570201026e04d83bc82030d8c1af8ae5018e08cc0808131031e0d8c1af8adf2132213c1198971150e1a92080c36306be2b04119897106c60d7c572836b15dd00261d286f90011031e1ad836306be286411980c710e2084a063c0c7046621bc18785c70eba04e40818244818f0d6c265836314a2264c11981f319d9026e1e6896b108d014604d823306b60d8c1b08051145e031c03385270c461f2c56d40c7846604041b0835b06c6014451784eb0136090448384b30a12045c64d873d0e9214bc272813d02aa0f0c02581ab03810146080823304b2026c080836306b60904119836100ce149c277890700a2040c0c28103025e04840e080c720ae05ec4704051920e013458f881702aa055c1dd81b51e8e2384028815e848308cc080836306b6218c12082f5145d0906119836100ce026c29382e714a2288412082f284b329b412c8bc282030d6c11982e9046609841b084fd020228bc173c5b514a221c40f9840484c30404273809b0466019c1b084ff0966149c17485b505ce124c5118165140a0de413089cb120d0b9e1b080671ae2152c1a883a8820308cc174810110e207cc1ad8a51048213f424b8a2e848308cc174850b10e207cc109809b06c2149c29b8f8c8203026c11982e909ce0e841ad8a510946142c24c8a370966149c48688a70a961ae419b87630eca090417382f109121db434f83e70ae615e4272856907e20402251c23305d20d6c52884fd145e28dc1b584ca892f10141b0409b86c6125c02b809a892f0d8c1af8ad888cb33c423243ad875a258a232c09b132d105e1ad899c879f28141ad896c8743105c179436189a2133a082c0bd07de1542069c0250b560c542b5409d81a60e840b68105032e06645938c33071502464a785d112990216325851a8107288c48380911365000600083610106015c00081d106ba20b2041c0010106208c1b180250fd9020e1ae80008103) (ReplayFast.packedGroup 6 0x338c6848d9501ca3ba200fc64f07f6007c5e78048803f193c1fd807d008e002c46d8315003e02c44eb89a513c1011e00886290c4a011c07b8e2f20ca103c018804d0952182426985a0809b193c00880470df638bc03e8dcd09fe103c07b839d002e18a4312875f009a0c7c47984fa809b004402390651c5e0e7432786fb00fa373427f875f0c5200c420780f7002e18941308211061a01a452585a0808f00441ce865f008e05ac1994047808e193c1fd8049840e370a023c0110c9e197c32885b511b6084c070833307f600a600f820f1e05007e005864f138627244e28c89138d0046005864f0ca2004400f80291b3a36e421583fb1b4e368422985b509fe17c446d86070a82084c6d58ce70216120c01d80968053007c008800b0c9e1944210841d1b86361c2da83fb11b6114c109810b051633ba00fc0111c5e002400f40118016005c119801f04ae09440148ce71a1a011c30885ad1d6e15ec0088bc708a632fc10286970092302c34282a30e56088c69640478466007c01482511a1a193c6dc8275069e35a4371835318ed00a6119801f04a2095c005864f0cbe1084211841d005233bc6c38d131b760fec13a84ff08a608140278b6b0c66011c0a1835318f9011e2a0865100de193c0cf8cc50ab62b8c4948183027500a620e8423084208cc00f82570016005c172864f0ca2184475b85cd00222f1c229820500920c1c05e86310aa208342fd401f80de002c327817707f6114c74f846d040a306a007c46d040a302a005c6290c4a193c328828f001602fc109801f08ce095c1248875017205fa005c28f001600a4119804d008e0124832839d0df6103c00e857b00c62e845d88bc5179a2e3c2298bdd04a211145da8be1088e35245dc800f0d9d018e0249065003a103c37d80f70466193c03f806300fa373427f85551836374466780ab1272069c0c18191075e05f203ec4291b21018e832801d005e03dc32f82510c221d344ca83330156060c2a080f70466005c052807d06020efc399806280fb03dc316807d0ef602c44278cb6814b03dc316885b09720ebc03e84ed0ef602c4427814318dd01fe01e803b19c5018e656835318b9012602380490c220292024cc1b0daa05fa023c25b049e03640238c1b009201fa023c64f0cbe33e460d8d1b1b4e36d436a806303a60f2c6c8841b008e03f206cc24f04b618a4312840f0afe1682026c029009a036412d8dc281b301340058029009e0a3c06c8bd11b3a108c6e18dbb04a20612026c00b0052013c147813901b23a7c014828f0016013c09c8251009a061632784ff09ce00a4147800b009e03bc0c286dd0156006443e418580520a3c005804f01b203bc31486250c9e19442ad852502f61e4c2a880bd045e16a425783ef1132117a026c651167a157c026854306e504e632f91b101da04e41ce816b9db211ca09cc24f04b618a431285a51b4e096c327865f0ca2107c6e684ff0296156c1da817b04fa030e205856a809f193c32f8c110186301c1fd833308ee302c1e984210802013c5d040c3884e306c12d8ba08053002c147864f0052030c09c80f30eee040c1208c0718220b6c21281bb0462305209cc28f001600a40858651024f083c5d8410b8c9e197c0708c110842109c6058c0706660fea070c651048a194421080d9041e339a06cc0ef0cbe0e7476c8473021602ba061cdc31836040c74f8bdd01173b641034029851e38bc045400b8052002c14780c30b6a19441be83bf0632097a061c28f0052022e32882e903ed00a6005828f0052023c04580951b4e0b4432f82510c2216b411b8bc706660382045c029011e193c32f808b1b86369c19983fb1b22109c16d842517ba06ec1188dcc811700a4047864f0cbe1944128825b011611ec0618bd1178a109422b82db17aa20d40dd80d389fe05ec2ad40c39b72025610088c68117023c327865f07f6114c19984771792339c68683d301b2493402c86871886462c04a8cbe80530b44047864f0cbe101c061841d084200a40458d868053049c0148d9081870194203808f0c9e197c06980c30082049c5ee8029049e364468d841b078e074c07ecdcd09fe052c2aa8149076a37446678c85034e03f42708138824f1844070c7e71d6d034e168864f0cbe021c12d8bd108322f14045c3fb08ee0f4c200801b050d021e327865f1b862f7420c8d9107f609d4762804f024d00a6168864f1d8a0a1a005c65f011e193c04383fb066600a400583e301161084069829519f238bc67740d39a7638bc699408b97720a545d8400b8cbe023c327808707f60ccc01480170ca2002c27389250d3600b613885508017022c14783e50c5a193c322865100162cb45288b4f170a12bc2058329023a33040f6854f1d462a645b185dd1289002e045865f0c9e0fec199828f002e18b40b5800b005a034c7698387060a1da2069c64f04ea0fec315878f175e1004457804f1d3e02969128eb6805b19443158315060600b4052400b8c9e0fec328862b013e002c18a8303014b213c11780e11af6102c069400b8c9e0fec32f800b08ee0f4c052400b802e18ac07b800b086a130425585530aaa213c6b9416b8c9e09d41fd83e5051e197c240819500620f4c23b818502d6027c0cc81a1135a0efc276416b851e18b40b541858c9e12743088184832b193c240827507ca0a3c31680590802))) (q (ReplayFast.packedGroup 6 0x13c01d800f0ca22f745e8858d049a2f845d880738be620dc038c16f098d014600785b51d3d013e028803b001e16442cd8dc3009e3762028c00f00a2163474f40518c521894335404f8be6013600482268077003c0058d5d1aa22ef42c884211a95009e67c800b0cbe194415c820e801f009c007800b007601342d685b50af608cc0278bd500a22f1420d82c5179101465d88bd500162ef4327865f07f611b422980fb17423464357849f0d26357c8d580d51bd20b7c5da404f801e00ec02685b5001616b416282330016193c03880731aaa01fc6d0404d97ba33e46e6804d00e500ee013800f0016193c32f804f00be01442da8d5d19f2333c12180e3007602540bb8d91090e122c20780fb11d215ec0058d5d0d0a1a1c395918b1bd21abc68d8c1b05be166c0788e171bb203546da82c3033e1ea204ac00b1aba090c32783fb08da114c26a8c1a80a3009c028804e80fb06fc1d540518466003c005864f0ca2099c1e1825d0b5a18c405e85510b1a164416f805114420dcc2aa8cf51ab2368c6ea803b0756067c09740518ca218ac29283ab036e08bc221852f0e19013e0138bdd0b5a3a1c2aa8bd9009e164416f8bc9001619441e1822f0ece13845d3404f97ba16d4007804980160972013c04f004e139c00583c10c9e2eb477b815b0ca20c4405e40278016194401383bd06f9009e013800f0016099a013c07d0092003c2da8027029a002c162800b078208cc3278651021e041400580511a9602546c140518016025c6a18cb31ac231ac24682cf00a1025e02f8fb50d0a02546b28cbb1b2a123408040958c9e19441fd827508da3b7c0c18fb50d0e462c01d82c718061e0c5f84027804e16d2043c00b1a9635a465f86c31815009e119807d0076013c024800f0016051c1de825d058a043c11280870162009c20e8d651a8e365465d81a5025d009e00583bd0ca2009c621833d1431021e00583bd001e1244316864f0c8a197c328862b07ca0fec13a846108da067439782b9086a02c422a80d10c62047c49880d680fb0124007800b0c9e336c67c8cdf0b6a0b04119807d19ce107467183fb08c211b46758bf5090a17b40d28ca880fb002c162404f809e003c005864f00e201f45ea8d551b42090c03fc41d1b160fec236845309aa305203ec00b0c9e01cc5de8bc117920b04032841b178a0fec230846d08a62f345d084850082037414b85b1034a2eb2039c00b0c9e10a42118d831a960fec236824308a6135460540719762339c2118cf2809f002c024800f009e0b142da4063815a2cda027cbdd1b9a013637d807c809316b45ee8049081e05da024d0530b5a003c67c8d7b1b4e2f7401d800b1aba090c160864f0cbe333c0d28049090a36d45b583d308c2306c1fe8071076901265ee800b1aba038c07f402f90b2084a007c1ef092200a4017800f178a012420380170c9e194405e85510af21dcc2ec8271085901260058d4701c6194400486290c4a193c0bb8d83049a16b413284231a1215ec2e68d8b057e2b741e18cbb0a3e18c405e8551076e284c1b981cd0aaa069c6c6400f8c9e194402d8d0f00922f2402680bf051e0fec0048453001d0126027805b00922f341e5848500162ef4687802f03de18a4312864f0cbe19441fd846708a603ec23680bf056a2e841348bdd049a09945da85cd002e0b7431880bd0aa2284c0d483730882029c0b381d4809f193c1fd8651005e013405f828f0012002c229846d040a2ffc60d824d0b5a2fe42bd8bf1076e0b4a026c05b1b1d012632783d308c2100a023c05b0016193c32f8651042604cc3cf840308da15da017c651001602ca014c64f0ca2005c082401f8c9e1944082401780160f0a008c64f0ca202f42a883f31069002e00f800b00e6002c008821f17b9002e00586510052005c207802f1b4e011c183854d0816117c4f840478ca2030c117402f803e181c2d640178052007c0088017005e096c5da804706260d4c1a78ba703022f02023c0110c9e194405e855107de2f1413a801106a60d3c5d386e3178100be01486290c4a193c32885a510ea346c01783d11b22011c0248307020901260088bdd01e6007c0888353077e1b8c64240478016236c18a80b1047d00a600886290c4a011c014887517ba00740e54047803e004420785b31b4e2f7408180870c12416a00fc0110ca2007c02385b317ba376407981c10036007411580b91a36369c2c082e90239011e008804904a2011a024c01f081e012412d801f001619446d38dd91a3616042b5845f08f10126027801f0022047420781fe803f004400586250cbe15ec024804d0466095c128825b0b5604f45f08bb1176a0e740e98d49179a1b3c8bb82771772013c00f833305460252027c00b0ca202c422e83072135013602480298022194471785b511b6084c0938651042603cc1f18103048200a2024c0110c5218942d087d3009201345ee401f8022193c00f404d81e60452024c011008f093c5ee401f87f60b6c5e240118022197c00f83331db20e7402487970ca2011c1838017061218b41518ed320ca00bc3158baf0c8a02c4427822f15aa1c32024c0110cbe0e7400f83331db211cc832808f008e194405f8062803f011c11980110c9e0fec00f825704a211143a6804d0e460122026c64f07f6007c3a68e0f008e109c16d8dbb0376034c05840499b0e) (q (ReplayFast.packedGroup 6 0x2c5de80050cbe1944236805516d60fe430b8bd108022f342d5858d004e11f40998bb5176203340d18bac805f193c32f83fb08a600045ea803b001e0014005862d0ca200bc23380bf026600c41e982b50b5611dc30a8873016e12842f18588805f2e840058bbd000a17c432f8bb1057200464bf82bf057a2ed422a8bb88003002c3278001005e00ec6aa8d8b07f63b641e8905308a63054233801109aa33ca01dc00f000a002c32f8e870aaa00ea017c001001e002c327803d005e00e46aa402f800200bc01ec0050016197c01dc3f9088a185a017c03d001e000400285f1007637346648605005e373a01dc62b073a15542794001800a17c4005864f00020fec0bb8029084e00f420e8d9d1a96181465f8dab005f0b0c22840298c9e0fec0148177001e00142f8800b005e351c2aa84a70c0a32ec0788d95180e0b0c0354001800200ec005841d1a9600140bb84271b3a18146d582c30be20024005841d1a9600f402d83af003d00ee014864f001e00bc01cc55509fd0006229800b0c9e19440008da11a9600e42368c0b0076081414782970c7a339a01dc00b1a9608cc121804719cd00e632784ff000a002c32f86171a96193c07d800f197e00e46cc83d316d6016423380f91816310c6e085630316090c0434039801e32fc2a08d9d000a002c32f8d4b01c6193c229805f0be210c423e90610c661ce439b83c52256040421f8d690a020852000c64f0cbe03ec02f80050016108401c849d0afa00ec3198daf00621214000804f19dd00060188cc50016354400780050be219440998b6504660e4c00085631add013e662800b1aa2395402f800f000a17c41218fb500021a346b7867b0ac60b8c0038393050e34ca01dccc500163544007864f07a62dac02c8467182203e46248cef0ac6062c2068d6e8073193c21084ff001e00143158dbb093a1184279402982a610a46ed4011848600ec2c88cf8801f002c1e1864f0022014c014800f07f6002c6a38d8d0c9e194465d81a7076e00e461f81470ab21ef46c540398ca202f4004864f007205f40c1804e801f0014007800b0c9e194424e87bd00e613fc6aa40738c9e19440078005093a1ef40088053005200240398107028e362c6e58cc908da3b7c0d383b7182a060c3664073801e001424e8ec080b7038c03a40538022003c002805300b6372c0398da30c9e13fc20e849d07f63632039c00b0c9e1bec27f8d8d093a0f0c05882da80b7014c00884231b461bec2148d8c80a70044039805300b6108c63b405b8df610a4639405380e6004400780050c9e014c640805b09fe107424e83fb18e501ce00780050016197c02984dd09c2016c6d083531a2e1a4410e861480b7193c27f84910016193c328849d078620d417f855080a7002c1e18651045d0046327801117aa15644924011801e0014005864f09fe12741fd8bc507860042028c559048d013e06f8ef0801f003c002800b0cbe185c1fc864f088a013c0248bd4809f193c73f80498ab613fa017cd831b0e10845e24027801639540758bbc801f139c2ab8d18800b009c017800b04ba193c024804f178a09d41fd8005001e2f44075802f176a009c119865f0ca2119c02d803107a20f4c05f8bc908ee20ac152847f1dca2ee45ee8ba50b5a15ec13e81c5033e050c4948ba709c22f62027c00f00922f44002800b0ca210645e48bdd0b5a162c03f4049805e003c0278d130092361c20e8d9d0016197c328862b06a631f41ce8bf31b5e11cc21d83c300a50126007802f009e344c0058e55004e08cc327865f0ca20fec13a8dc30b5a15ec024846700b600c41e980bf08ee20ac1528edf1a6631246d8880d0e49013e0028027046600bc32784270842013c68d8d091a1a0fec76c88a50eb2114c5fc8cd51a3e0b0c2f9897e809f10842138005004e08cc007800b0ca201246de85ad0af6013c6dc858b00e63652027c64f0cbe19441fd827508ce016c452803107a602fc23b882b054a04ec6968c431b6220340b04049804e00bc0244005804e08cc017800f0016193c6a88bbd1a02395400286850e56109c2108d471a96357445287590b5a336c6fc8b92800b002c2138d470c9e10846a583d11db201640024027801e009c02780510b6a370a028c5b51b79009e013804f8b6a2f72013c00f00a216d46e1808b004d00ee01d804f176208f466a404f848608d201dc00b177a336c11c8d00805f002c32f86510076013c2d78c4b005e33e4159820e805f002c32f865103ba00ba027c00b009e00ec2d68266809f0774126803b001618b45b3859d0c86296405885d704b100ee007800b0ca200ec0278bdd17a2163403fcbe100e717cc1e18630809f01cc147804f0076003c005864f0cbe194403f85910b1a093415c8dc1012a371c6ce82c3091a107421187cf1b0e3ed41d783fb031e2dac342855108a60f146d786890a9e10fa04ac651084236ac16185f30f9e0ebc318407f801e013c01d8dc300fe37642cd8e9e80ff08cc31486250b9a02542cf4073809e08cc01d800f00fe01cc2c8859b1b86376404ac0951b7a33e204ac5f30586193c2138d9107f63b64229897f183501ce007807f009e00ec74f858d049a37040398dab0842371a039c64f00e63674246841d1b0e3ed41fd86850d0e114c344918b0d5e30445b58daf08aa0f2c22085b91a6501ce328807280ff) (ReplayFast.packedGroup 6 0x16c0308ae48047016c5728061169e017c5ba852b170a016c57286d122e617441c88b870046026c036406f80b601a4572406d93262c0c02f8b7507c22d3a02fc05b15ca231404c805480b3002448a405580b62b945a78b2d06fe1ee402b874114a214b402c805500be01a44fb8065132629441948b8519822a64035c06b082d017e0348b7500be010c54c406b813a231403584f1078501ae034802f1216172a034c00919e22672032c0250355017e02a805f00c30dfc5dd899280bf1b145a7405b875e015202cc945022e046c67d8b2c80ab25dc01280bc80a7171c000405189ea08ba000c0011509013e0008262809300046d2404780021b5a01ec0010e5100ee0008a0e8073000442e402f800234aa016c0010e8900a600082ae804f0004330401f90862e141978b86802f0004695866107860efc542810905f22d2c8e180050792156c0a58474802b29b40de84fd02a100460008a7f206626bc435400b82be3712002c0050016004401281d110990046004835d00ae256a002c00500221194386400b80161c32009c0010cc500465b1800b148227a40fc8a0916d9002e0058005804a0012003c025000d002e02b802500120d92003c009067100160048996800300043278651002e00b2000c00100220524003800b0cbe001430a80010c2e00440a283970ca235546798c4d067a33241e183b7001f02f422e8a18800b0044000800b0026003c00281490786007c6c5401380223acc00040118022373400a80111902000400985b4802b001c008800b1902000432f86150c2e11a407a80290027094c00a40118022001c000800b0cbe004c0138615005e001c005864f1bb232146ae8dc31b4e0b0c24180610be603ac20c8d9107f6114c66781a31dba0322017c0f50aaa12aa013c0130022001c005864f0cbe003c01c8616801f001c00740138022001c005864f0cbe194474386fb073a15542398617078600ec05882db1b0e36542f986308023004c00880070016197c30a8491000218a4312864f0ca20f0c318837d003e02f403b81db1b22117c1eb859e8027000400880f5072e00a4129802700263a22013c0010016052c1e180511b9500561a98d168027004400080f5072e00a400a8db704a6004a00ac011000203d41cb8029002a16b42f882530466001c005864f005e0f0c0ce8027009e0fea013c03b004e007c603403b8016007c6a34027800e002c01382c31bf2347a013c97f08a605d4013402f8022000407a8397005200542d685f10466001c0058dcf1aaa32046e58c150586123c03081b100d900a6000810303823b6c00d865f00160ae4328800905d20df44a3899d03e601a40e340158002001c314862504a616a40028013802e007c684835318e500460098011000e002c32f86170c56373c6aa85571b9636ec6d085f3050a0e7421a401180223734009c64f0091004620380070016197c30b800f800218942da82530279001e2e6800100de002c3278651000e0f0c00f8551001e13e432a8f050f5614942998a2b0ab5003e00086510016001c1e1837d00f2193c2a8801f002a0044009814b028a157c2ac8563001e36dc0cc822f03fa13ac170818c8027001c00886510c9e002c1e18551002a00041be8079003e067400981490052156c6db800f05c60e0a014c0010026052400881970ca2193c00583c30aa200541be80790ac606e406a82e118c9004e49980118c9e0004328800b000e0f0c1be8551002a01e40098ef11d5e00a42ac85630022350a014c6510c9e002c1e18551003e1734273822f1aea1cf48168dc48027193c00086510016001c1e1837d00ee00a420083c504ea3b7c1eb80270aa202f400f8541186e30a462180e7076e019450c8921065200bc2738149093608bc61181fb03e204fc6cd851f002500be0058651000e0f0c2e686450abe0a6c2488c8f0c6100a600386510c9e002c1e18551002a00041be8079003e351c65d83b71de230fc0a581450ab2158c00740278002193c00f83fb0f36301c65d800b1a8e0004328837d00ee193c1db8ef1124230fc0c38be9192d0056327865f01f631c44b2871e80230ec41db8cb6801f31cc1a88d64800f193c328801706e602f419a8550800b00043278d148003003c0008015037a1c448324001802200040038423085210ac0028029093a367200ac00109ce0552008cd190001001e0008005000e004424e8d188023000432783fb178a082416d400780020014005865f07f2185c5e8841f084a2f243ac8bc48003003c327800117aa00ec5e48007178a106401c8bd0800f0004007864f04ea001c3978ba6800f193c1fd800117aa00ec5e4806500162ef4002865f005e00f4023801108da01545b5861717a210040138053000e0afc15e8bb506ea2ee2003cbb1179a11f4119800b177a00142f8801500b22ee400385ef0cf604345e04059801e114c00285f10c5a0d0c0118a150a762eb42a081a30191005611980050be2002c32f828f0e160acc063819f0029014e327805508020014005865f07f611b430b803d01f6003c32880bf049a02845da856306ae2f02008c047000200bc01e82330c9e0fec5ea800b000a0044027c57d09fd00465d0864f07f6114c0058bbd000a17c432f860508ee0f4c233818f00222ec2023c00117b900f62d98bdc805f000401e8009005d00f62bd864f07f6)))) (q (q (ReplayFast.packedGroup 6 0x1d4033800100f20d9c061413d82b204e4056807500ce070c00080790cfe14143878163027a00dc0558135000a12b43208137006a1a8c17981890772228c1c88269071d04f62ef806682772e54033413980ce19fc3e2854701a104de029893e800b110c0024135887a0012099c43b000904be29a8004825b05cc002412b89760012093c4bd0009047e32b8004823b06dc25b40c59466053a000c0c505e600e406282f3015a171c00080c505e621c44c9800f072a2b5406840c58be2015400f805d1d5210c42b289930a0a16ec33f87c5018a0c942088525015a2bd408840c580ba264c2828005003e1744754843901861724062411580ba0504056411394ee007a088cc6717d62eca087c0ff0185043605e858300b9042e27e829c81ff009407f40b18162070c04e410980120242083c0fd00f104161ac80cc81270d6404941018aca20d41f6885681ff002404540e986b201b2071cdc5017d0296504801e807b002403440039052029405487310006264c287837d06e604ac01e820b04060d340cd80e902e20012052c0031326038c05280c9019a1b1402840a5800608bc1ac80a481c7000c41a8101132603fc071835901a1038e02e800501c619e2080c003003e02fc064805100ba0fb40eb800501ff12d40b981b4814b019c056852b11d901ae3e2866880bb0174052800906b201ac01284ca80c70a340314017851a005a07ec28d1025007e146801e81f70a340d74083851a020a07cc28d075903de146857081eb0a3411040f3851a079a076c28d023903ae14683e881cf0a3448140e5851a20ba071c28d1085038614683f681bf0a3409b40dd851a3bc206dc28d0d05036614688d881af0a345aa40d5851a2a02069c28d169103461468a36819b0a3453440c9851a2b7a063c28d15e1030e1468a2281830a3457c40bf851a2ac205ec28d161102e61468afe816f0a3447340b3851a253a058c28d11ed02b61468a0481570a3451740a5851a2bba051c28d1335028614687fc813f0a344f7409d851a270204dc28d16f9025e1468a6e812b0a345524093851a2482048c28d12d9022e1468982810f0a344f0407f851a263a03cc28d136501de146895080eb0a34483406f851a258a036c28d12f901ae14689a080d30a344c44065851a2ce2030d08d205a2874334405d80ae002402e405f851a027c00f405d851a01745bd89a109960a3446a805f013201641e1405f8c9a46441d3405d851a017c02e84ca80bf0a342a0846316a619341ad89a122e60e4448f80c1171901760128009134101661468025062a0154183805b003e07e402c80630c9a017443183d9012101761468025062a0154183805b003e07e402c806309ce0fbc2bc87730bce224c00b809080b70a344fe85d113f501661468025060e0c5402a864d0f721a74031801f00b20c442628d790acd0166146801f0c9a1ee43a09087060e01641468585003d01662b383ef03f2200202ac28305e5014e25a800480832a2c002400380061b6201ec0a903361724013896704e500060008004807710d400240379e4e0012014c34b06ed000e1e180370cae001401d80a9007a010401491230005010601b8eb1007500f617e865923b20efa01dc65d0cb2250c4b38198806f18ec6788bbf07860aa410b81988053195c32c912316960032011c91319e200440118009090d008e489801107f6015c6788541051e060c1d780230b6a3d9c6c981c9004e1b0435f9151231600a475f80db0126010401b8f8b18f6390a014cd93020600a41568e431f163ed47e240238092136c081827a802f007c00480170046218c489801119e2139c4c189a113120e144c74023802e0cec01180a30aa1008e19d8017004600e4318801f051e00240c1803b09ce08bc1f78013106a1f5424a85610e861c842ba83db085d00ee00b8023127631c401d886b0b9202a40b681730dbe029c18486ba80770cec00b8023007218c400f883507e600ec41a84bf045e0fec24a84eb1ff100ee00b802300722f1c0118017007207ac40b40238676044c2a8884f06760d6400b801f07de008c318838115dd008e024805300ba448c09a4017802e007c01184e70231008e19d8023033a055c04f80ec8047218c0958551045e13ac08c40178046005c01d855f0ab214d40dc86370332102462f822d026a009a01dc33b002e0e9442781130aa2007c1f7803b004e257c6b3403b803e0cec00b81130aa20fbc11784af09ce213c32e803d00a9008e19d80170226154400f884f074a008c1f7803b0cba016401ec33b007a18c41c08dbe80b308bc25784e700ab1f6441a403b804e00ec09a8b791acd008e00b83a50226157c0118001004e00ec31b8c5f0269008e00b8551045e13ac1f789e31f9d005e17c83bf10c606fc0db88850616005c2b6855a803f016c572801f00be008c034805910c60efc18582f9039e005a011c055000a2514011801f1532193463f405580c2015402f406180be016c57288c50131017e5a78b75003e2a64011864d0d89008e0328a50803f01bc0308a5100b62b9400f894500d6010a00fc05f169e008c00284b310922e14036801f064e01ce820844f0da101b60308a51004600145968b4f0966146200fc05f169e008c00284b310922e14036801f20860594581406d88b229b2030c02300de0cc44e98a7d20ea064c09681de80bf) (q (ReplayFast.packedGroup 6 0x1e0048007000a242c00840199abe0072008c011000a001c438801300d2007c1078019016900460098005000e21c4166800d008a01ba003c0110016001c04d80650c96141c2f380d717a6045c53e80f28023004400982f28023019400880070136192c28385e701ca2f4c06b40118036001400880e08027015c00240078036001c179800500ca007c03180b300420254009807100ba0fbc3e8402180c6035c179832b074233c427580fa803701340028cf100ca192c05e85070bce146c3378005000e0bcc1f5801b012a007c03880b50bd200345f2401b801602cc01080d6800b001407a802d007a00ec00d80dd07aa014201dc05d007a1744016864b000a0094036803f00760f7404e403f8ba2331c066403d805a00fc32588f4805b00f42a8401b8016143c002801b0c9a00b402480c6805b0d6400dc02d0016006c0564049874e00fe2e8805c805b00fc01680ff004a00243e6806903de334c00f402d86de00fc1d2850f000a009401680df063a35043808159036500b6054801f06fe0204380867502b200b40cd8341177d00fe000800f12821ecc8cc902706de039a002c0050aa200fc002804906da0342024c359003e00140078049019a00fc4a087b32332143c1be86ff04d241ac00f81ef03f221e404e4049800a003c01c801f00160122022c20f008900fe00c8551000b009400480eb004a0024036800500ee01a432583990a3619d401f8123012100fe19689ed00b90016012800900d2192c0368399014200e42e3804b0122007c01f808311be45cc3808c7f0a4a05640958004810702a4094819b02b21c0201fc025007e022c04283f30cea31d4134906b03de1f3426b40218236008203ec1790265018e00b82f280bf143400f4059820a02b2021c039181e00e418683c3007300e401dc05d01ea174400f85650c9201640128001209e1ecc3dc8ea90da216ec81684310a4a0444021864100fa00ea02cc01f0aca192428287b30a6216ec81680590002406c07440598662044201ec02500790126194833b0c9a0d643dc809d01ba421c66640478c3e0492022c64d1151010e30f8327022100a6033849905e5008e0078023158a00a2019c01f00e2227c179401b804a0422005c01b0016010a011c399001d006e011801a803b2e5c2ac401b803e002c08c84e7006604b400d86410266112c00e8044803704b42e0801b008b20140cc40338066005c0874033802e00cc0688025001201fa019c05d0872007c2b2864908e2211419387570b76326413481ac8047017c005c05d008e00cc011804517de0e44096816d0cb2012400f876919fa016400584390ba22ecc876850c8017159404180c1017e030c3e3800b09661c7404580250001016602380450cb201241c8812d02b217e406b40458066011402c84ad0d2901660198023008e04b40ac86590092007c02c8387064e004c02e86490aca1a843aa87c72062020a02cc047025a056432c8049003e09a402e8565002601643c285bb0c4e1f2481880c10a9202f2022c045070e09a413f801f0cb200cc0248023008e04b4031805d02da056422d8649116215943248a5d134e10c406180a70175018e02e85650c9212c40328063151a16ec3e486650a062972022c0450065020e06180e280fb1a84259805080b316fc64c80c2808f06640198047008b0cc4022404780660e341529075008b005c0004033808e007c02e8565015e04b4324807d0722011402c81330a4a032c25686410256049c0f0803303ca0ca4000404580fa02bc09680450e12023426c407d808a02bc09688e301050116057812d005e011403e838a808b02bc096804500fb0a9c0cc404587220174096838d0c8218d431f8133000a10c4364807d0512011416f85a901d902be01c805d008e03bc057809b017a10e400f85650c92033c310832719fe0e2431383910f962932077c047015e017407780b910c2034a077c05d003e159432485130182144c2f884b3021a1f143bf92510d6a319a057c159007202bc04d80470172017406d821a815f00e40ac801f0c9202bc000805d0aca011c02e8329019e144c2e889110181033e05e843908e2035a057c03902b2004c02e80cf0f8a1d4c90280af0181033e2948293064a015c06340af8872264442280d281071c240cc84d914020e2a03ec07d071501660968134805b033c1bd886a804312bc266401987de007a00ac08300f100360068025002a0f0c1df8391128201641d3400d802a003402b800901f202da006c117033a31c40118197004200b42ad80f1022a047407790fd215e003400c80af014e0b540818278822b045c0ce802d0ab6065c07790fd045103be08b819d005a156c011802708de164a016c17b022e00840cb819d0046040c07791cd131a078c13583550b720172010c11700420f0c0cb81b918e2137a010c117032e008c0ce855b1272008400c83c3005a203c006401594da045c55080150a7d03be1e1802701de0ab428e40c38ba202f2047c0530899020e02a8114806b014c01d4029800200a400f80350106030c1f68d030922156a01ac0350f6640b402a8dc4806b38a4014c3af00ea019c0e18139015a04f409f867f0a361ecc3f087630cb6423408b80090f6e023c09d8029006a14a4574894b0b86139c15880aa806b17140338035007611dc09b87b48277000409d8078827f) (ReplayFast.packedGroup 5 0x7c005833b0052004a017c7b90d3e138a014c649072a00a41fa8ad5010d00a6006800500a615bc1f281f501f9009e00b800b001a0144064801d013a143c00f80050c921a941a687c500a60b2a00ec00d0016001c2e4850f074a1cd401340078052002c00f8649000a007400480010ff2001a004c005001a0024005801f0c920094062897101221b14051401d80520034005850f003e0cec00b801c8053001400c801f001a101c00a80130072041c011802900a600bc45c856500b900be00f86490032008c3dc861f0c421c72016c6490f72421c27e8aa1082a045c1f28047067d008e006801f0c92008a014c00d003208bc29784b3003e0ca4324807300b900560068019045e0dbc2878029002a0bbc0494029801a0dbc1d2850f000a0064117801f004213f40148525006e1e641d14029801a143c089806a8043003400ec22f0c9224741b94019800a00340048025213204c44b8809110a20064029808f155e139c07b8bcb0145006e006850e803301fc17780b68027003402c401186e600360068011001a001400c802f0026014c08f84fd17861054235804f000a003400c80131786014c27e8415115e04cc044802f14da04bc1e0839f0b4e01ea00cc0050026003427e8a6d025e092a008ccf1000a00240084015896602b403a852f03b1004e002800d09fa00641df401181420262006c057001a004c00880d101a6193417640118026003406d801100ae005432686bc802b019c01484ef1da1004e00680db0026004402b8095015a07a406a849909de152c31c8280801b004c0088057001a006c02e8015065200741f28883003d0076002864d0a3619bc02e80530082045c19f812100fa10c400f8ea903f2016a00dc00500a615bc1f2802d003d003600f805700021934009801b001a0fb4016401b823e2a0c002401380ba015c00980010022006c06c8042803719343d98523000a1744368852501b600d4218805e8027015c008801f1326007428d866f0036045c01980210932004a00dc057003e264c00d83e5005b220c02e402180ae264c008851b0cde007c0198499191e0bec02a401b8f6600142098041095a006a00ec00500ce027c0fc87df05f613dc3d983e5022e187420980410037190406d8060802711240434011921601744388057041e0292006c0c101721b1404b400781a2019c36280ac800b004c00880d1003600444a080070be219fc3c68079003a01bc17580ab000a0f542fe800d00510076002802500220344055801d001a0f5200ec01101a2001c2f8894100ce19fc29587c500aa199200dc0050022015c00040118c9a19fc3e28005000e0efc1c88bb300b9))) (q (ReplayFast.packedGroup 3 0x7c324800d00ce01d400780d109de1e72000c00b002600540008026802b000c00c401386760034005801f0a1e0082005c00d001600e41d28003001a002c01c801d20ca005c0098007004a006c2da8fda80270054009401d800a00c4015810a802f29ac002400b8006006400f800b0006008c0fc80050c9200b402e8005001a08bc27e80530a5e0cbc31885c5093a242428b83df04d9002e00681068007007400187f90009000e00580050006005c0ae8027800e003400780d1015a019c07385470a5613bc3e287c70e061a7c6c09024802f001416c80008007003400b80270676001400f805d0052000c0b480f48053) (q (ReplayFast.packedGroup 2 0x40402e4001800e007c324800d0016000400180510d5600ba001c01506b2003a000c01f0002000c1e681ef14120172001c00d0016007c324867f0e960044001822f09de1dc2001c0030016003400780110126001400680010072014c0058003000e007c05881c300a21aac2958c451b0222e2007c00b0006) (ReplayFast.packedGroup 0 0xd0006000400c837c800300240004003804a00060068001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38599 : (runProg 6 (evenMask 217) (s38599,get4 s38599 0) p38599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h110 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4200,(R Z7813 u52 52),(R u1 Z4 1)⟩,⟨Z890,(R Z5334 u114 114),Z890,Z890⟩,⟨(R (R Z1762 u100 100) u114 114),Z6060,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2907,Z6763,Z2907,Z2907⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4566 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,(R (R Z5557 u107 107) u124 124),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6218,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),Z4945,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1213,(R (R Z5739 u114 114) u117 117),Z1213,Z1213⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨Z3589,(R Z7213 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z651,(R Z5142 u114 114),Z651,Z651⟩,⟨Z1485,(R (R Z5855 u114 114) u124 124),Z1485,Z1485⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3805,Z7516,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4262,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z926 27),(R Z5369 u117 117),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u36 Z1825 36),Z6100,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,Z4630,Z289,Z289⟩,⟨Z1103,(R Z5581 u117 117),Z1103,Z1103⟩,⟨Z2072,Z6280,Z2072,Z2072⟩,⟨Z3388,Z6953,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z470 76),(R Z4989 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,(R Z5770 u117 117),Z1232,Z1232⟩,⟨(R Z2346 u110 110),Z6448,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3653,(R Z7288 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5188 u117 117) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1582,Z5954,Z1582,Z1582⟩,⟨Z2661,Z6638,Z2661,Z2661⟩,⟨Z3854,Z7607,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z981 28),(R Z5395 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1894,Z6140,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6859,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4686 u114 114) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5615 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2138,(R Z6324 u80 80),Z2138,Z2138⟩,⟨Z3471,Z7016,Z3471,Z3471⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5043 u114 114) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,(R (R Z5794 u107 107) u124 124),Z1322,Z1322⟩,⟨Z2454,Z6497,Z2454,Z2454⟩,⟨Z3710,Z7377,Z3710,Z3710⟩⟩,⟨⟨(R Z754 u80 80),(R Z5245 u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5994,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6680,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,Z7698,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4447 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,(R Z5515 u114 114),Z1019,Z1019⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6887,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4910,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5639 u114 114) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨Z3528,Z7089,Z3528,Z3528⟩⟩,⟨⟨Z615,Z5085,Z615,Z615⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5825 u114 114),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨Z2507,Z6530,Z2507,Z2507⟩,⟨Z3758,(R Z7463 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5283 u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6026,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2840 63),Z6717,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4114 u124 124),(R Z7785 u52 52),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4216,Z7823,(R u1 Z13 1)⟩,⟨Z901,Z5342,Z901,Z901⟩,⟨(R u36 Z1771 36),Z6072,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2914,(R Z6780 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5562 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3353,Z6929,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4966,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1220,(R Z5750 u124 124),Z1220,Z1220⟩,⟨Z2313,Z6418,Z2313,Z2313⟩,⟨Z3595,(R Z7225 u52 52),Z3595,Z3595⟩⟩,⟨⟨Z657,(R Z5155 u124 124),Z657,Z657⟩,⟨(R Z1496 u94 94),(R (R Z5864 u117 117) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2644,Z6612,Z2644,Z2644⟩,⟨Z3823,(R Z7537 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4286,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z5376 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u36 Z1833 36),(R Z6110 u80 80),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2951 121),Z6823,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z293,(R Z4635 u117 117),Z293,Z293⟩,⟨Z1114,Z5600,Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6294 u80 80),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z478 76),(R Z5017 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5775 u114 114) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u63 Z2404 63),Z6462,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3663,(R Z7303 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z5964,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2665,(R Z6648 u52 52),Z2665,Z2665⟩,⟨Z3861,(R Z7628 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4396,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R Z5401 u124 124),Z997,Z997⟩,⟨(R Z1919 u103 103),Z6150,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4698,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5620 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),(R Z6334 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3489,Z7026,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z581 76),(R Z5049 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5800 u107 107) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2472,Z6504,Z2472,Z2472⟩,⟨Z3716,(R Z7398 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R Z781 u12 12),(R Z5266 u124 124),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2818 126),Z6688,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,Z7769,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5519 u124 124),Z1023,Z1023⟩,⟨Z1960,Z6188,Z1960,Z1960⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6892,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4921,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5644,Z1193,Z1193⟩,⟨Z2243,Z6376,Z2243,Z2243⟩,⟨Z3545,Z7112,Z3545,Z3545⟩⟩,⟨⟨Z623,Z5108,Z623,Z623⟩,⟨(R u28 Z1409 28),(R Z5830 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2516 57),Z6574,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3763,(R Z7483 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R Z5290 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,Z6034,Z1720,Z1720⟩,⟨(R (R Z2874 u103 103) u117 117),Z6725,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4126,Z7791,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4227,Z7834,(R u1 Z17 1)⟩,⟨Z911,(R Z5346 u114 114),Z911,Z911⟩,⟨(R (R Z1814 u100 100) u103 103),Z6082,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2923,(R (R Z6791 u52 52) u80 80),Z2923,Z2923⟩⟩,⟨⟨Z267,(R Z4590 u107 107),Z267,Z267⟩,⟨Z1077,(R Z5568 u117 117),Z1077,Z1077⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨Z3373,(R Z6939 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R Z4973 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5758 u107 107),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6428,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3619,Z7260,Z3619,Z3619⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5165,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5886,Z1553,Z1553⟩,⟨Z2649,(R Z6622 u52 52),Z2649,Z2649⟩,⟨Z3829,Z7582,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4299 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z5383 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6837 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z297,(R Z4659 u117 117),Z297,Z297⟩,⟨(R Z1123 u94 94),(R Z5606 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6304 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z482 76),Z5031,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5780,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2415 63),Z6472,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3675,Z7320,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),(R Z5204 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1611 28),Z5974,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6656,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3868,(R Z7658 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R (R Z5406 u114 114) u124 124),Z1003,Z1003⟩,⟨(R (R Z1923 u103 103) u117 117),Z6160,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6876 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4711 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5625,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,(R (R Z6344 u52 52) u80 80),Z2177,Z2177⟩,⟨Z3501,Z7064,Z3501,Z3501⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5071 u124 124),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5809 u107 107) u124 124),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2479 u64 64),Z6514,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3733,(R Z7411 u80 80),Z3733,Z3733⟩⟩,⟨⟨Z811,Z5272,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6010,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2827 63),(R Z6702 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3947,(R Z7774 u52 52),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4528,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1032,Z5544,Z1032,Z1032⟩,⟨Z1969,Z6200,Z1969,Z1969⟩,⟨Z3321,Z6896,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z364 71),Z4929,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1201,(R Z5650 u124 124),Z1201,Z1201⟩,⟨Z2248,Z6384,Z2248,Z2248⟩,⟨Z3550,Z7164,Z3550,Z3550⟩⟩,⟨⟨Z632,(R Z5118 u107 107),Z632,Z632⟩,⟨Z1459,(R (R Z5839 u114 114) u117 117),Z1459,Z1459⟩,⟨(R (R Z2581 u52 52) u54 54),Z6584,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3780,Z7493,Z3780,Z3780⟩⟩,⟨⟨Z873,(R Z5298 u114 114),Z873,Z873⟩,⟨(R u36 Z1728 36),(R Z6042 u80 80),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2878,(R Z6746 u52 52),Z2878,Z2878⟩,⟨Z4150,Z7798,Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R Z5350 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z1819 36),Z6092,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2929 u128 128),(R Z6804 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z284,(R Z4610 u107 107),Z284,Z284⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5575 u114 114) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z2047 36),Z6264,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3382,(R Z6943 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z457,(R Z4982 u107 107),Z457,Z457⟩,⟨Z1228,(R Z5764 u117 117),Z1228,Z1228⟩,⟨Z2336,Z6440,Z2336,Z2336⟩,⟨Z3645,Z7264,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5174 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5918,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2657,Z6630,Z2657,Z2657⟩,⟨Z3833,Z7599,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4307 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5390,Z973,Z973⟩,⟨Z1879,Z6128,Z1879,Z1879⟩,⟨(R u121 Z2959 121),(R Z6854 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4679 u114 114) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u94 94),(R Z5611 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6316 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩,⟨⟨Z486,(R Z5038 u117 117),Z486,Z486⟩,⟨(R u121 Z1280 121),(R Z5786 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6484,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩,⟨⟨(R u71 Z746 71),(R Z5231 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5982,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3876,(R Z7671 u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4434 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1012,Z5511,Z1012,Z1012⟩,⟨(R (R Z1945 u46 46) u54 54),Z6168,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6883 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4724 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5630 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u110 110),Z6356,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3519,(R Z7075 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5079 u107 107),Z599,Z599⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5819 u117 117),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6522,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3739,(R Z7437 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z828 1),(R Z5277 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),Z6018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2833 63),(R Z6710 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4098 u114 114),Z7779,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4548 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1047,Z5548,Z1047,Z1047⟩,⟨(R Z1975 u110 110),Z6208,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩,⟨⟨(R Z386 u80 80),Z4941,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1207,(R (R Z5723 u107 107) u124 124),Z1207,Z1207⟩,⟨(R u36 Z2256 36),(R Z6394 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3568,Z7206,Z3568,Z3568⟩⟩,⟨⟨Z646,(R Z5123 u117 117),Z646,Z646⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5847 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6592,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3786,(R Z7499 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z882,(R Z5305 u124 124),Z882,Z882⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨(R (R Z2902 u54 54) u64 64),Z6756,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4182 u124 124),Z7808,(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4203,(R Z7815 u52 52),(R u1 Z5 1)⟩,⟨Z891,(R Z5336 u117 117),Z891,Z891⟩,⟨(R Z1763 u114 114),Z6066,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2908,(R Z6764 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4567 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,Z5559,Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z6224,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3341,Z6925,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z404 1),(R Z4946 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1215,(R (R Z5741 u114 114) u124 124),Z1215,Z1215⟩,⟨Z2306,Z6408,Z2306,Z2306⟩,⟨Z3591,Z7218,Z3591,Z3591⟩⟩,⟨⟨Z652,(R Z5146 u124 124),Z652,Z652⟩,⟨Z1487,(R (R Z5857 u114 114) u117 117),Z1487,Z1487⟩,⟨(R (R Z2634 u52 52) u59 59),Z6602,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3806,(R Z7520 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4263,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5371 u124 124),Z940,Z940⟩,⟨(R u36 Z1827 36),Z6102,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6812,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z290,Z4632,Z290,Z290⟩,⟨Z1105,(R (R Z5582 u117 117) u124 124),Z1105,Z1105⟩,⟨Z2076,Z6284,Z2076,Z2076⟩,⟨Z3390,Z6954,Z3390,Z3390⟩⟩,⟨⟨Z472,(R Z5008 u117 117),Z472,Z472⟩,⟨Z1233,Z5771,Z1233,Z1233⟩,⟨Z2347,Z6452,Z2347,Z2347⟩,⟨Z3656,(R Z7292 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),(R Z5190 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u91 91),Z5956,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2662,Z6642,Z2662,Z2662⟩,⟨Z3858,Z7613,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4390,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z5397 u114 114),Z982,Z982⟩,⟨Z1895,Z6142,Z1895,Z1895⟩,⟨(R u121 Z2964 121),(R Z6861 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4687 u114 114) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5617 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,(R Z6328 u80 80),Z2145,Z2145⟩,⟨Z3472,Z7022,Z3472,Z3472⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5044 u114 114),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5796 u107 107) u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2459,Z6498,Z2459,Z2459⟩,⟨Z3712,Z7387,Z3712,Z3712⟩⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5996,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6682 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z7703 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z5516,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1953,Z6180,Z1953,Z1953⟩,⟨(R u63 Z3231 63),Z6888,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4913,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5640 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u59 59),Z6370,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3531,(R Z7093 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z618,(R Z5086 u124 124),Z618,Z618⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5826 u114 114) u124 124),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R Z7464 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),Z5285,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6028,Z1706,Z1706⟩,⟨Z2858,Z6718,Z2858,Z2858⟩,⟨(R Z4115 u124 124),Z7787,(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4220 u107 107),(R Z7825 u52 52),(R u1 Z14 1)⟩,⟨Z902,(R Z5343 u107 107),Z902,Z902⟩,⟨(R u36 Z1773 36),Z6074,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2916,(R Z6785 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4578,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u117 117),Z5563,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6236 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3355,Z6931,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),Z4968,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,(R Z5754 u107 107),Z1221,Z1221⟩,⟨(R (R Z2316 u46 46) u61 61),Z6420,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,(R Z7246 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z663,(R Z5158 u107 107),Z663,Z663⟩,⟨(R Z1497 u94 94),(R Z5866 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,Z6614,Z2645,Z2645⟩,⟨Z3826,(R Z7544 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4290 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z5378 u117 117),Z966,Z966⟩,⟨(R u36 Z1836 36),(R Z6112 u80 80),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2952 121),(R Z6827 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z294,(R Z4636 u117 117),Z294,Z294⟩,⟨Z1115,Z5601,Z1115,Z1115⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6296 u80 80),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3425,(R Z6969 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5025 u107 107) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),(R Z5776 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2407 63),Z6464,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3666,(R Z7304 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R Z5199 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5968,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2699,Z6650,Z2699,Z2699⟩,⟨Z3862,(R Z7632 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4399 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R Z5403 u114 114),Z999,Z999⟩,⟨(R (R Z1920 u103 103) u117 117),Z6152,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6868,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4703 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,(R Z6338 u80 80),Z2160,Z2160⟩,⟨Z3493,(R Z7029 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z587 76),(R Z5051 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R u27 Z1342 27) 28),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6506,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3718,(R Z7399 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z782,(R Z5268 u107 107),Z782,Z782⟩,⟨(R u1 Z1672 1),Z6004,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6690,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3885,Z7770,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4462 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z5537,Z1025,Z1025⟩,⟨Z1962,Z6190,Z1962,Z1962⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),Z4926,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R Z5645 u124 124),Z1195,Z1195⟩,⟨(R u36 Z2244 36),Z6378,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3546,Z7142,Z3546,Z3546⟩⟩,⟨⟨Z625,(R Z5111 u117 117),Z625,Z625⟩,⟨(R u28 Z1412 28),(R Z5832 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u57 Z2518 57),Z6576,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R (R Z7488 u52 52) u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z856 65),(R Z5292 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1723 36),Z6036,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6726,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4138,(R Z7792 u52 52),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4231 u114 114),(R Z7844 u52 52),(R u1 Z18 1)⟩,⟨(R Z912 u114 114),Z5347,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6084,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2925 u128 128),Z6793,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z268,(R Z4594 u107 107),Z268,Z268⟩,⟨Z1079,(R Z5570 u124 124),Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z6252,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3375,(R Z6940 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z4975 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1225,(R (R Z5759 u107 107) u124 124),Z1225,Z1225⟩,⟨(R Z2321 u61 61),Z6430,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3620,Z7261,Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z5168 u117 117),Z683,Z683⟩,⟨(R u27 Z1554 27),Z5898,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2652,(R Z6624 u52 52),Z2652,Z2652⟩,⟨Z3830,(R Z7586 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4304,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5384 u107 107) u114 114),Z970,Z970⟩,⟨Z1873,Z6120,Z1873,Z1873⟩,⟨(R u121 Z2956 121),Z6848,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R Z4666 u124 124),Z298,Z298⟩,⟨(R Z1124 u94 94),(R Z5608 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6306 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,Z6977,Z3446,Z3446⟩⟩,⟨⟨Z483,(R Z5032 u117 117),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5781 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2423,Z6474,Z2423,Z2423⟩,⟨Z3677,Z7326,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),(R Z5206 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1612 28),Z5976,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6664,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z3873,Z7659,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4414 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,(R Z5410 u124 124),Z1006,Z1006⟩,⟨Z1924,(R Z6162 u52 52),Z1924,Z1924⟩,⟨(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),Z6877,(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127),(R (R (R (R Z3069 u91 91) u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4715 u117 117) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5626 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u110 110),(R Z6348 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3503,(R Z7071 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5075,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R (R Z5812 u107 107) u117 117) u124 124),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6516,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3735,(R Z7417 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z5273 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,(R Z6704 u52 52),Z2828,Z2828⟩,⟨(R Z3951 u114 114),Z7775,(R Z3951 u114 114),(R Z3951 u114 114)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4531 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1038,(R Z5545 u114 114),Z1038,Z1038⟩,⟨(R Z1971 u110 110),Z6202,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R Z4931 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R Z5711 u114 114),Z1203,Z1203⟩,⟨(R u36 Z2250 36),Z6386,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3563,Z7175,Z3563,Z3563⟩⟩,⟨⟨Z635,Z5119,Z635,Z635⟩,⟨Z1461,(R Z5840 u114 114),Z1461,Z1461⟩,⟨(R (R Z2582 u52 52) u54 54),Z6586,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3782,Z7494,Z3782,Z3782⟩⟩,⟨⟨Z875,(R (R Z5299 u114 114) u117 117),Z875,Z875⟩,⟨Z1729,(R Z6044 u80 80),Z1729,Z1729⟩,⟨Z2888,Z6748,Z2888,Z2888⟩,⟨(R Z4154 u107 107),Z7799,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z916 u114 114),Z5363,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1820 36),(R Z6094 u52 52),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2930 u128 128),Z6807,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z286,(R (R Z4614 u107 107) u124 124),Z286,Z286⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5577 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2054,Z6268,Z2054,Z2054⟩,⟨Z3384,(R (R Z6944 u52 52) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z459,Z4983,Z459,Z459⟩,⟨Z1229,Z5765,Z1229,Z1229⟩,⟨(R Z2342 u110 110),(R Z6442 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5176 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5930,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2658,Z6632,Z2658,Z2658⟩,⟨Z3835,Z7601,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4308 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),(R Z5391 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1885,Z6134,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z6855,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4682 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5612,Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6318 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,Z7003,Z3458,Z3458⟩⟩,⟨⟨Z491,Z5039,Z491,Z491⟩,⟨Z1288,(R (R Z5790 u107 107) u114 114),Z1288,Z1288⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6486 u52 52),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3696,Z7338,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),Z5237,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5984,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2738,Z6674,Z2738,Z2738⟩,⟨Z3877,Z7673,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4436 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1015,(R Z5512 u107 107),Z1015,Z1015⟩,⟨(R (R Z1948 u46 46) u54 54),Z6172,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6884,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4904,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z5632 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6358,Z2194,Z2194⟩,⟨Z3521,(R Z7077 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z605,Z5080,Z605,Z605⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5820,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6524,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3741,(R Z7453 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z830 1),(R Z5278 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1700 65),Z6020,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2836 63),(R Z6712 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4099 u114 114),(R Z7780 u52 52),(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4554 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5549 u124 124),Z1049,Z1049⟩,⟨(R Z1976 u110 110),Z6212,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3326,(R Z6902 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4942,Z387,Z387⟩,⟨Z1209,Z5725,Z1209,Z1209⟩,⟨(R u36 Z2259 36),(R Z6396 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3570,Z7207,Z3570,Z3570⟩⟩,⟨⟨Z647,Z5124,Z647,Z647⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5848 u117 117) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,(R Z6594 u52 52),Z2613,Z2613⟩,⟨Z3789,Z7506,Z3789,Z3789⟩⟩,⟨⟨Z884,(R (R Z5308 u117 117) u124 124),Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),Z6052,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6757,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨(R Z4183 u124 124),Z7809,(R Z4183 u124 124),(R Z4183 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4214,(R Z7817 u52 52),(R u1 Z6 1)⟩,⟨Z892,(R Z5338 u124 124),Z892,Z892⟩,⟨(R (R Z1764 u100 100) u114 114),Z6068,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2910,(R Z6777 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z5560 u114 114),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z6226 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z6926,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R Z4948 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,(R Z5745 u124 124),Z1217,Z1217⟩,⟨Z2308,Z6414,Z2308,Z2308⟩,⟨Z3593,Z7223,Z3593,Z3593⟩⟩,⟨⟨Z653,Z5150,Z653,Z653⟩,⟨Z1490,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1490,Z1490⟩,⟨Z2640,Z6604,Z2640,Z2640⟩,⟨Z3808,Z7531,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4274,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z5374,Z947,Z947⟩,⟨(R u36 Z1829 36),Z6104,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2949 121),Z6813,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R Z4633 u117 117),Z291,Z291⟩,⟨Z1108,(R Z5584 u124 124),Z1108,Z1108⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6288 u52 52),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3413,(R Z6957 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z476,(R Z5010 u124 124),Z476,Z476⟩,⟨Z1234,(R Z5772 u124 124),Z1234,Z1234⟩,⟨Z2401,Z6457,Z2401,Z2401⟩,⟨Z3658,(R Z7294 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z713 7),Z5195,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5958,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2663,Z6644,Z2663,Z2663⟩,⟨Z3859,(R Z7621 u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4392,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z984 28),(R Z5399 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1897,Z6144,Z1897,Z1897⟩,⟨Z2965,Z6864,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4688 u114 114) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5618 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z6330 u80 80),Z2151,Z2151⟩,⟨Z3473,Z7024,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5045 u114 114) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5798 u107 107) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2461,Z6500,Z2461,Z2461⟩,⟨Z3713,(R Z7390 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R Z779 u12 12),(R Z5262 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R u126 Z2812 126),(R Z6684 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3882,(R Z7710 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4453 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5517 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6889,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4915 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5641 u114 114) u124 124),Z1182,Z1182⟩,⟨(R Z2212 u59 59),Z6372,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3533,Z7101,Z3533,Z3533⟩⟩,⟨⟨Z620,Z5102,Z620,Z620⟩,⟨(R u28 Z1405 28),(R Z5828 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u57 Z2512 57),Z6570,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R Z7465 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6723,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4116 u124 124),(R Z7789 u52 52),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4221,(R Z7828 u52 52),(R u1 Z15 1)⟩,⟨Z904,Z5344,Z904,Z904⟩,⟨Z1791,Z6076,Z1791,Z1791⟩,⟨Z2917,(R Z6786 u80 80),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4582 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5564 u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,(R Z6933 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),Z4971,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,(R (R Z5755 u107 107) u114 114),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z6422,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z7257,Z3613,Z3613⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5161 u107 107) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1498 u94 94),(R (R Z5869 u117 117) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2646,Z6618,Z2646,Z2646⟩,⟨Z3827,(R Z7564 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4291 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),Z5379,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6114,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2953 121),Z6828,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z295,(R Z4643 u124 124),Z295,Z295⟩,⟨Z1118,(R Z5602 u114 114),Z1118,Z1118⟩,⟨Z2083,(R Z6298 u80 80),Z2083,Z2083⟩,⟨Z3427,Z6974,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5027 u107 107) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5777 u114 114) u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 Z2409 63),Z6466,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3670,Z7307,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),Z5201,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5970 u80 80),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6652,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨Z3863,Z7652,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4405 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R (R Z5404 u114 114) u117 117),Z1000,Z1000⟩,⟨(R (R Z1921 u103 103) u117 117),Z6154,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6872 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4704 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5622 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z6340 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3498,Z7031,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z5052 u117 117) u124 124),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R (R Z5804 u107 107) u114 114),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6508,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R Z7405 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z783 u12 12),Z5270,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1677 1),Z6006,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2825,(R Z6694 u52 52),Z2825,Z2825⟩,⟨Z3899,Z7771,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4463 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,(R Z5538 u117 117),Z1027,Z1027⟩,⟨Z1963,Z6192,Z1963,Z1963⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),Z4927,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z5647 u117 117),Z1197,Z1197⟩,⟨Z2245,Z6380,Z2245,Z2245⟩,⟨Z3547,Z7148,Z3547,Z3547⟩⟩,⟨⟨Z628,(R Z5113 u124 124),Z628,Z628⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5833 u117 117) u124 124),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u121 Z2547 121),Z6580,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7490,Z3776,Z3776⟩⟩,⟨⟨Z859,(R Z5294 u117 117),Z859,Z859⟩,⟨(R u36 Z1724 36),Z6038,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6729 u52 52),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4139,Z7793,Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4232 u114 114),(R Z7851 u52 52),(R u65 Z19 65)⟩,⟨(R Z913 u114 114),(R Z5348 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6086,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R Z2926 u128 128),Z6795,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z269,(R Z4602 u107 107),Z269,Z269⟩,⟨Z1082,(R (R Z5573 u114 114) u117 117),Z1082,Z1082⟩,⟨(R u36 Z2042 36),Z6260,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3378,(R Z6941 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z436,Z4976,Z436,Z436⟩,⟨Z1226,Z5761,Z1226,Z1226⟩,⟨Z2332,Z6432,Z2332,Z2332⟩,⟨Z3642,Z7262,Z3642,Z3642⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5169,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u63 Z1557 63),Z5906,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2655,Z6626,Z2655,Z2655⟩,⟨Z3831,Z7597,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z35,(R Z4305 u124 124),Z35,Z35⟩,⟨Z971,(R (R Z5386 u107 107) u117 117),Z971,Z971⟩,⟨Z1876,Z6124,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z6849,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4667 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z5609,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6308 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3451,(R Z6980 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z484,(R Z5034 u124 124),Z484,Z484⟩,⟨(R u121 Z1271 121),(R Z5783 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2431,Z6476,Z2431,Z2431⟩,⟨Z3679,Z7335,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z742 71),Z5222,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5978,Z1614,Z1614⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6666 u52 52),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,⟨Z3874,Z7661,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4415 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R (R Z5413 u117 117) u124 124),Z1008,Z1008⟩,⟨Z1928,(R Z6164 u52 52),Z1928,Z1928⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z6879 u52 52),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4716 u117 117) u124 124),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1163 71),(R Z5628 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u110 110),Z6350,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3505,(R Z7073 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5077,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u27 Z1352 27),(R (R Z5814 u107 107) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2485,Z6518,Z2485,Z2485⟩,⟨Z3737,(R (R Z7421 u52 52) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),Z5274,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2829,Z6706,Z2829,Z2829⟩,⟨(R Z3959 u117 117),Z7777,(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4539 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,Z5546,Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z6204,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3323,Z6898,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z367 71),(R Z4933 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1205,(R Z5713 u117 117),Z1205,Z1205⟩,⟨(R u36 Z2253 36),Z6390,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3564,(R Z7189 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z641,Z5120,Z641,Z641⟩,⟨Z1464,(R (R Z5841 u114 114) u124 124),Z1464,Z1464⟩,⟨(R (R Z2583 u52 52) u54 54),Z6588,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3783,Z7495,Z3783,Z3783⟩⟩,⟨⟨Z877,(R Z5300 u114 114),Z877,Z877⟩,⟨Z1732,Z6046,Z1732,Z1732⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6749 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4167 u114 114),(R Z7801 u52 52),(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4247 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z919 27),Z5366,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R u36 Z1822 36),(R Z6096 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2945 57),Z6809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z287,(R (R Z4615 u107 107) u124 124),Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),Z5578,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2070,Z6272,Z2070,Z2070⟩,⟨Z3385,Z6951,Z3385,Z3385⟩⟩,⟨⟨(R Z461 u12 12),(R Z4985 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1230,(R Z5766 u124 124),Z1230,Z1230⟩,⟨(R Z2344 u110 110),(R Z6444 u52 52),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3649,Z7267,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5181 u114 114) u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1568 63),Z5942,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2659,Z6634,Z2659,Z2659⟩,⟨Z3837,(R Z7603 u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4369,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5393 u117 117),Z976,Z976⟩,⟨Z1888,Z6136,Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z6856,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4683 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6320 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3469,Z7006,Z3469,Z3469⟩⟩,⟨⟨Z493,(R Z5040 u124 124),Z493,Z493⟩,⟨(R u28 Z1302 28),(R (R Z5792 u107 107) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6488 u52 52),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3707,Z7367,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z749 71),(R Z5238 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5986,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6676,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3878,Z7675,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,Z4440,Z88,Z88⟩,⟨(R Z1017 u92 92),Z5513,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6174 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4905,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5634 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6360,Z2196,Z2196⟩,⟨Z3524,(R Z7078 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z606,Z5081,Z606,Z606⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5821 u124 124),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6526 u52 52),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3754,(R Z7454 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5279 u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z6022 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,Z6713,Z2837,Z2837⟩,⟨(R Z4106 u117 117),Z7781,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨Z194,Z4562,Z194,Z194⟩,⟨Z1050,(R Z5551 u107 107),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6214,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,Z6919,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z389 1),(R Z4943 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5730 u124 124),Z1210,Z1210⟩,⟨(R u76 Z2281 76),Z6400,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3583,Z7208,Z3583,Z3583⟩⟩,⟨⟨Z649,(R Z5125 u124 124),Z649,Z649⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5850 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2626,(R Z6596 u52 52),Z2626,Z2626⟩,⟨Z3801,Z7507,Z3801,Z3801⟩⟩,⟨⟨Z885,(R Z5310 u124 124),Z885,Z885⟩,⟨(R Z1760 u100 100),Z6056,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6759,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4184 u124 124),(R Z7810 u52 52),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R Z7821 u52 52),(R u1 Z12 1)⟩,⟨Z895,Z5341,Z895,Z895⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨Z2911,Z6778,Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),Z5561,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6228 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3352,Z6928,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R Z4950 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1219,(R (R Z5748 u117 117) u124 124),Z1219,Z1219⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3594,Z7224,Z3594,Z3594⟩⟩,⟨⟨Z654,(R Z5151 u114 114),Z654,Z654⟩,⟨(R Z1495 u94 94),(R (R Z5860 u114 114) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2642,Z6610,Z2642,Z2642⟩,⟨Z3809,Z7533,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z5375,Z950,Z950⟩,⟨(R u36 Z1831 36),Z6108,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2950 121),(R Z6816 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z292,(R Z4634 u117 117),Z292,Z292⟩,⟨Z1112,Z5598,Z1112,Z1112⟩,⟨(R (R Z2078 u100 100) u103 103),Z6292,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3417,Z6959,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z477 76),(R Z5015 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5774 u114 114),Z1235,Z1235⟩,⟨Z2402,Z6460,Z2402,Z2402⟩,⟨Z3661,(R Z7298 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z714 7),Z5197,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5962,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2664,(R Z6646 u52 52),Z2664,Z2664⟩,⟨Z3860,(R Z7625 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4393,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z987 28),Z5400,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1902,Z6148,Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6865,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4694 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z6332 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3488,(R Z7025 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z576 76),(R Z5047 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1339 u94 94),(R Z5799 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2463,Z6502,Z2463,Z2463⟩,⟨Z3715,Z7392,Z3715,Z3715⟩⟩,⟨⟨(R Z780 u12 12),(R Z5264 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z6000,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2813 126),Z6686,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3883,(R Z7732 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4454 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1022 u92 92),Z5518,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6890,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4919 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1189,(R Z5643 u117 117),Z1189,Z1189⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3534,(R Z7105 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z621,Z5107,Z621,Z621⟩,⟨(R u28 Z1407 28),Z5829,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 Z2515 57),Z6572,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,(R (R Z7466 u52 52) u80 80),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R Z5288 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1715 36),Z6032,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6724,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4123,Z7790,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R Z7832 u52 52),(R u1 Z16 1)⟩,⟨Z907,Z5345,Z907,Z907⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6080,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2920,(R Z6788 u80 80),Z2920,Z2920⟩⟩,⟨⟨Z247,(R Z4583 u124 124),Z247,Z247⟩,⟨Z1076,(R Z5566 u114 114),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3372,(R Z6937 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),Z4972,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R (R Z5757 u107 107) u117 117),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),Z6424,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3615,Z7258,Z3615,Z3615⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5163 u107 107) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1499,Z5878,Z1499,Z1499⟩,⟨Z2647,Z6620,Z2647,Z2647⟩,⟨Z3828,(R Z7576 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4298 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z5380 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6116,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2954 121),Z6833,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,(R Z4651 u114 114),Z296,Z296⟩,⟨Z1121,(R Z5604 u117 117),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z6300 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3441,Z6975,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z481 76),(R Z5030 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5779 u117 117),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u63 Z2413 63),Z6468,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3671,Z7314,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z722 7),(R Z5202 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5972 u80 80),Z1606,Z1606⟩,⟨(R (R Z2714 u114 114) u124 124),Z6654,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3866,Z7656,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4407 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R Z5405 u114 114),Z1002,Z1002⟩,⟨(R Z1922 u117 117),Z6158,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6874,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4710 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5623 u107 107) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),(R (R Z6342 u52 52) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3500,Z7059,Z3500,Z3500⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5054 u124 124),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6512,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3722,(R (R Z7409 u52 52) u80 80),Z3722,Z3722⟩⟩,⟨⟨(R Z784 u12 12),(R Z5271 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1678 1),Z6008,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2826,Z6698,Z2826,Z2826⟩,⟨Z3911,Z7772,Z3911,Z3911⟩⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨Z1030,(R Z5540 u124 124),Z1030,Z1030⟩,⟨Z1966,Z6198,Z1966,Z1966⟩,⟨Z3320,Z6895,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),(R Z4928 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1200,(R (R Z5648 u117 117) u124 124),Z1200,Z1200⟩,⟨(R u36 Z2247 36),Z6382,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3548,Z7149,Z3548,Z3548⟩⟩,⟨⟨Z629,Z5117,Z629,Z629⟩,⟨Z1447,(R Z5835 u124 124),Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z6582,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z7492,Z3778,Z3778⟩⟩,⟨⟨Z864,(R Z5296 u124 124),Z864,Z864⟩,⟨(R u36 Z1726 36),Z6040,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6730,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4146,(R Z7796 u52 52),Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4239 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z914 u114 114),Z5349,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6090,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2928 u128 128),Z6800,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z270,(R Z4603 u107 107),Z270,Z270⟩,⟨Z1088,(R Z5574 u114 114),Z1088,Z1088⟩,⟨Z2044,Z6262,Z2044,Z2044⟩,⟨Z3380,(R Z6942 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z440,Z4980,Z440,Z440⟩,⟨Z1227,(R Z5762 u114 114),Z1227,Z1227⟩,⟨Z2334,Z6434,Z2334,Z2334⟩,⟨Z3644,(R Z7263 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5170 u124 124),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u27 Z1558 27),Z5910,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2656,Z6628,Z2656,Z2656⟩,⟨Z3832,Z7598,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4306 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),(R (R Z5388 u107 107) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1877,Z6126,Z1877,Z1877⟩,⟨(R u121 Z2958 121),Z6851,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4678 u114 114) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z5610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6314 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3452,Z6986,Z3452,Z3452⟩⟩,⟨⟨Z485,(R Z5036 u114 114),Z485,Z485⟩,⟨(R u121 Z1279 121),(R (R Z5784 u117 117) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6478,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3689,Z7336,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),Z5227,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u28 Z1623 28),Z5980,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2731,(R Z6668 u52 52),Z2731,Z2731⟩,⟨Z3875,(R Z7665 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z5415 u124 124),Z1009,Z1009⟩,⟨Z1937,Z6166,Z1937,Z1937⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6882,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,(R Z4723 u124 124),Z334,Z334⟩,⟨(R u71 Z1165 71),Z5629,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u110 110),Z6352,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3506,(R Z7074 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5078,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u27 Z1358 27),(R Z5817 u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6520,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3738,(R Z7428 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z823 1),(R Z5275 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z6016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2830 63),Z6708,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4094,Z7778,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4547 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1046,(R Z5547 u117 117),Z1046,Z1046⟩,⟨(R Z1974 u110 110),Z6206,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3324,(R Z6899 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z370 71),(R Z4935 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1206,(R Z5715 u124 124),Z1206,Z1206⟩,⟨Z2254,Z6392,Z2254,Z2254⟩,⟨Z3566,Z7202,Z3566,Z3566⟩⟩,⟨⟨Z644,(R Z5121 u114 114),Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5845 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2585 u54 54),Z6589,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3784,Z7496,Z3784,Z3784⟩⟩,⟨⟨Z879,(R (R Z5301 u114 114) u124 124),Z879,Z879⟩,⟨Z1743,Z6048,Z1743,Z1743⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6755,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4179,(R Z7806 u52 52),Z4179,Z4179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4261,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z922 27),(R Z5367 u114 114),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u36 Z1823 36),Z6098,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,Z4624,Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5579 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z6276,Z2071,Z2071⟩,⟨Z3386,Z6952,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z469 76),(R Z4987 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1231,(R Z5768 u114 114),Z1231,Z1231⟩,⟨(R Z2345 u110 110),Z6446,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z5185 u124 124),Z705,Z705⟩,⟨Z1581,Z5950,Z1581,Z1581⟩,⟨Z2660,Z6636,Z2660,Z2660⟩,⟨Z3840,Z7605,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4370,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z978 28),Z5394,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1893,Z6138,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4684 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5614,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z6322 u80 80),Z2136,Z2136⟩,⟨Z3470,(R Z7014 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u27 Z509 27),(R Z5042 u114 114),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1313 u30 30),(R Z5793 u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6492,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3708,(R Z7375 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z751 71),(R Z5243 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5988,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6678,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3879,(R Z7680 u52 52),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4446 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),Z5514,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6176 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),(R Z6886 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4908,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5636 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨Z3527,(R Z7079 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z609,(R Z5082 u114 114),Z609,Z609⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5824 u114 114) u117 117),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6528 u52 52),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3756,(R (R Z7459 u52 52) u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5281 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z6024 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2839 63),Z6714,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4107 u117 117),Z7783,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4563,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R Z5552 u107 107),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6216,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3331,Z6920,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z392 1),Z4944,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5736 u124 124),Z1212,Z1212⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6404,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3585,Z7210,Z3585,Z3585⟩⟩,⟨⟨Z650,Z5138,Z650,Z650⟩,⟨Z1484,(R (R Z5853 u114 114) u117 117),Z1484,Z1484⟩,⟨Z2629,Z6598,Z2629,Z2629⟩,⟨Z3803,Z7509,Z3803,Z3803⟩⟩,⟨⟨Z888,Z5333,Z888,Z888⟩,⟨(R (R Z1761 u100 100) u114 114),Z6058,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2905,(R Z6762 u52 52),Z2905,Z2905⟩,⟨Z4199,Z7812,Z4199,Z4199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38599 ok38599)
