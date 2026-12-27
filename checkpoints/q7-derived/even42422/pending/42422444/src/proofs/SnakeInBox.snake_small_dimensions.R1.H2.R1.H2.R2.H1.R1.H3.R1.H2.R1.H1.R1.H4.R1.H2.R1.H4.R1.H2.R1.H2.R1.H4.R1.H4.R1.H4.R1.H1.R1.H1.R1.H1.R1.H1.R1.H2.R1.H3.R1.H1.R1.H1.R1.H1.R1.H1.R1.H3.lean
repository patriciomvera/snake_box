import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109955995041832) (lf 90117) (lf 90117)) (node (lf 8707709976289488486540) (lf 114354578259976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1843297) (lf 3539307)) (node (node (lf 81605370723245044590002182) (lf 102266124582956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 127555697999884) (lf 105015642742935) (lf 105015642742935)) (lf 109412288167125515646877738) (lf 327687)) (node (node (lf 10537361555) (lf 868404) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151792) (lf 108856349327392) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17249018089) (lf 1026906483658555416)) (node (node (lf 55528894341157) (lf 13422641224) (lf 55528894341157) (lf 55528894341157)) (node (lf 129756332400842) (lf 1071961177267748926) (lf 129756332400842) (lf 129756332400842)) (lf 3440941) (lf 774704901304713244))) (node (node (node (lf 1597587) (lf 864793387331960872) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 93463052107784) (lf 16040468655) (lf 16040468655)) (lf 15504023779) (lf 3187075)) (node (node (lf 1187857) (lf 9150593961442522431532) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 7305658333195195957270) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7449960551) (lf 425991)) (node (node (lf 12684861581) (lf 12214517814) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 855785095276511268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17249018049) (lf 1026915279751708696)) (node (node (lf 1035923583015338118) (lf 15435874390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 999913472794427460) (lf 14027448519) (lf 14027448519)) (lf 3244351) (lf 10469408796))) (node (node (node (lf 581639) (lf 1117004865827602472) (lf 581639) (lf 581639)) (node (lf 4362477585) (lf 15570763784) (lf 4362477585) (lf 4362477585)) (lf 129757943210148) (lf 9060122648)) (node (node (lf 3422773267) (lf 900822184887795764) (lf 3422773267) (lf 3422773267)) (node (lf 12684992669) (lf 7674737329858134196246) (lf 12684992669) (lf 12684992669)) (lf 974899) (lf 918839886160166976)) (node (node (lf 14966841503) (lf 1116994970223034426) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 7305703377987562766374) (lf 1646665) (lf 1646665)) (lf 3178765) (lf 1026926274868150296)) (node (node (lf 6862972516324592599178) (lf 1071946879120293924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 101553310987325458780586000) (lf 3490121) (lf 8265042150715703230492))) (node (node (node (lf 1663115) (lf 900814488306352172) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 130857453862920) (lf 12550824099) (lf 12550824099)) (lf 8781695141208057757862) (lf 774704900767711243)) (node (node (lf 100615985488019) (lf 1008918473160097844) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144299327646) (lf 891803990382395424) (lf 864796144299327646) (lf 864796144299327646)) (lf 8121147479) (lf 126452897726550)) (node (node (lf 6644097059) (lf 126456722931776) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 891813892698193962) (lf 13893198019) (lf 13893198019)) (lf 3162395) (lf 15033171992)) (node (node (lf 97318390292645) (lf 999876089398525960) (lf 97318390292645) (lf 97318390292645)) (lf 2040033) (lf 3490145) (lf 10469851164)))) (node (node (node (node (lf 1138821) (lf 125351036878888) (lf 1138821) (lf 1138821)) (node (lf 3288719403) (lf 101166075904008) (lf 3288719403) (lf 3288719403)) (lf 1585320401457348688) (lf 3457393)) (node (node (lf 1433745) (lf 105564659515436) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 8781650055176219508748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315742797) (lf 864785690750451723)) (node (node (lf 12550627475) (lf 9150422830154240180278) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 936857579513495584) (lf 4765294659) (lf 4765294659)) (lf 1153058410315186360) (lf 94560953106456)) (node (node (lf 94569074278532) (lf 1008918473831350348) (lf 94569074278532) (lf 94569074278532)) (node (lf 129756332400780) (lf 15570763844) (lf 129756332400780) (lf 129756332400780)) (lf 3178801) (lf 8264916049926136627228))) (node (node (node (lf 2483101701) (lf 102261695397928) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 1071950177184858120) (lf 12819226791) (lf 12819226791)) (lf 15504007331) (lf 3416479)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 828759098526138390) (lf 105015911276699) (lf 105015911276699)) (lf 16040902830) (lf 900819990092513334)) (node (node (lf 4228128799) (lf 1026920777712959542) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 127555698196516) (lf 56630687883331) (lf 56630687883331)) (lf 3195139) (lf 5771788312)) (node (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 1044957172628963398) (lf 14966972619) (lf 14966972619)) (lf 3440961) (lf 8412535038512355262492))) (node (node (node (lf 40133852209157) (lf 123152416636968) (lf 40133852209157) (lf 40133852209157)) (node (lf 105564995961004) (lf 114354578554888) (lf 105564995961004) (lf 105564995961004)) (lf 13208400242012121219110) (lf 109960223064088)) (node (node (lf 10403111059) (lf 1116994970222805044) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 1044957169407737878) (lf 35738356244527) (lf 35738356244527)) (lf 811059) (lf 918844280247222283)) (node (node (lf 53330676293661) (lf 126456320278586) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 891813892429758502) (lf 44535120437257) (lf 44535120437257)) (lf 3326221) (lf 1008916274136809496)) (node (node (lf 26941055131685) (lf 114361558327376) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556881) (lf 3342667) (lf 918820093004709916))) (node (node (node (lf 81000834017446539126980612) (lf 94565113954348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169332575739954) (lf 7674521151578461880332) (lf 169332575739954) (lf 169332575739954)) (lf 136904835916005) (lf 10470088732)) (node (node (lf 100066162565254) (lf 13690830900) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581121) (lf 891806189405683744) (lf 1581121) (lf 1581121)) (lf 7986667575) (lf 15033491552)) (node (node (lf 15235063971) (lf 8486421118188385828936) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 101166881472560) (lf 51132727140427) (lf 51132727140427)) (lf 3490077) (lf 868376)) (node (node (lf 103915460059277) (lf 101165136265224) (lf 103915460059277) (lf 103915460059277)) (lf 1818826) (lf 3391845) (lf 837764092583575592)))) (node (node (node (node (lf 1138823) (lf 837769590141796392) (lf 1138823) (lf 1138823)) (node (lf 3154468903) (lf 792724797103849480) (lf 3154468903) (lf 3154468903)) (lf 17248821471) (lf 3252619)) (node (node (lf 1695883) (lf 8412634126500250615852) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 82467935748118) (lf 136902151184567) (lf 136902151184567)) (lf 892973) (lf 94565113888779)) (node (node (lf 51129505521677) (lf 8486367065097252634678) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644359235) (lf 127558247759904) (lf 6644359235) (lf 6644359235)) (lf 1007709) (lf 5771690008)) (node (node (lf 125355869642884) (lf 9150611993433217990732) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 127556637884486) (lf 7449747535) (lf 7449747535)) (lf 3473717) (lf 94568469331996))) (node (node (node (lf 4630814725) (lf 918839882200645672) (lf 4630814725) (lf 4630814725)) (node (lf 26941189365801) (lf 936845484885409800) (lf 26941189365801) (lf 26941189365801)) (lf 13134604257418382426148) (lf 3539325)) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844221082) (lf 891813891356016662) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407076245678) (lf 1116992772206690358)) (node (node (lf 6375596059) (lf 136351656640566) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1071946878650187812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3449251) (lf 864791188308672536)) (node (node (lf 1333091880732491784) (lf 1117018059967381604) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 16040845519) (lf 3547567) (lf 7527109337371195686940))) (node (node (node (lf 79791760605864921497911300) (lf 15301640232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 936857579513495560) (lf 1466419) (lf 1466419)) (lf 131407277777095) (lf 9060401176)) (node (node (lf 1286277) (lf 105558888153140) (lf 1286277) (lf 1286277)) (node (lf 106115691405487) (lf 7674611231267590848538) (lf 106115691405487) (lf 106115691405487)) (lf 2023603) (lf 1035937874518523976)) (node (node (lf 87045020344130017658339344) (lf 109964048269376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15638012103) (lf 127555698212902) (lf 15638012103) (lf 15638012103)) (lf 3260687) (lf 1035940071326973976)) (node (node (lf 59926672416805) (lf 130857453920366) (lf 59926672416805) (lf 59926672416805)) (lf 1008921229322158224) (lf 3178833) (lf 8486511165991677591580))) (node (node (node (lf 112710479093893) (lf 7527091331768779194412) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 8781388846397831544844) (lf 34638307581975) (lf 34638307581975)) (lf 1117020816129425608) (lf 102258474024971)) (node (node (lf 153933305790472) (lf 1026943867054456884) (lf 153933305790472) (lf 153933305790472)) (node (lf 175926222913568) (lf 891809487940616224) (lf 175926222913568) (lf 175926222913568)) (lf 136356019617974) (lf 868363)) (node (node (lf 12013887651) (lf 13422477384) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 1071957878195994672) (lf 44535388872717) (lf 44535388872717)) (lf 3244321) (lf 819740897712603164)) (node (node (lf 130304007577765) (lf 999881586956746760) (lf 130304007577765) (lf 130304007577765)) (lf 6510321741) (lf 3359079) (lf 94563771711528)))) (node (node (node (node (lf 1204363) (lf 1008906378532012072) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 936839987327189000) (lf 7449468967) (lf 7449468967)) (lf 6913040483) (lf 3449251)) (node (node (lf 1433759) (lf 1116987273641639980) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 1044925283570057238) (lf 16644513974) (lf 16644513974)) (lf 15906676941) (lf 105557411659787)) (node (node (lf 1279072873654468620) (lf 918834386655871030) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 124258371551427) (lf 1044928583044513828) (lf 124258371551427) (lf 124258371551427)) (lf 2105533) (lf 94561490010136)) (node (node (lf 88859811120685952352403462) (lf 13691076684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 999903577189679166) (lf 6375989319) (lf 6375989319)) (lf 3359035) (lf 85767678754844))) (node (node (node (lf 1105927) (lf 12885426216) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 12348588040) (lf 3288703017) (lf 3288703017)) (lf 129757943210210) (lf 9060024344)) (node (node (lf 14026940557) (lf 1026920777309929524) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 891795194289618966) (lf 12685107373) (lf 12685107373)) (lf 1657385143260282928) (lf 1116994971229945914)) (node (node (lf 12819095707) (lf 8265060181606887161914) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 8781650068370359042084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3211529) (lf 1035930175722176536)) (node (node (lf 58827831894059) (lf 16643981418) (lf 58827831894059) (lf 58827831894059)) (lf 5436448841) (lf 3162439) (lf 8412580074508629049372))) (node (node (node (lf 614411) (lf 16643981352) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 999910174259494920) (lf 3959873587) (lf 3959873587)) (lf 127008828350631) (lf 125351036649483)) (node (node (lf 47830836387863) (lf 918844280247222324) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911309487) (lf 101166075904032) (lf 105015911309487) (lf 105015911309487)) (lf 958565) (lf 13691314252)) (node (node (lf 2617548835) (lf 8412724209487914467392) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 7674737338654227218470) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3227927) (lf 7114244120)) (node (node (lf 11068532859376786292772) (lf 101164465094664) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 52232641372183) (lf 3359063) (lf 9150611967044938924060))) (node (node (node (lf 7526974222789667537028) (lf 8264979109117012951084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 828759097855049740) (lf 105015777091751) (lf 105015777091751)) (lf 136355080077512) (lf 112155286634507)) (node (node (lf 10404224882845061103626) (lf 1117018059967332404) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557171377) (lf 114361557975072) (lf 106115557171377) (lf 106115557171377)) (lf 206716307161204) (lf 774704900767711256)) (node (node (lf 55528894275619) (lf 123158724870216) (lf 55528894275619) (lf 55528894275619)) (node (lf 130306155323595) (lf 7674737344151785357360) (lf 130306155323595) (lf 130306155323595)) (lf 3408169) (lf 1008892084880736284)) (node (node (lf 130303739076749) (lf 96760244731912) (lf 130303739076749) (lf 130303739076749)) (lf 1576312652513787934) (lf 3359083) (lf 11543085096))))) (node (node (node (node (node (lf 548883) (lf 112155286732840) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 122052099178504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332690051153) (lf 3285391)) (node (node (lf 1187979) (lf 8265006130714777223212) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 936825693676273676) (lf 135802505322647) (lf 135802505322647)) (lf 1941613) (lf 327691)) (node (node (lf 12550643867) (lf 16643981364) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119024) (lf 114354578554912) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 141303956185273) (lf 1035913683047514136)) (node (node (lf 55528894275589) (lf 136352864600136) (lf 55528894275589) (lf 55528894275589)) (node (lf 114362968260748) (lf 108863999754308) (lf 114362968260748) (lf 114362968260748)) (lf 3457325) (lf 6715389547731715719196))) (node (node (node (lf 1597603) (lf 102260353220648) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 891806189405683720) (lf 11745452199) (lf 11745452199)) (lf 15369789635) (lf 3219847)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 1044926383081701398) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7449960527) (lf 1105972)) (node (node (lf 103364630364300) (lf 8412724203990356328502) (lf 103364630364300) (lf 103364630364300)) (node (lf 11953940559313576148996) (lf 101166076166180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17248821441) (lf 11543085080)) (node (node (lf 1035927981061849222) (lf 16643981398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 127557308121156) (lf 14966989007) (lf 14966989007)) (lf 3350935) (lf 7084369465202851627036))) (node (node (node (lf 1237127) (lf 13690830888) (lf 1237127) (lf 1237127)) (node (lf 91880723694654925561987088) (lf 130854232637448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1892455) (lf 100064618266648)) (node (node (lf 1237139) (lf 102260353220660) (lf 1237139) (lf 1237139)) (node (lf 864795044787617948) (lf 8191246163922941165590) (lf 864795044787617948) (lf 864795044787617948)) (lf 1007715) (lf 105562176667712)) (node (node (lf 53328528793625) (lf 8412724206189379584058) (lf 53328528793625) (lf 53328528793625)) (node (lf 44535120453701) (lf 1044931881713664038) (lf 44535120453701) (lf 44535120453701)) (lf 3195149) (lf 1035933474257109016)) (node (node (lf 783720904639398026) (lf 101166881923120) (lf 783720904639398026) (lf 783720904639398026)) (lf 114912858317001) (lf 3162443) (lf 8486403079600620503068))) (node (node (node (lf 42334217805837) (lf 918828887084269612) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 828744804203675660) (lf 12550824083) (lf 12550824083)) (lf 9076843046387410583718) (lf 918820090991050763)) (node (node (lf 819742003734659206) (lf 1035940071326974004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144299262110) (lf 936839987327189024) (lf 864796144299262110) (lf 864796144299262110)) (lf 8121147447) (lf 136348502523990)) (node (node (lf 11208532131) (lf 12885770304) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 936842186350690346) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195163) (lf 125351439925272)) (node (node (lf 97318390292621) (lf 127552744161288) (lf 97318390292621) (lf 97318390292621)) (lf 2040009) (lf 3514795) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 126450682724392) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 90164517175304) (lf 3288719399) (lf 3288719399)) (lf 1585320401457348640) (lf 3482023)) (node (node (lf 1695889) (lf 900814490588217388) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 1071984264059142156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315742765) (lf 900814492534374444)) (node (node (lf 6862900449933387776138) (lf 102266795671606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 999907975236206624) (lf 5033730115) (lf 5033730115)) (lf 1007723) (lf 3489988632)) (node (node (lf 125355869642914) (lf 9150593979034708475980) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 909835988728627270) (lf 5436465227) (lf 5436465227)) (lf 3375413) (lf 8412490002516081475612))) (node (node (node (lf 4630585349) (lf 1116994970222805032) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 101166881308680) (lf 16040452263) (lf 16040452263)) (lf 1876069) (lf 3441021)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 792716002353086486) (lf 105015911211163) (lf 105015911211163)) (lf 131407076245678) (lf 918834384642424843)) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1071957877390688292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3227907) (lf 123151745187864)) (node (node (lf 26940786663433) (lf 1117015860944126048) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1071984267951456326) (lf 16040714443) (lf 16040714443)) (lf 3473729) (lf 9150404801462079504412))) (node (node (node (lf 40134926082057) (lf 1117015860944044072) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318457409680) (lf 122052099473416) (lf 97318457409680) (lf 97318457409680)) (lf 128108608643271) (lf 112155286503431)) (node (node (lf 12013723795) (lf 12482723892) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148511) (lf 101165404782618) (lf 34638576148511) (lf 34638576148511)) (lf 679987) (lf 109960223178824)) (node (node (lf 35736342700049) (lf 12483117114) (lf 35736342700049) (lf 35736342700049)) (node (lf 1477224663142154308) (lf 909828290939273254) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3162383) (lf 13422362648)) (node (node (lf 26941055131661) (lf 114357464334404) (lf 26941055131661) (lf 26941055131661)) (lf 1008921229322191048) (lf 3375437) (lf 112160655638556))) (node (node (node (lf 95118293082253) (lf 1116987273641361452) (lf 95118293082253) (lf 95118293082253)) (node (lf 169332575739940) (lf 8781325796003048243212) (lf 169332575739940) (lf 169332575739940)) (lf 128108608659657) (lf 10469212171)) (node (node (lf 819742003734659206) (lf 125351037157428) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 1071950177184858144) (lf 35738356162593) (lf 35738356162593)) (lf 16712130791) (lf 15033171979)) (node (node (lf 11476983971) (lf 918844282260521032) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 891813893100847152) (lf 44535388921869) (lf 44535388921869)) (lf 3522845) (lf 16643981336)) (node (node (lf 130303739125901) (lf 82467935666184) (lf 130303739125901) (lf 130303739125901)) (lf 1818778) (lf 3424613) (lf 864785690750451752)))) (node (node (node (node (lf 1204359) (lf 864791188308672552) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 101166210138120) (lf 4228243499) (lf 4228243499)) (lf 17248821457) (lf 3375481)) (node (node (lf 1302663) (lf 918828889097732140) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 999881586956828694) (lf 12886417590) (lf 12886417590)) (lf 7315693645) (lf 1116987274916986924)) (node (node (lf 1279039888305635340) (lf 105565330604086) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 828753601907441700) (lf 13624729795) (lf 13624729795)) (lf 893021) (lf 123151745089560)) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 999913478834339920) (lf 5302214727) (lf 5302214727)) (lf 3506485) (lf 819740897712701468))) (node (node (node (lf 1155205) (lf 1008911876090232872) (lf 1155205) (lf 1155205)) (node (lf 3288719401) (lf 999895880608120840) (lf 3288719401) (lf 3288719401)) (lf 13134604257418382180388) (lf 3383707)) (node (node (lf 5436088337) (lf 864791188308672564) (lf 5436088337) (lf 5436088337)) (node (lf 855787295844155546) (lf 936849887629803542) (lf 855787295844155546) (lf 855787295844155546)) (lf 7449747505) (lf 864793387331960843)) (node (node (lf 6375596055) (lf 8265042167208377647162) (lf 6375596055) (lf 6375596055)) (node (lf 127007083520195) (lf 1044943976207532068) (lf 127007083520195) (lf 127007083520195)) (lf 3482023) (lf 12214255640)) (node (node (lf 1400875) (lf 15301689444) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 3178821) (lf 8264979100320919928860))) (node (node (node (lf 106507) (lf 15435874344) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 999907975236206600) (lf 3691421747) (lf 3691421747)) (lf 131407277777063) (lf 123154362794008)) (node (node (lf 10470178948) (lf 1008911876090232884) (lf 10470178948) (lf 10470178948)) (node (lf 106115691405471) (lf 828759098794573850) (lf 106115691405471) (lf 106115691405471)) (lf 1859763) (lf 13422878792)) (node (node (lf 87046200935750735069642768) (lf 9150503900445091135552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638077641) (lf 1071957877524906022) (lf 15638077641) (lf 15638077641)) (lf 3293455) (lf 112157300195352)) (node (node (lf 59926672416781) (lf 76967961526280) (lf 59926672416781) (lf 59926672416781)) (lf 1008921229187940496) (lf 3211601) (lf 1008892085552283676))) (node (node (node (lf 112711552835717) (lf 8412535047308448284716) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 828753600296828940) (lf 65424633159703) (lf 65424633159703)) (lf 136355080093924) (lf 105562176487464)) (node (node (lf 153933775577096) (lf 1035951066443415604) (lf 153933775577096) (lf 153933775577096)) (node (lf 106115691421873) (lf 104465953177632) (lf 106115691421873) (lf 106115691421873)) (lf 2039929) (lf 16644104312)) (node (node (lf 15235113123) (lf 8486511190180933402696) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140365) (lf 891809487940780080) (lf 51132727140365) (lf 51132727140365)) (lf 3277089) (lf 837755296490520604)) (node (node (lf 103915728511117) (lf 127553415331848) (lf 103915728511117) (lf 103915728511117)) (lf 6510321693) (lf 3408231) (lf 1008900880973791272)))) (node (node (node (node (lf 1335435) (lf 1026920777309929512) (lf 1335435) (lf 1335435)) (node (lf 11879702699) (lf 999890383049900040) (lf 11879702699) (lf 11879702699)) (lf 7181475939) (lf 3473785)) (node (node (lf 1695903) (lf 11543429164) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 8781388851895389683734) (lf 136352328261814) (lf 136352328261814)) (lf 15906676909) (lf 109960223064116)) (node (node (lf 1279072873855819788) (lf 9150503894947532996662) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 55530236715075) (lf 828759099465662500) (lf 55530236715075) (lf 55530236715075)) (lf 1941693) (lf 864785690750451736)) (node (node (lf 127005875298467) (lf 136353133035596) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 936857579513495620) (lf 7449731143) (lf 7449731143)) (lf 3391803) (lf 1008892084880834588))) (node (node (node (lf 73735) (lf 13422362664) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 108863999754248) (lf 4362477613) (lf 4362477613)) (lf 1062977070778040484) (lf 2684551179)) (node (node (lf 14027202705) (lf 1035927976698888244) (lf 14027202705) (lf 14027202705)) (node (lf 12685107357) (lf 936831191234412566) (lf 12685107357) (lf 12685107357)) (lf 202317387923504) (lf 12483354682)) (node (node (lf 14966579355) (lf 918836585679126586) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 1071984265669754916) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3227913) (lf 102261695397912)) (node (node (lf 90067113590792198824411146) (lf 15570214920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6510223437) (lf 3211591) (lf 8486367050803601473564))) (node (node (node (lf 1155211) (lf 819749693805723692) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 999913472794427400) (lf 12550856883) (lf 12550856883)) (lf 131407143297191) (lf 126452897726488)) (node (node (lf 47832447000599) (lf 1008916274136809524) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 891802890870751264) (lf 105015911309471) (lf 105015911309471)) (lf 958517) (lf 13690830859)) (node (node (lf 2885984291) (lf 8486511185782886891584) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1044943976341749798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3408153) (lf 704536)) (node (node (lf 11068532859376786292748) (lf 76970377445384) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 12618104422856248672326) (lf 3162463) (lf 125354795368476))) (node (node (node (lf 7527046280383705464964) (lf 8412553061706957799468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 1044931879968833548) (lf 105015777091735) (lf 105015777091735)) (lf 109412288176133265261609034) (lf 9060401192)) (node (node (lf 102815008792731) (lf 15301640244) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 122058139484192) (lf 141300197695665) (lf 141300197695665)) (lf 25233924212) (lf 85765396856856)) (node (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 1044943977012838448) (lf 114912724082829) (lf 114912724082829)) (lf 3457321) (lf 1026906483658653724)) (node (node (lf 6936768500368374268044) (lf 12348293128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15101321423) (lf 3391851) (lf 100059182432296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 5771788328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 15569518600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53332689952801) (lf 3408241)) (node (node (lf 1187975) (lf 8412580083304722071596) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 1071933684510654476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 893035) (lf 94561490010123)) (node (node (lf 102815008776339) (lf 7084387493895012302902) (lf 102815008776339) (lf 102815008776339)) (node (lf 1153027620096901296) (lf 122052099473440) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17249018041) (lf 85769020735512)) (node (node (lf 125905692565667) (lf 13690912844) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062963875027697804) (lf 114361557975108) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3506477) (lf 7084324429206577840156))) (node (node (node (lf 7158066364012550996100) (lf 1026922976333217832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 999892582073188360) (lf 12819226795) (lf 12819226795)) (lf 15369789603) (lf 3375485)) (node (node (lf 2214731789) (lf 1026915280154820652) (lf 2214731789) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 7674611229068567592982) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7449960495) (lf 425995)) (node (node (lf 2214846491) (lf 1008906379203444790) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 891813892295540772) (lf 47834058006599) (lf 47834058006599)) (lf 141303889002688) (lf 102258474123288)) (node (node (lf 1035927981531652230) (lf 9150612004428334268512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 130857453862980) (lf 16040730831) (lf 16040730831)) (lf 3375425) (lf 7527091322972686172188))) (node (node (node (lf 1368199) (lf 704552) (lf 1368199) (lf 1368199)) (node (lf 106114751783085) (lf 108856349327368) (lf 106114751783085) (lf 106114751783085)) (lf 61029808136231) (lf 102263641554968)) (node (node (lf 1269907) (lf 1008908577555300404) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1044943975268007958) (lf 1564735) (lf 1564735)) (lf 1007667) (lf 1035933476472012864)) (node (node (lf 35736342732825) (lf 123157785346106) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 855785095410728998) (lf 40136939708425) (lf 40136939708425)) (lf 3244301) (lf 12885426200)) (node (node (lf 837765199679471754) (lf 936845487368699952) (lf 837765199679471754) (lf 837765199679471754)) (lf 123709085556937) (lf 3195211) (lf 900805694495195164))) (node (node (node (lf 80999653353768227677749252) (lf 94563771777068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 675616914483101708) (lf 837769598262853778) (lf 837769598262853778)) (lf 9076870068535266164902) (lf 1026906483658555403)) (node (node (lf 86871553228934) (lf 112157300195380) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144030826654) (lf 127554489204768) (lf 864796144030826654) (lf 864796144030826654)) (lf 7986798679) (lf 1106006)) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 1071984266072408106) (lf 1679437) (lf 1679437)) (lf 3391773) (lf 15301640216)) (node (node (lf 130304007577771) (lf 82465519747080) (lf 130304007577771) (lf 130304007577771)) (lf 16644833480) (lf 3539297) (lf 94561490010152)))) (node (node (node (node (lf 1335429) (lf 136347495333928) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 891802890870751240) (lf 4228259887) (lf 4228259887)) (lf 1585320401323032608) (lf 3359091)) (node (node (lf 1302667) (lf 109962706092076) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 693636810550755350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 893029) (lf 918828891043889196)) (node (node (lf 1286173) (lf 7527136373262611120182) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 127556636950560) (lf 5033746499) (lf 5033746499)) (lf 1007675) (lf 102258474024984)) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 936857586492899398) (lf 5436465223) (lf 5436465223)) (lf 3391797) (lf 774704904928591900))) (node (node (node (lf 2483134469) (lf 12482723880) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 96761587040264) (lf 16040583343) (lf 16040583343)) (lf 55531981545509) (lf 3473789)) (node (node (lf 3288473609) (lf 1116987273641803820) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 855785094336987158) (lf 102816351084699) (lf 102816351084699)) (lf 16040706222) (lf 100064618528822)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 936838887815807012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3318163) (lf 125351036878872)) (node (node (lf 26940786647049) (lf 15033253984) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1071984268219891786) (lf 14966972615) (lf 14966972615)) (lf 3506497) (lf 100066027552796))) (node (node (node (lf 79790579942186610048679940) (lf 15033172008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105564995960976) (lf 15569813512) (lf 105564995960976) (lf 105564995960976)) (lf 128108608643239) (lf 112159246352408)) (node (node (lf 12013756563) (lf 900825483422728244) (lf 12013756563) (lf 12013756563)) (node (lf 11732412989545260630046) (lf 1044925283838492698) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 111830139851395718072385586) (lf 1008916276754251848)) (node (node (lf 53328528744465) (lf 136351925076026) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027399367) (lf 936849888703545382) (lf 14027399367) (lf 14027399367)) (lf 3211535) (lf 112155958018072)) (node (node (lf 24741897609229) (lf 122053643190340) (lf 24741897609229) (lf 24741897609229)) (lf 941365585509941392) (lf 3391821) (lf 10469687324))) (node (node (node (lf 112710479126669) (lf 11543150636) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 891789696731185164) (lf 1499191) (lf 1499191)) (lf 136904835915977) (lf 94560953106443)) (node (node (lf 18143619768329) (lf 136347495612468) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028272) (lf 101166881308704) (lf 175926223028272) (lf 175926223028272)) (lf 16712130743) (lf 15033524320)) (node (node (lf 12013854883) (lf 9150503904843137646664) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 936849889374634032) (lf 42336231399437) (lf 42336231399437)) (lf 3178785) (lf 774704900767809564)) (node (node (lf 103915728511141) (lf 891795194289242120) (lf 103915728511141) (lf 103915728511141)) (lf 14899822746) (lf 3457381) (lf 900814488306286632)))) (node (node (node (node (lf 1335431) (lf 900819985864507432) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 91264028819464) (lf 7449468971) (lf 7449468971)) (lf 140752589668560) (lf 3408249)) (node (node (lf 1433735) (lf 9150503889449974857772) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 828752501456273430) (lf 136352328261814) (lf 136352328261814)) (lf 7315693613) (lf 11543085067)) (node (node (lf 1279072873855819802) (lf 109963377180726) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 15235342531) (lf 7305658340891777351716) (lf 15235342531) (lf 15235342531)) (lf 1711434936395595868) (lf 125351036780568)) (node (node (lf 56628540153895) (lf 126457528238156) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 127557308973136) (lf 6375989323) (lf 6375989323)) (lf 3522869) (lf 864776894657495068))) (node (node (node (lf 11074117765) (lf 1026926274868150312) (lf 11074117765) (lf 11074117765)) (node (lf 4362477615) (lf 127555160375304) (lf 4362477615) (lf 4362477615)) (lf 128108474425509) (lf 9059893259)) (node (node (lf 5436219409) (lf 918834384642424884) (lf 5436219409) (lf 5436219409)) (node (lf 846779546229620890) (lf 127555698081814) (lf 846779546229620890) (lf 846779546229620890)) (lf 202317522370640) (lf 900822189115768890)) (node (node (lf 6375858207) (lf 8486403096093294919738) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 8781541981979301953572) (lf 127007486173379) (lf 127007486173379)) (lf 3514795) (lf 918836583665713176)) (node (node (lf 58826892337187) (lf 136354743648356) (lf 58826892337187) (lf 58826892337187)) (lf 5436465225) (lf 3195205) (lf 8486340029205837201436))) (node (node (node (lf 221195) (lf 136347495776296) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 127556636950536) (lf 3959857203) (lf 3959857203)) (lf 135805324288199) (lf 125351036649479)) (node (node (lf 47830433718291) (lf 1026926274868150324) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691372719) (lf 936849887898239002) (lf 106115691372719) (lf 106115691372719)) (lf 16510632114) (lf 112155958018059)) (node (node (lf 87046201075363972919820304) (lf 112163071557696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127557309112518) (lf 936839987327434790) (lf 127557309112518) (lf 127557309112518)) (lf 3326223) (lf 125351037157400)) (node (node (lf 59926403915789) (lf 738667307118723080) (lf 59926403915789) (lf 59926403915789)) (lf 5839151123) (lf 3244369) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 819749697295401004) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 7305658327697637818380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 128108541542600) (lf 105557411561483)) (node (node (lf 1269787) (lf 1117015860944044084) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 12348588064) (lf 106115691389105) (lf 106115691389105)) (lf 206716307161204) (lf 16643981323)) (node (node (lf 1351717) (lf 1008916274808094792) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 936845484885573680) (lf 51132458639373) (lf 51132458639373)) (lf 3227943) (lf 864776894657396764)) (node (node (lf 130304007577741) (lf 101165404733448) (lf 130304007577741) (lf 130304007577741)) (lf 6241755165) (lf 3424615) (lf 1026915279751708712)))) (node (node (node (node (lf 1597579) (lf 100062672109608) (lf 1597579) (lf 1597579)) (node (lf 11879702695) (lf 127554489204744) (lf 11879702695) (lf 11879702695)) (lf 6778806339) (lf 3506553)) (node (node (lf 1695919) (lf 8412724198492798189612) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 828753600967917590) (lf 16644571321) (lf 16644571321)) (lf 15906480301) (lf 9060401204)) (node (node (lf 10537361549) (lf 112162400469046) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 1044931881579446308) (lf 55530505183301) (lf 55530505183301)) (lf 17181802684) (lf 94563771711512)) (node (node (lf 127005875364007) (lf 15033172054) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 999907975236206660) (lf 7449862223) (lf 7449862223)) (lf 3440955) (lf 1026906483658752028))) (node (node (node (lf 188423) (lf 1008918473160097832) (lf 188423) (lf 188423)) (node (lf 4362477609) (lf 114361557975048) (lf 4362477609) (lf 4362477609)) (lf 127558718603428) (lf 94567060045848)) (node (node (lf 1204243) (lf 1116992771199516724) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 999881586957123606) (lf 12953559213) (lf 12953559213)) (lf 1007735) (lf 12482723851)) (node (node (lf 12819095703) (lf 9150503897146556252218) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 828755801064947750) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3260681) (lf 1116994970222805016)) (node (node (lf 102816082665643) (lf 15570264072) (lf 102816082665643) (lf 102816082665643)) (lf 6510223433) (lf 3227975) (lf 105563585773596))) (node (node (node (lf 1269899) (lf 837764092583641132) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 127557308121096) (lf 12282388643) (lf 12282388643)) (lf 9076870068535266394310) (lf 136348502523928)) (node (node (lf 84023517438318590189256710) (lf 1026930672914726964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7084410014100092207262) (lf 127554354970656) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2023543) (lf 123154362794070)) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 828759099868315690) (lf 13893214411) (lf 13893214411)) (lf 3424537) (lf 1026943867054456856)) (node (node (lf 11068532857727317475340) (lf 891789696731021320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 12618104419007622332438) (lf 3318163) (lf 126454307012636))) (node (node (node (lf 7527046286980775231620) (lf 837764095804915756) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802505339063) (lf 8781442889593360089100) (lf 135802505339063) (lf 135802505339063)) (lf 109412288176133265261609002) (lf 123154362794024)) (node (node (lf 10671595675) (lf 15435874356) (lf 10671595675) (lf 10671595675)) (node (lf 869299194305118384) (lf 15570763808) (lf 869299194305118384) (lf 869299194305118384)) (lf 16712130793) (lf 819740897712504856)) (node (node (lf 55528357437477) (lf 1035937872572366920) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 1071984266475061296) (lf 130305886871693) (lf 130305886871693)) (lf 3244331) (lf 1116978477548240924)) (node (node (lf 8707709976289488486564) (lf 4563664904) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101321375) (lf 3441003) (lf 102258474123304))))) (node (node (node (node (node (lf 1106053) (lf 123151745187880) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 765702099425329160) (lf 1433647) (lf 1433647)) (lf 53332555735073) (lf 3441009)) (node (node (lf 1302673) (lf 9150449846254446313516) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 8781541968785162420236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315742821) (lf 837764092583575563)) (node (node (lf 12550660251) (lf 8412553067204515938358) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 15569813536) (lf 1597507) (lf 1597507)) (lf 16712016057) (lf 10469212184)) (node (node (lf 125905692565637) (lf 8486511192379956658252) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756131049612) (lf 122058139484228) (lf 129756131049612) (lf 129756131049612)) (lf 3522861) (lf 7527046286976412385308))) (node (node (node (lf 872488965) (lf 1035930175722176552) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 127554757672968) (lf 16040452267) (lf 16040452267)) (lf 15504007363) (lf 3391869)) (node (node (lf 3288473613) (lf 9150611975841031946284) (lf 3288473613) (lf 3288473613)) (node (lf 103916399583387) (lf 8781415873493153955862) (lf 103916399583387) (lf 103916399583387)) (lf 16040902862) (lf 864791193073483830)) (node (node (lf 2214846487) (lf 123157516910646) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 936849888569327652) (lf 56630687899719) (lf 56630687899719)) (lf 3162371) (lf 112155286732824)) (node (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 1044949476047454278) (lf 13893198023) (lf 13893198023)) (lf 3408193) (lf 8264961085922410414108))) (node (node (node (lf 1630343) (lf 1026943867054456872) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 111055641018376) (lf 106114751766673) (lf 106114751766673)) (lf 13208400242012121219142) (lf 105562176487448)) (node (node (lf 1466515) (lf 102261695397940) (lf 1466515) (lf 1466515)) (node (lf 35738356244535) (lf 7674755344256643710998) (lf 35738356244535) (lf 35738356244535)) (lf 811091) (lf 12885426187)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453641) (lf 101166210383910) (lf 44535120453641) (lf 44535120453641)) (lf 3293453) (lf 918844280247222296)) (node (node (lf 1417261) (lf 936845487771353136) (lf 1417261) (lf 1417261)) (lf 114912724066449) (lf 3244363) (lf 109961632350236))) (node (node (node (lf 81000833945388945089052676) (lf 1008900880973856812) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 7305586270103599759372) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 9076870067985174806694) (lf 85769020735499)) (node (node (lf 100065692762246) (lf 1117004865827602484) (lf 100065692762246) (lf 100065692762246)) (node (lf 860289795624386718) (lf 101166478606368) (lf 860289795624386718) (lf 860289795624386718)) (lf 7986798647) (lf 1035951068658057312)) (node (node (lf 12013838499) (lf 8265060189303468556360) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 855785096081817648) (lf 44535388921925) (lf 44535388921925)) (lf 3440925) (lf 15435874328)) (node (node (lf 95119232770189) (lf 747680004065902600) (lf 95119232770189) (lf 95119232770189)) (lf 14966939803) (lf 3375461) (lf 819749693805658152)))) (node (node (node (node (lf 1597573) (lf 426024) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 127554354970632) (lf 7449485359) (lf 7449485359)) (lf 15101321425) (lf 3391859)) (node (node (lf 1433739) (lf 8265060173910305767468) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 101165136347158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 893005) (lf 94567060389932)) (node (node (lf 18143888236557) (lf 8412580088802280210486) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 127557308121120) (lf 5570617411) (lf 5570617411)) (lf 1007725) (lf 105557411561496)) (node (node (lf 1026915284114751620) (lf 1026932872340865100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 999907981276201030) (lf 6376005711) (lf 6376005711)) (lf 3424565) (lf 9150359765465805717532))) (node (node (node (lf 4630618117) (lf 900825483422728232) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 891809487940616200) (lf 1450033) (lf 1450033)) (lf 13134604257418382426180) (lf 3506557)) (node (node (lf 5435957257) (lf 11543593004) (lf 5435957257) (lf 5435957257)) (node (lf 855787295844221098) (lf 101165136642070) (lf 855787295844221098) (lf 855787295844221098)) (lf 131407076245678) (lf 1008906381149601846)) (node (node (lf 4228112411) (lf 12214681654) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 127554355232804) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3350935) (lf 426008)) (node (node (lf 1333091880732508196) (lf 136354475212896) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 1071984268622544976) (lf 16040714439) (lf 16040714439)) (lf 3522881) (lf 7379535384781250838556))) (node (node (node (lf 79791760533807327459983364) (lf 1117018059967332392) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564995944592) (lf 909835981346619400) (lf 105564995944592) (lf 105564995944592)) (lf 135805726957799) (lf 112155286503435)) (node (node (lf 1286291) (lf 918839882200645684) (lf 1286291) (lf 1286291)) (node (lf 106115691405495) (lf 828753601236353050) (lf 106115691405495) (lf 106115691405495)) (lf 2023651) (lf 1026930675263766600)) (node (node (lf 53330676293657) (lf 900825485704495168) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107132035271) (lf 999900283486847014) (lf 128107132035271) (lf 128107132035271)) (lf 3244303) (lf 1008918473160097816)) (node (node (lf 26941055082509) (lf 122054045843524) (lf 26941055082509) (lf 26941055082509)) (lf 1008921229322190992) (lf 3457357) (lf 8412724189696705167388))) (node (node (node (lf 112711552868493) (lf 7084369473998944649260) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 1044925282898968588) (lf 30239992635415) (lf 30239992635415)) (lf 136904835899593) (lf 100064618266664)) (node (node (lf 153933775577110) (lf 704564) (lf 153933775577110) (lf 153933775577110)) (node (lf 175926223028256) (lf 96761587040288) (lf 175926223028256) (lf 175926223028256)) (lf 16577781943) (lf 15301640203)) (node (node (lf 15235080355) (lf 112163608428616) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140421) (lf 127555698294832) (lf 51132727140421) (lf 51132727140421)) (lf 3211553) (lf 85765396955164)) (node (node (lf 97318390243469) (lf 936831191234035720) (lf 97318390243469) (lf 97318390243469)) (lf 1654938) (lf 3539301) (lf 918828887084204072)))) (node (node (node (node (lf 1597575) (lf 918834384642424872) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 891803990382395400) (lf 4228243495) (lf 4228243495)) (lf 1859683) (lf 3424633)) (node (node (lf 1695879) (lf 112161729380396) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 738672806824542230) (lf 136352328261814) (lf 136352328261814)) (lf 7315497005) (lf 102258474123275)) (node (node (lf 10478164982626875817996) (lf 8265060179407863906358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235375299) (lf 1044926384021225508) (lf 15235375299) (lf 15235375299)) (lf 2105581) (lf 327704)) (node (node (lf 88858040197222780681601030) (lf 1117004865827848268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 130857454469230) (lf 7449731147) (lf 7449731147)) (lf 3359031) (lf 918820090991247388))) (node (node (node (lf 1351813) (lf 1116998268757737512) (lf 1351813) (lf 1351813)) (node (lf 35737416605737) (lf 104465953177608) (lf 35737416605737) (lf 35737416605737)) (lf 130307766132901) (lf 109960223064075)) (node (node (lf 11879456909) (lf 100061329932340) (lf 11879456909) (lf 11879456909)) (node (lf 12953559227) (lf 1071957876451164182) (lf 12953559227) (lf 12953559227)) (lf 202317522370608) (lf 102260353220615)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 8781587017975575740452) (lf 927851487757353094) (lf 927851487757353094)) (lf 3178761) (lf 1026922976333217816)) (node (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (lf 6510223439) (lf 3227973) (lf 9150422815860589019164))) (node (node (node (lf 352267) (lf 868392) (lf 352267) (lf 352267)) (node (lf 3557187603) (lf 936859778536783880) (lf 3557187603) (lf 3557187603)) (lf 128108608413863) (lf 125353386082328)) (node (node (lf 30238650343447) (lf 12885426228) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372703) (lf 1044949473094664218) (lf 106115691372703) (lf 106115691372703)) (lf 991349) (lf 112157300195339)) (node (node (lf 87046201075363972919787536) (lf 12885606464) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1663051) (lf 999890383050145830) (lf 1663051) (lf 1663051)) (lf 3162391) (lf 126450683002904)) (node (node (lf 11068262641749675245580) (lf 765688905285599240) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 47834326425623) (lf 3342673) (lf 1026906484061798428))) (node (node (node (lf 6346382602072256233604) (lf 100067101294636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091763) (lf 1044928581433901068) (lf 105015777091763) (lf 105015777091763)) (lf 136355080093896) (lf 109960223064104)) (node (node (lf 10404098780955983101962) (lf 15033172020) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 108863999754272) (lf 141300197744825) (lf 141300197744825)) (lf 206716307161204) (lf 85764591550488)) (node (node (lf 55528088969251) (lf 9150593976835685220424) (lf 55528088969251) (lf 55528088969251)) (node (lf 100344827939109294114947084) (lf 999895880608284720) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3309863) (lf 918820090991149084)) (node (node (lf 103915460010125) (lf 84666958954504) (lf 103915460010125) (lf 103915460010125)) (lf 1826911) (lf 3457383) (lf 1116987273641295912)))) (node (node (node (node (lf 1335443) (lf 12214255656) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 101166478606344) (lf 12819243183) (lf 12819243183)) (lf 7181492323) (lf 3539321)) (node (node (lf 7600842271574581133446) (lf 1008900881645305900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 747680006079299606) (lf 34638576050203) (lf 34638576050203)) (lf 130307430383788) (lf 136348502523956)) (node (node (lf 12684861595) (lf 1026920777310191670) (lf 12684861595) (lf 12684861595)) (node (lf 11953832472922519257092) (lf 8781442902787499622436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 17249018081) (lf 1008900880973791256)) (node (node (lf 819750800901554310) (lf 15301640278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448523) (lf 127556636950596) (lf 14027448523) (lf 14027448523)) (lf 3211583) (lf 1116978477548339228))) (node (node (node (lf 319495) (lf 112157300195368) (lf 319495) (lf 319495)) (node (lf 3288670225) (lf 122058139484168) (lf 3288670225) (lf 3288670225)) (lf 129757741858980) (lf 94560952975371)) (node (node (lf 1812127763) (lf 12214255668) (lf 1812127763) (lf 1812127763)) (node (lf 12953559197) (lf 127553415708694) (lf 12953559197) (lf 12953559197)) (lf 974947) (lf 900825487650652224)) (node (node (lf 14966579351) (lf 112162668904506) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 828759099599880230) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3326217) (lf 12482723864)) (node (node (lf 102815948431523) (lf 127554355683364) (lf 102815948431523) (lf 102815948431523)) (lf 6510223377) (lf 3342663) (lf 7527172387765978988572))) (node (node (node (lf 1400971) (lf 864785690750517292) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 127558247759880) (lf 12282388627) (lf 12282388627)) (lf 9076870068535266394278) (lf 1105944)) (node (node (lf 84023517546408279781031942) (lf 13422362676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299327662) (lf 101166210138144) (lf 864796144299327662) (lf 864796144299327662)) (lf 8121147495) (lf 125353386082390)) (node (node (lf 3422871587) (lf 125357211287616) (lf 3422871587) (lf 3422871587)) (node (lf 13758980291) (lf 1044931881982099498) (lf 13758980291) (lf 13758980291)) (lf 3490073) (lf 1035951066443415576)) (node (node (lf 11068532859376786243596) (lf 936825693675814920) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1843401) (lf 3408225) (lf 1116978477548781596))) (node (node (node (lf 385055) (lf 9150422824656682041388) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 891813890684928012) (lf 105015642841239) (lf 105015642841239)) (lf 109412288176133265261412394) (lf 136348502523944)) (node (node (lf 102814874558611) (lf 136347495776308) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 130854232637472) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16712130745) (lf 918820090991050776)) (node (node (lf 55528894308389) (lf 126457259802696) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 936853188446388286) (lf 130306155323533) (lf 130306155323533)) (lf 3391789) (lf 10469310492)) (node (node (lf 8707655931444491223180) (lf 108856349032456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 123160269275294) (lf 3457387) (lf 105557411659816))))))
set_option maxRecDepth 524288 in
private def p20168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30aa141c28304fe1352635c3ad067d31a61d6833c98cf15640a94c57875a0cda628c37100cd31361d08336988f099c2c685a705d907e60fc81f70a390bde17b829c981b16d41914bff8a962ffa0b3c167031108b611684ae980f021c1734c059796063a0ffc309065907ee0ff851b03f52f6611682e28c67007c0c74631827a03a2317c5150b5e0bba098c1310a9518b611682e48c5318ac2f084088c4f030c072428d86820f92142c28509a20a322a3c0530a8d188e0298c048c430294603461987263142308c0af1899182e01b8bd88c07011c62b45ff871a311a2fac50d1819120601b818880a300ec028404d80760132027c03b009d11fe285847e88fb142c240447b8a1611f20cbc50b08f500fe01f819680d3014c03440f780aa03da07cc05501f10cb6020832c86b701641ad432b80820caa198c04106610cbe020832e833300fc0cc40dd807a03721acc05906b1019e029806684d7136c135426789b6099a150c50d05410a9628682a48547143415144fb89ae13ea219c4d9086510be26c842e8863136421845eb8c3217d22aec6190ab9178e30c85ea8b9b18a431345c38c5217322bfc6290afd15963148564800b1844002454b8c42152a293c6210a4d16c631085c28b5f16c42d745958b6216522c3c5b10b0d15ae2d8856a8bc3178c2f045c18bc617022b4c5e30ad117e630585fe8bef182c2fb45cf8c16173a2f6c60b0bd9133631984cc8be318cc2fc45d78c6617c22d1c5a30bad15ce30185728a53188c29445b58c4616d228ac6310a2918ae31785148c4f189c28a460d8c5a1452295c62b0a29133630684cc800b14ac00245298a520012293c527000930ae055803b1855304e26d8c1297bb017c5ee4bdb806e2f6a03ec05b00f901ee02d807a833f01140cf436380c20d8a0d1c0450345068602281a0834b01140d241c580be07120e0c05f0381070e02f81c28673011c19c40eb808603aa03cc05b00f101de02d807681cb010c072410b80ba042a19dc04706750cf6023833c97930c4c5e44c6589321472631c423063130ae615804c98c316442c1c60b0b05317e2918c5d857a2eea5fec089095d168624e8380867f011c19f45758a0e0f92181c5750c22168217ec3030a320bf22e4c5a30b91158631085608a8f082c0538bfd0396151a032c053014e073c016806498b702dc1264c5982fe2f02258c227096115461d68466810315440404c5781760e8404f4c05980a01a262ac09f00320392629c5b90a6d314601d80590a5e31122e2c6230b89313e02f821b013d31361a483c09897022c04e824a9893022c1264c45871600ec1868c44988f00ec622c3470659310e1d584ac8aab15540404c41810e02641254c3f8a761752307c239047620e22a5c54b010115de314860f0999151e03285470aed30f601b80d2987700ec0d48029009930e604d8099095930de163873e980300140408c010a5130d60618c30986702741e84c31808604fc07245b78c2216da617c1650401038e06180e28b7f168c2df4c05980a0202616c165031115362a68080985715640a84c2984f20c022a2c53b0a89309604c8c248377015c0dd4c27846e0bc22cdc6290b353096043824c984302dc61045dd8a0e0a722a3c5dd0a8d308e30b85a8984307bc12544f789ee307e28a86150c52189a60ec5910af7182c2bd40e78086030c0734c1b88d210ea60cc34f0799305e11e82ec8c2f186430b45538aa60202134c4db04d1305626d825504d1304e12a8266982308b42564bf7810e02345fb4c0d89b63032071c043027a038a606c2551819303e30885748ab315c429dc6110a7503a602180e881bf00f4040855901bd3036133816f0545166631985989817026c1734c0989b6099c5f784f68a87188c2a14c07824a043c0408067180b152c31085408a5f16fc040852f0aa9153e2a780808b7b18442de4c0380c20e7c04f45598ab218442a745578c42155a5fcc04d01022fe429b45638c46158a2dcc6210b713006311854c97ff15b40a945fb816205440408bf90ad914b6173821f060909ee2968576832318a42fd40e384f6038a0c5c18b001a06425fec15d032d2fee12180810b122fe6310854a97ef00cc03b460981120b9a299c5330c112fd6007802303111896312851485c30ecc1c042df85c2026416f4be781360b8a0b7cbe70b3105b60b6816f09a92fce1f9814708152fc626f84f497c32f842cc4bef8c2a1636314858c97db05042c782e28a6b178429a85ad05dd2fae5e5802497d3053c17745a58b4a165e31985968b1f02741ff45318b1e0bbc29885a897cf18cc2c54be584d22f3628a8bcd0b1d2f8e06d82748abf14d42af4be18c66184a2ecc6330bb12f7e15882b304c2070a120c6190b1d01b60368122829709040a582f097bb088c0e143d389320e021e5c3cb01160f4a0b3c16702ca0ad25edc0c701a52f66069801f03192f5e15c82b497ab0af428e4337808e0cda5e9c44b08aa13525e8c091012e00925e7c5150bd62f3630c862a9797059c0b484d49793011c1d383368bb718842ed4bc787460f425e2c2c10a392f0e15f851c9783135c27b8431177f18542f4c6290bd12ef628a85830c1618b25ddc49d0a3913e626b84e109f12ee626b84e309f12ede248823b09752ed62868259058e0a825d9c23b0922076227ac4d709e92ec61dc83bd1315) (ReplayFast.packedGroup 6 0x13f4283804500860a2c128827108de11b432086390cae366c32d42718c92035e33b84fd0a0e1b2c022804301ae0a1414582c504b60f8c35a86bf0d9a1a6c2988c1481af1b2c04286770a0e025406b846d049a09c46ce866f0d4e2bb2138c045008609c436186730d8a036c0ca8a9c84e3011402182710dba053c06d867d153909c6022804315be2a3c06d86ac81af024c36586770a0e2b240238045008600e431b86cd0d522bdc56f89fb151e0e3413880af01ae036c579862d15fe0864297832e8cef1b2c5c180450d9e2ea436880ed07c61afc34d86770d1609ac2c685a715ca0bc2368c6cf0d961b4404b809300860ffc5494ba98126025c5d483ff14052ea636786cb0da30f8c36646cf81262b2404b83ff0da11a2e0ba817f02f61b3c6c7868a8d971b2c5c1cac907c62e0a5c7c4951a8d2e0e32986488d971b2c2838ac9012e024c1f183ff0da62e3c1a38a3e96230d1c1a48b828d972a8c1f186ca954713b41488d4e8d972b243658aa316220d1c1a18a4c9623011c52a80470086012c6c98ac48da3011c3688ba895472b245888b8f0da30d1c52f46cb8d52010c365804515461a6c0218007002a19dc0ca86d109d63634367818d02fe2a62329c3bd0ca5311e1298c469b4308f41784c99861232626cdc17f1b351a9e11e86a69b3733dc5c9cd3304cd1b9e184831e8dc30c24357c5390b6a0c7a33ec6af0dce065433e46438c72366c32146ad8dc21ab40ca867a9623025c04983fe9593025c04983ff0cbe0f8c5c985071592169452d4ac996222b225c9c3e317252c460768b109593010c5644b8f808e2e3a6cfc1a71469063e0038015093212740c74d9d8d5e053c35346cd8d9a19240a786be8dbb1b740a786c29b270a446c946cb81b61b2a6cdc1950cb5366604a80850499365e15b83009b2b011c0218ab1147603b457b4d938c7219ec06d866e9b2306ac0d48b1a9b1f126c2204d8d808e011421084629b17011c51d81a9164936260d58b6a97272e4c2d2c097010a0f42177c5a505dd361e12d8d8585720ac26c1c13701c936061ac831f0b6e171a572c1ab15c92ff60458bfc814f083c053854e9aff05b40cf4d7d857614726bdc31709a935e608e8cda9aef00dc21f4d75829e308c27d4d73823e336a6b8c3ab062e0d8a6b7c60d0bf2065a6b6c5f10b1535ae072828e99c30adc6704c55808631526b3c4931acd2f562918bd49ad3106c2174d67863a10ba6b1cd630bda10c4604c4bf099230226b2cbef04cd358e2c8861b04ce130427a4d618a36357e28b83009abb146c6adc123006601ea6a4c4211a91356628b84130711355e250841f032d0806160849d00ea08026aac22f096d34b626d8d2c9aa7284c5a38345169135462758d4f8a4214226a6c52b0482099a6a5caa9167e09c45b34d4988d610e26a3c17d086530ae0928c2a9a8b0afc0914d438c2a13d26a0c22f03b534fe30a8d3d8b1a305269dcd0504d134e624d851c9a6f12146924d35886234ce2f685909a63094c1344d2f8482304a696cbcd182534ae048808d00c201741ff83ec9a5318542c68c129a4f138c692c4d709ed348e15f8d1e97c7106c21844e989d22f8a690c06100ba0fba68fc05b00ba048a68ec0090036062268dc0270099346630685330969345e30685ed085d34562fc847a9a27002400d818c9a2332c423d4d0f83e2092a682c5951a09343612a8be49a17023c041824a9a1314cc3064d0789ae13d430a85e90b9a130c2184d058c3e13d2681c22302d60682263c21d19fd075625f84c707b505ce26d858d0b9a0754135417182e205cc26a4d0189aa05cc15a4cff82c6068267ec087079d0cbe222832e99f701641ca854a83c700cc05b81e300f533e609c82ab8556042a194c3af067904b605f812d007a15342a780df0a52303c194819899ef123466f4cf5977e13d2679c4b719e314cc30d462b8bc218aa677c05f044a027a676c42719d713bc26a4ce9826e03240754cd3874e334a673c2e3055231ca672c1f5049f02dc03d4249849e02241244ce3848216a2670c2cf04b60aba173c21f05cd337e20c843099bb148428e4cdb818a042a2b2c5650bbd336611282e499af0fec1b14cd581720f3a669c313067133462f185fc999f136c3064ccd8c1a14cc25d4ccb817201ea664c487194d1896247852a88ff122c31285f108fd331e30685f908f916762ce8241182933161fb83ea9987122c23e4cc1877632fe2478376997b10942118024822f0fcc08b4cbb82060faa65cc05900ae121423f4c2398460bba65bc23b03b532d615c851c9967161c0ee4cb18bf21832657c515097a13d2656c2b70a3932ae12a82a4995305940e14ca780b2015c6514ca58c2e17f208bc05500a6052408b4ca3883611f2650c00b0311327e01b818c993b029c1b6802f00d1326e053836d005e188a64cc02b068a0cb4629804e992f04dc064810a992b12741c344ad811602242564c93843e092a648c0a9005e0dc40344c8f849602741e64c8d810e092a645c13d01c932261d183fe990f07cc28e4315862a1352642c21f05ea3202641c3a10671320605d824c98ff043c0a84c7d871e152a63dc48118f3007c0694c7785f214722a2c02706920dc4027854500cd31ce17182e5057631ca63ac1f50a3931ce12d82b498e30b4c04f4c6f86120caa636c0e500420cda615c027021e)) (q (ReplayFast.packedGroup 6 0x104c2fa812b0c4214740aa8043008e2ac40558007002a0434160804d0312362a310c4130026001c28e80d307c2194a2fac095008e00e40098007002a2bdc58685070a5e147456d81ed0352034c06b84b9021a0aec14b8a6d15e20704136854715d109ce13985dd86220f5c1a480490682011c5c68ba70a5e1692026c0ed18ce01322d2c5070ced14be2838015053a12045ea83e4862314bc1eb802b0692012400b8341012e02540428047008600e400a864315620c4409983cd17162bdc1b2849d06fe0e5405581c314fe2d8410886230396092c5b5452f8092011c021852f158a2c340768095010a011c31c81ab03522dec6878b328a5f005c1a085070a5e154e04b80850aa514be28b83f7082a0f921ebc049008e2c04023804307ae2ae2146c50705190dae2108438831f186c27d404980860d140c78647031e012c1a38345002e010c024836b157501262d284130bba063c0248345002e004c00385f507b203b4297851d03da034c25c868f057e2bbc11d86c28a5f0d140c780ed160e141c2ee83410a5d17d61b283990682010c55f8a910a0e14bc0218045153e00e400980070a3a07b406980d70972047c5328aab151a014c10586208b4b063c1a383450682010c2fa85a501da15d455f45a58b4a2c0a2fac341008e19220c7c01706820d141a385dd031e0f64328418f812e021402280430026001c5578abb153e2afc283865d07a213ec20084130c2a2a442c680ab0256034c320810d182a054c3228571057614ec28e8c3b031e2a5a2eec347068a005c1a08097010a010c2ee865107b217d22eec341068a0d1c04b8085008617742fac3cd15751776025836b002d170617d8c76807f056401f4531836e2ed21a5c5c1069510de2ca826a87b70f64372436b87b219ea0f6c013000e0b0406941619a6610ca0aec1ed09010556009800701a504b651381cb0d1d035e04280070c5900b604a8015038e070401689d50392275a05acd051a6100b60e581cf140d005e06b834102c2005c2078413147e280c52f80950a0e00b45198c810ce631da016c04313e2049c04b80850026001c05885dd079a292c3548365008a286c105804714a6025401c8015062212741bf8a59038627841c98a25005e072c311401782c2055400b8a5b0686292a00bc0d702c205541a0841107b60d0c0168017147100b60228a14802f005c0168013000e293428e85070cb500b60428007149a141c23c8499093610dc03d8a0b005a276a00bc043016a29344f589fd024e02cc283838d007204b451080570422152c2a08479012e021400b80070932126c21b807b06c6282c4ed8a47039a0dac034412d812a00540e1849b08f102d6526851d0a0e02d404a8013000e005406982c10576070451040b5871a02d451684b9025a02a40598c8713a502d61c680b5025b057410880570086004c00380d30a3a27ac08f829713ee09b409644b9812a021412543db81ae10440b08013000e28f452e85070d4e058451e8a5d0a0e0d0429781611492004c00380d30db20f6c1f3811d14ae0db44ef43db812e005c1b183ee864b040c12d82b082ab0584023815514a107560ea844682ab1b940b08047008627b451d80d714a627fc0598a550a0e197c1a084110d5a035406d83250d620a74023804313da049c0228a170026001c174867f0d3e034c08682bf02aa14742b786730ac628bc6b080f7034e0b1416785f50d710c9627084f50c2a184c2c685d907b609a4351416181ae011c021816106920d141f0832515822c241ebc0ed0cbd0c960238043081e2b0c58580ed0a610c4604b808506f20f320b0c0d70d5a1afc207804702c22c445c2416181ae1ab435f840f08221b141888013000e0f84328865d09c2058428e864101a60aec322826f9a0a30520b0c65d09ae138431a80ab008e01140218039090619345cd8abb16aa272c193832507ae13d430d86130a6605841378219041612e2326c48309c2011c1a38b9f09ea185430985e90bb207542178657086e02540428007002a126424d864d00f618f40e183b915062d8c0e68b2c8d8b011c580834716051afe5828047173a02ac1888045008600e41a38ba107c2194431a865d157a27344e78b8716ae0c9c19284e107ae13d4309816104de085c1058b99190a2dda2a9c3cd0a5f126423c4311808e010c18883470a5e2ae2188c311157603b45814311881e2af40768b04861f1304134427b8c2a1634698427386821692137c1270102154c2b9827b024e066413680db05360ba40ab416182c2057c26640df888a08642a785bd0662000c188830f01be09cc13786b589ea133430946ad8802035a354c51d057e034a353c65b0a391a2e20d8487086119f66cf8a1c8b83170430e467788f211dc210843e8ce7025404284790936092a337c0550c41196e0698653857e0a7206bc34101ae0f92232c58d04d5118623284cf08c119262d286428c8f2abc0768af48c872e3431bc345170918b6090807687b7132c26083da8a63197432884e109f61854309858d0bb2190413484cb07b514be0768b00861b127403a838885930c341ac42a185920a8214bc2bf052d0cbe69f84fa81af2b2433b850701ae0cbc1a3846f868628e2197c5071b2a194a138cb111475035e365867701ae09c43248507012a0214022846d0c8e18e41268643047a2cfa138c0d70cee) (q (ReplayFast.packedGroup 6 0x276e0c0817f0fed275e01980b700ed01c6038838893ab0ad4158822503850c3e26b830e9343137c27089a093a70b1415949cf87e21f424e6c4df1329211e0bd88468f17121c245878a939734d413548f591ea0fcc3cf49bd84b60b6415749bb87ea1de24c6c9bb131a0fd43ea49bb87e20fcc3e5498f934e0fc44c947978f2e23841fa879a8f2f0fc41f987969243096c27684d4920f121c67a8d688fd706040bf87ea918f13440cf84669137165444d46b584a61ad2452c17d1781226e26082668e4721dc44d80db0e45224626d8d4c8f0305fc3fc477b8bae184a377cd3304d51b8e12d85a989de0a2a2aec5a90aba03ca360c6c117711b7e0a481450e551b761298266886f10dc28a46cf890e1b3a36cc48b0912218a36bc2b704b60b3c15846d18da2125424988928da3229424b898e8d9f122c24488908d9b0e7c1b146cb84b633b2362c313074e0d8a361cbcf08611b061298d648d7f142c20d84871add1ae61cf83d08d6330541348253120d1ab60a481450eb91aa627084e31241186630c87b88d4f0af466e469f818a034a34ec4d709b223e231ac2c70c691a6e00b86d28d2319dc220468f89c213da346c21b038919fe24685a48cf70f1c04f46798a3e1472339c4871945199e07d81228ccb143426d8d0c84e7137c13984a6861f1734295861504820c3c27a465388d2108432946618292046a1b5c46906d519760c886050969196e28389fa8caf106c188465389d61172328c5fd0c9b0904135464988ca1852322cce305e1190e007818c82df32ac0b78c12888f0c9c223464189ea18f627088ee8c7309ec5dc463598462ee2316c187087d18ae26482a48c4705d41354621802e1a6a30cc1470e81173e26c85ce8beb053c37d4565829210342b281148bbb05ac11181c48b9f142c243841b198d170624689b08b4b307c27d457589c622fa2a9c50d0a16231a2a3c50b120115160a4804c814f014c053452f891a358a25cc0af0c310c462468310815302a462844af8152151206fc38b01bd12a60648d82894f12146ab4085889a02121bec37d03d611fa1ebc05300ae199c33083d70cc911fe1bb807b001a003c0e1809d06c50f6e02a805719550dde044808b0386008c1b141dd877610220edc6a50de2120c0ee81db06ee329c1ed416382c6067a1edc69509361bba1bbc4830a16136c65841db8a16136c02c805708fe01640298057177a076c259860d0b9e0dda0eec1dd09321b6a0eec1dd0ddd0f5e6538181196618020eec48303ba0f5c24e86d7194e106c2fe85e3062219e20eec48300ae014c0c081dd0b0209042c384db04ce131428a43d789061a44653841b0bfa178c188866c8663096c143431182fe10c214bc22f06090a3610e81a484ef007c005818c84e7329427a4211897633c427d41ed875612c20aec485091e12344c7415592fe12844c041338276336a096c4290049037e185836706b103760b58bdc81af035c06e878102fe1e2a06ec17b02fa1e7206bc76d0ef606043b74095894e02742544085899e05b410e81a0809b18ac206404984fa011e13b84d4808b104c28e404385e210342f085ac807304cc1ec80dc805b08ec17840178682025c042801707a20124023802d147628e41a18a3c805b0124016804714aa29341a18a5c805b0a3400bc049002e011c01c804513fe27f41fb8341140a141c01689f91b3205742e0402d808602544f283d9140a141c209834101be147429780d7005a013206fc3f702b902561a18a00808b00e402489fa8073011402480170682011c09580df147628e41cc8343061228f404a803913b2035c13940398a92025c04280390026014c052802f0aaa085c10883cd146e287c1b28067021a043c67c89f4812b011c51d804313d20f641cc8097012a16fc1988443088a12bc52140df808a012400b8341012a011c01c801501be291452a850706222774017812d0a3607b429781550972283408682bb052e28bc0e0826d034e151c511412d808e291418889dd005e029409583f707ae104c096851c87af011c4ee8a45082a294428b852306e214bc1c48d990d820814517823b0d190c4628383f701ae09cc20a85170a5e19da139c41307ae147206bc1ed01ad04b604b8095010a011c01c8015079a0d9424e83790386293c51183950422188c0e5824b145d037e1a08049002e09cc1fb8517082a0f5c096812b00860c444f989e3014a037a1ebc097010a0dfc1e6431187c2005c1fb827306820572139c017009204b428e841307b6010c4f5834313dd057628b85530829037e0298049002e0f641f08399008a00e44dd89bd149a0d0c52e84130a3a120c37180df09f633c425a412d808604b44f981550a0e194a096c3d9012a0054139831107ae278c0aa815d03da0aec51a81c102590f5e28d8007002a141c0c48bd505390c46003801503ee0622139c3d90a360d042d2851b141e11040f6868f0d3a060436f404d83da1a3a016c02d05760552022c049002e0d0402380450086004c0038a171426279c50a83d90686286450e84130a0e0c4428d81ed0a5e034c06b84b905761a3c0168a1080930d040238045008601241eb8349009a2d245508b5916b6141c2ba841315c203b413983118aa61472139c045008e146c0f6852f01ae12e431e8b1514ea073c5a0404d87ae00ac024801706820c442ee82730802) (ReplayFast.packedGroup 6 0x1102658c37b0066332a657c0c507d50c661af83189957089c0e24ca787420cf2651c84f101a06043fb49ff82f605f447c48b993fe12ea439cca3117205ec4394ca382fe05f442d4ca19616034a64acbcb193d07060b881c09917009c0274c87810e026c1e64c1b8276042a3e8c13f01d11ef624d84388f771f44381814f0f75088e2108c1a82d705ac111819e874f0e9c189833e86e70dcc0ef44c7898e25743a281470f79131e26387d5028a1d82263c14f02921c1a042c085098e10fa204c39d072210225efc22b03491ad626d86b494d7145c1b54a5f89b2341c25f84bd0d851bce1f583ef062e06ea374caa7039a29aa372c36709690d2e1a584f48cbb19740cb46d386f6335235dc4d914bd1a8e242848f107d19a615d82b300be35f424e8bde8cbf05b40d1409789c209ba049c49b1a91005e1f885cc8027040c15d82b0800f025c04983ff000e1a8c37480170dca197c27c86150c3a16342f08bf30cd232ec00942a384aa0a8a003c6e5002e1a8c27c86150b1a001c009cc150d75001e1fb8013000e32ec0694559815605442ac804e802f005c37983e30da513362c6850d04aa132c2664c859426111451d4c7780ea3252564c48715912a5e2438a9698e7148c20a49eb890e35a221dc49b08751a7626d869c8c8b0d24015804e8ad705cc4f541d38c8a30520b9c50f03a605cc2b549eb8b9a14ac2d3824113d60bc2123c247048a027a638c1bd0565102e0a483f30815319e242848f132d018602d8061070d31466698c830701004615d805d00be02340478c73002130ee2118438984705041714c1f89de118a5f2c3f10d1d2f8e0678024887710940c2843a96f32de44b24bdd968a06a451b4bcf87e2200a5dfc1b703b12ea66b6847a97430c9c4d14b9d8a1a142c4a54b9b80ba017c15a4b9982820ac21f6cc8907d92e4e46588fd120221b420f81b7198502a601780a8971f007c6504b8b884610fa112c22503892326464886a970f0a2c645828696b32d644584b79929a0b1c4984b7586be0e02518ca3116ea0d145bc410182022e0c5c2c1bb07dd2e0e1f483eb06c604045e84b7b89de2d5c26a482190421ffa5bbc49703bd2d8e0a78c2696c305ec0b74b15962a28246c88b1296b705ec0d748ff82f6304a464c8c9036e23fa5acc9b9036e25325abc25d16b12c565ab8b1496b3097c0124b57835a069c5094b5594822dbc5a0c1ab16a12cb603a8384962b2cfc6c88a2a9043304c4104b0b818e1352584c52503f127164e28ccc960b01ac0914b0389c22612580c9a109e92b962928cb494eb0b4463849cb8302272a310c3790a3905860b0826685cb29d457282e509f618542c6825104d10b9657282bb0c42127c172462194160f7c3108a8d81a2040c54648cd919a2bc620d8d6695df2bbc5708d6295df106c3c0818e95cb2b944ea4ae98c922b860c088ae95b706cc56d49d594160aec08189d500462b82572ca0b0576040c65d82b113aa0ad403689fd07f600546774ae19976335c1f74adb86ae11f2546cd21151a0fba53aca0b07c226e450583e1115a240c4ed8a7504d52b2620d819685cb1474505852304b60aec0818cbb07de0ff41fd806106c6048c172800f011201ea223c4a1088d27f615d80fb13f92b1618e8b8e9587267c347c4d70d1d04b6213812c914b106c24388a4831f063c2184abd84762edc20382f09563121c5584abb8afe169a456c495090e22b255cc5b10a81063e2f6818e955f2abc27d46b589c61ad233fc4d90cfd2ac627a8aaf977e2f8a3c0c1810f012aae13189d48f031e044364aa18776013254fc41b06221c5a016c5cd0b4e00b254bc41b08f529fe0bf8a7e9527128447e4a919a0227523ebc4850fad2a361af8260950705f43854a7f8dba29d66998be294db0604532cb9317c5297e306841b1a29156e2c6855a94b7107c27384a1032a112233dc3c30cf51b4608183ee8d9f1b3c3684a59845635fa52bc357094d294e11e821085c30d5c1704a51847212da527c239042109e613c82ae949728841f74a49856a33641584a47847612da522c23b047220ca172c2e517bd15f628589b883770ea41b1415b84a62862002c15b000a15f40dd4a3f82ca2832472c421087921a60a782f08db31b644728868942f108467544f7942e165413384c5098213da038c49900e128ce11b82ec93fb02344fe401180ba004450d4a2784c20aba512c3bb077a2362511c41f094211ea505c2bb141528861d483fe943f151c50ec4d70b49239624b88e494370ac4159805f04c30984131802483bb0fc40ee4a1989b62f9250bc61f195d28561c38a1181720f42506c21b0385282e6908cbb02060fbc1d489fd07fd18a61dd83f10c51279624289e49127121444944cb899609a2503c25104cd280e167825b1ad528060bd826693ff181c30b84f4875f118c22f83af066d27f604c814117bd27e624c8d4893ef12646be49d38366274a4facbcb031127ce0bd86dc8ad7169c178411b829215ac08d49f1893210fa4f7c56b023127b62908cac93d7073c13549e787e60fc43e449e5892222ba449c48f0922224a4f1c4e3125d278618784bd098a34ea297c1810a5d01de01980768c93192427d4115828e04523ebc8af092a26ca2b5c4db0ace15ac1208515098a09a23c6c7d7092a1e322b2c3f30ac9277e0c0817f0fe52776277842909a9)))) (q (q (ReplayFast.packedGroup 6 0x27a012c007004938ee0a48da09c7308f471bc14505e1321e60082e4882b321c20a46a7893a1a9a71ac49d00ea080a719c30d18ee1a6c05d86b89c630af41824e2f8a16260229ac535081936966d280e4888f107c2234e2d8a460afc1824e2b890a2872523c4a1148d0c9615d83249c53126c5e24dbd89be36f2683c5e90b1a341c1884dbd890a1284679469b858201d424e8204800f1a6c1ef8006955b0b1c5564b2b964a11145954c97890a36f252ccc97019233a409b8a028383135415681c088c7134c268846314b21172668c50716350ed625183b50969219e4f58cd11591211e42388669c4f0ae415748378fee08ec41b4e259902027460e49bb87e226ea711c50d129937e60458df89c43103c1e543ab87560d8a098c0550261367e09c82a91b3d387e043809b07a134a669484f4994b2fc46528a229c3b1e0470dc80f1c3305f40bf886c8a9f015c104854e983b02ec1e849b1983a06c222fc4d109a6117a456c8ad114e122c4d84e1782ea304a70ac3bb0975384e2108dba9c2312144804e0f890e335a68dc48d1bcd05860bf81609273028c68d47b192720fcc3d84e0d90b208f44b240a5814a01a25c0c4d305152dfe5bf8b6709662e02705c25502fe2992704c4d30871381e24389989acb12143f04763891a12143b14cc589c62472660c0f5198903ae06580ea948f124452340af828202ba645c35f1ac92efe2458bbe8103015c0404101803e0402172c42b05c90b261c982c886b70d9c1ad4c6f871a31ba369c0a3191500761cf86d2801300740044a65890e299227bc4db09ed0406005810094db122c53640118922293a004c009002127761f88cc084bb09744ee4beb856e286a5c6c03717d5089e1138ca884e309c45c64dd9899e134c6ec4e0581a2033c0964e0384520692021c1490085366e1f88d9a9c0308bc1d984ba9bff0b1c12c4dfd941637ee24e8d7c9b9b036c6e64bc7978e0e8c6fcc08707fd374e2478dd284b309642744cf399e613d26fbcbc90b4137d621089f09803127465a40d981b20354600416982d210d464f4df3936e12844dc4aad955a28da55bcaff156e03b45214df18932337e1af8386977b0e941e841df80c60fd45de81de862b35a418a455b81b6156a377c6ef19bd33de3778cf69bdf05fc377831085170a24145822902d937b656f8a9d01da284a6f5c23d16dd379e0bf860d89b6183428a85ed0b2a379a6f4c495030217a42c68de79a0e10c26f2c17f0fe1378e6da845e9bc30d4c1e545d7824e054a0b0c25502c1075627285d90bae07526efc315066d37762918cac9bb70e541ac4cfd813633f2258c033024508b6258822d055d12262498489136501e601980788ab703bc2ad8d309bb30c5419d4dd794562db41a48b689bab32f421e4dd3877612d235dc4870d7537462618bc09b9f05140e94dcd89f603bc2af861c8c4b0fd43124dcb891a335a6e4c04b14812c66010800f01a529ee45083bb112929de58c8a7b14de072453b4dc78a460afc17f4dc589da370e25482889b830eb46dc4dbf98c2099a511c485144536f625084b49443096c5104dbb893610fa5e6cbcd13e5288615d8cbb0da219f45104db982820ffa6dbc49d14152cb624e8b2c9b6b134c267828696bf0afc1804b1996322d7c0e68b1c9633073c0e58b1898fb02cc63e4db380560d240284db1879a317c1e84daf868e01426d6c4a110ad05b60b681a083ff0e341a181fe99f704ac67d4d85838a36140e1434f869e31326d5c451074d31be1a18c6e82e305c40e24da9869a329a6d3c34d179103ae09e80ea86b70e2c185835a9b4b032c26a4c37825208342a5421380ae084c2a740af874a30da028c0af00a130de20783fe9067222443b82c711011dd63998c370e89191e3238a3880870fcc021400380060caa389cb2916a206a452046f78dee1c4c0a781470ee91c4e41981450ef11bde389870f02921bda6d1cd2b013d367e066810a9b3b1ffc3f5883495430fc45504d9b877610325f0c49900c12ed65dc8be11769366628c8d1e9b2b016c02f85170a32080a35fc4d90d7d364e24e8bc488bb1344269845c955b2bcc0768aac9b23126c5ea4b9b84b62e6a6c6c2c11a3d2f5e02f805d04b62f5a2a2c3f30a89362e048808d07fd360e02f805d05720aca6b7c2b7056535b612681fa9ad7334c64183849ad3008c01082649acf142c24483f50b9929fe2438a7e9acb008460dc3ef18360fa26b0c79506221dd26abc51319ad353e15c8d4f037e289a6a7c0250212286a6a6c35d07f60fa23d9c3f107ea1eca316c49b0c59351e10180b700f134fe03a8d338572040c0914d158a1634da687c25704d1057e1f985cc82b305640af82669a1b1f6c0bf877e93bf23e4406817d10d5219e40388f102fa219a423c9df108e2272683c4c904cd340608186d699eb16e42d94645815e1912678c4ef051d2d6e60e8b5a89cf094c2738195140211242eb858a8dcb128437284a699d705f4345413387de04cc1f44ce3837e2f5a66cc03300f9335e0bf8d62973310845a1c49908712c5e1dc84ba8cfb04ec5cc42f785ee19f450742f785ee06ac0d48b1c85ef2c5c0d68b42815b141417b4081807602b410480808037146c09140158046006c00a800d0576289a66ac0351995331e43d885d02fe1fa2661c03717b6034c08482b098230ec46084cb38932) (ReplayFast.packedGroup 6 0x107435a810d04f6100427184f50c3e16bc30d85330e021d8c29886550cb208f45298da1096e0bb409480b3094a128c5ff470184f6107427184f50c2a1634279829b07be11e40738ab501b634c4475441d8e4e09ec27184f50c2a1ad4243870b19ae06442cd83df0e023804172841d116d1c9e38584e309ea09ec30a85e9090e335c1ef8e0115e223a2385c4e309ea18542f489eb0b1a142c30c880e8d6b09ec35a86fb8e8220d4279829b0dbf0f7c46946b584f6138c27a86150bd21a2c0ba841b090e06442c68a8d085e0f7c417468d84061a34102427b84f6138c28586b50dbe1ea469b46df89e60a6c36f84e309ea18542f4850b090e1a2c66b86fa8dbf1bdc57e847908e60d4c1a8844313f62be457a8af71b66314c0ff46b589c613d430a858d0bd2142c55888cd090a106c6b08729119d09ee36f827b09c613d430f85af0c2a064428587630a62349c38588a519ae1ad438c470b8eba294c203c4071b411ad666b87010e560fc4393453189c613d430a858d0a161c54501870a84f709ec36f84e309ea184c2cb86150b3617a44a18a0b0a621ad434588a51bfe331a4a1c4e309ea187c2d786150bd2121411e8a531a2a0bc41d9814f061a269c4f58cd706de238213dc4e30dbe345413d8a2712860b9431a427b89c613d413d88089287138c27a861503221c04513851891a7380423c8dc88dbf138c27a86150bd2163454686df1561233e4ac865711a5233669887fe913b03440678cbc90f727c4418c0d1019e2f8465e46358ffa1c2c31a88068a63138c27a861f0b5e18542cd8a0b0a62227443d882516c6250a3e0c1ab16cd1e660a28dcc8df7138c27a861f0b5e13cc14d85f513f61e6437d472987e6287237dc7290e561f0437d47998bea37343cc8805035a38da417c41b090e20bc62c88cd119d20be4188af1105d2a365468835110a27cc46a4a8d8d161fae3f58d9d02fa217a36fc4e309ea18540c886170e021b7a3f6c7ed0d35004e5468012922324445f884850942329430d81b30a6635540fe4bb5877a325a44ecbb5058e35d444e4c7d8942374a298c7210a621cda5fdc7970b990da62538369192d2c161a28a40956334c446a4701890e1c020a6c14d17f51c06558841b02ea10ba36fc4870a16135c5138e550a5517d636f85f48dfb122c0af46b585ca289c45b441d89ea18542f482e513d6289c20e46ad8dfa1e8a30cc6c1085a1ad2082c7010d5a18644ac401980320412110c4db1acd087610e822095b70af458244bd897a2b6a080c021020109fe2118b4281d709fc07544cd89b6133206cc03d01b115ae26d856a986f142c6884bf9852237123c5c03b17f11976242865c87af1e2c1eb46bb8a161aea56dc50f1ba124a60588c3690bb04ac63e47cf8a1a34b23dccd831a9d111e27284468e4b12342428928885f38d456d8c76883b13ec20e8725176a1c6220ec61d0abe184c2cb861b0a6637fc06d885d01e20d245db431b8636107421747018f721c040a787ce8dfb1e9c0a786fc8beb17d43cd4bcf87722eda513c4fb0c2a16342858a0388361ad24f3cbc90701262609983630136336c501446199561182491cb9d14391f4e4f387d307ea262248fc0c51a8923c64c9833387ea1f6a18cc42706660c6228ccbcf100d093e28b851903f907be0f7824e8c6318c417f48d1893a0e241c0807300de0d7453a8d4e8f531ea43ce83f311e11ea631c892307e61ea2461c4e109c6247a082c2b90042002c5138a1b037a041404f48b79202234446188650a6222da72dc50d0a1620a2555c109155526ee44b83f111451e964a283f1127d1e363d283f307ea245a3bbc9bb107a0fcc3bb478b8f161e323d2c7a507e21e9a3e9c9e70fa5273e285892e92e70fd44e7496992e60fc44b44e598f8e0fd44b7488b890a12444454e57903e1b044074bb5836e2ed272ac8d307e2233a729c50d0a1621f25decd031779394606780d11ba9393e2918bc29c972d0c145c4cf09a60a2c06180e5013204f47254e4d8a16215a5dec1a1043a07f2256c4ad1779392e21281a11b691d7e3dd814502921d7a00bc493002d31561fa89e094070fac1d48132850f037436b8107140503862778287051206740708c549c9323a46f1c3f111ed0b6e244899285b30b6416d809e98e70ffc559c13b07dd1b3655980ed1479125e1ab83e883bf125c0ef422189de087c1108de286c30fec1f48d4d18e60d843664e4789520a3a60fc19b183d2a862478aa09c8b142c4d94e4385ae027a720c22f117138fe4ba83f112d538f603a81229c0325ec46f848d19ae20ea5afc52316bd345e49b82c71229259e26c8d1692670fcc6924635829e18d22adc1470ab5179e2f385f1152d1f061f9868e8f5f1ebc1f989328f7f1efc1fa83f312cd1efe3e083f10f7d324e64982fe94db09545364801883237ba177c2ef10011fb6700830c8d6b132c35a42ef83021fb212cc2c7029e0bbc12c48d991b60fc446c4aaf9ac62abc4804e35858238d26b4cd691bbd2e360138558800f001c5c64beb800e2faa702c0071c0937560038dd4825b001c0964c03800e300a6a7c0071a9d2dee0038b7a997b001c65e4da3800e368a513c007144d091e003824697c7001c5f14a75800e29d25abc00716ad2a360038a8c8cf7001c33d4261800e098250dc0071435313e0038c4e99df001c677409f800e)) (q (ReplayFast.packedGroup 6 0x38523bcc7970de6240236cc51108d618dc27d86150c361de429986d90f06205c3b8822110391e0e288846b0c6e13ec30a87790c3614cc31c86d99006240463e880a8d6b18dc36c86b488d711ac47246b59126135c27d86150b1a201c3c486b5134a21d43c1822110e11ad642d87930d6a2402403c7e710321dc435a881c8db318dc31c86d88f370a6458a47898b1a135c3cd89a5113e1e24110888e8f371e6c47087bf9ace24023bcc8070ef21efc41e47a78f4e0884492467789e619da288c511093613cc34846779c8207f40b5867705ed1efe11088488a2318dc44987bf10c6228c1e585108f7f228c431863709221efa451c6370db11efe27d8bef13491e1e1dc8a2511b5144645184fb0c2a16344d287bf077a26ac288878d09c61e1a4d5c4f3143a0a644e448a38c6e228a4d2c17b13e61e3427b46d98db21e5c50f49058772293a431c63709e60a6448283cb0eee28743df881b139118de1ef80711b2226944318637189613ec30a858d09e60a6458c8d31066e09c448a486390c62694117865504212696279829900e2148c4c882b70609264658c898892ef1214247897692e70da44b94977920234c448c496d89ae1734285899890c7123c24888630c7221c23dfce2f0f7e28724acc17b0d81250e46280790112071244bc89712aa2654523899884f3340c13c483788ee10f2157ca0d05ea0aba3d9cbdd16411ec63d987b08fe71fcc41b491180be016c041808f1ad907960f28b5e910f1df442080630fed1fce11e87f283b3076455d8a3283af2aec0eb45e7892224420f7c5e70d1500d601a81ee8fe708e4443476d8eda0fcc3f9477b97721dec52d47878e5234941f88786925b2b7454c80ed141d244e11d87e8922308e4679490f8136042a486c491091e2252482c491091e1fba3efc7df07e626aa417ca310fdb20bc3f645c1890a1702479c78f07e62282475cba113051f663ec83f313491d3e5c88b0517111d1e3a7874691b300a46d747fb8ff60ac2467c14f119d0b8664b82e104e5234e1dd8544919f05143c44535829e14d2230c5dd08c1233618e88148d731ae41c342c7928a25741638926918b351c0fe474997621d22460c48f091a2642361c4d90d851d0e3af8742916f292c1f548b394822bf40768ab4915705c40fd46038c0611ba452cc4b1839220e04a8155172d21e60318b76905f0d241a38b7290370ef41dc883c902b2c1c52680ed157d0a2e210828a90230e841e8474992da0eec4bb47478e8e0eec3a447fb89520a123a7c3bd07721d3a304c60905f9115622a8dde8c131e6470f860907a107860f08a3e8fdb28b41a18a2e82af02ac0ab47a986920d1456046378176323a237cb9514820d245c4427184e211bc31b8a3c849736c412547a3935e051c3f1446f962211ba3ccc09d18151d8e5938a3d03522d32173c30505fe0b9c10f8c8c8cb7196c502475d92fe22ac5e789948e83096c6458b568e5733b40968b7a8e4f1a6c71a821b02e10a863398a9706160e5c6c041b983720a82392c1ad0f151c2e24789188e030e9c1c046fd84722efa379c50b1c5517ee08186f2842b0eec2478dd31b36077425d8409041e04ac2fd400599922b24339821500091bee27984768dbf126c2928bc48d6b142c37e46ad890a173232cc4850e5118d624c86198cee32ca20ecb8507d501c6038892f00e2138c27a86150b1a34c4480427b82fe1b72038c0710e6609ec03888bf103e21dc0bd864884f7107413d80710c32121427d861f0b5e1ad430e855f0a1613cc14d86350d5a19643d646ad893613cc3b881450c922bf40ba83df0ced18d627d861f0b5e1ab46d086348c3313ec30f85af0c321ad63c98e390ff5186630c881e8cb3051432c8e368d5b051435646598c9206b4079463590321ca43b8441d84f601c445988130f46383c487849b09f61924197861502ea241411082b9121a37d4488427b80e222fc242827b09f6186c29986150b1a01c420e863514a60ecc186891c883b107413d8071103e08f45298dbd077224b404989148c6b205c69f88111c2e1fb220ec0710e4a107445f86199c1e24aa20ec4fb0c3614cc30a85e90a16206c20d818f02ea19fc3f6881715e20fc440a83df103109ee489807184f601c420e84e309ea187c2d786150b1a186411e8e371a621e8230cc58d0a3334c440742ed828e220a038c07104f7138c27a86150b1a34c4397407184f6138c27a861f0b5e18542c684f30536107428c8619090a08f452983b31a6218d41248deb07be11dc21082ed058a0b1c32a807113e230b40c48dd7002a230232ac8e90772237a31ac4e309ea18542c6827b083a1864698848514a60ecc30d85f714b623f404988df07720c3447446198c72203a28cc41d04f6138c27a861f0b5e186c2fb86150b1a121468a8519047a296c52982ed05e20b1c0a78619141623144f988788c3308f4178814f05da0b1c69888c511e634fc04988e10772236228cc4e3083a345431c85190c6a14c669f8a0a883b138c27a86150b1a34c446b427b8a62107413d87650df6138c27a861f0b5e18542c68619047a38dc3ed46199a622022298c53109c613d430a85e913d6142c2c686190e5d14c613d841d09c613d430a85e913d6142c2c685310c32187c2d78655047a38dc3d046558ede1e64402453189c613d430a858d09e60a6c36f88cc883b) (q (ReplayFast.packedGroup 6 0x124c13a8175047e297a157c63301a509d613a804706d2264a13ac369008e0ccc0238369061d097e157868c847f0fd43d042339c36297a10ac78114bd038612f80e08423123c31441738a2605ca0f2c2e90ebd077624283b482c312340b0414d8472077a0a1c14304ea071c02381e5046608fc0a688431c1e26620a6c489021a0ba46e586830d02213442b83bb07e213ec108861b0c3a14cc2f082151ba607746cd84a5094604ac0a6423f932639144c7823e831f106c243818e846707940a18047081226344218e4d091208ca204c0470812335c2448e06881326344c9830f9c8a08fe2448ac283cb050c13a8047047e10240f2830f105a215c20d884509c213e430a84cd0c25102611f8369850e050a187c1431b9608fa143c48d19ae210c726877f07ea0c3a11fc14304ea011c11f81e5128e025c4cf423f808e264c2448e4511e22b0a119c68f1089079669184f303ca0f7c23c8e0104660a641228dc705a6180c3a7423396be38b416782988287011c47d880f0d4a23a4350849306d2043414388f707e21cbc27d86150c3618742f485c30a6617841dd8e151b3607746e98233047e050c1fb84090a961504480868b00ca125c65f4287808e23ec47489010c7a241c18e828683cb148c6be82cf03ca33821b4c8e90f420fd402388fb0926287a17cc08905f10d2e33e83fe85f3301c1804275808e09d417c86cf15dd0be602382750d9e203c4748e1905f223dc1f88a5e85f309d417c85ed0c36190217cc80f11d221b4562828787be237a13ac0470d9e23ec42888a902f609d44c784f684eb011c42883df132622a4367890512f5021667086d702120a1a023c0851c260214235804709e6021427d86150b1a09d414e8893049213bc21084d504a22394134880f162a115c4368a4f04721fb446f4225847a244a06ec44712010216112870b010a08940238d21113a10f4279829d049213ec30d853301ba225c6f083f1137629145b6836f16d102161ef8225008e02144888676810b09d4112804705f226844498b9d1a4a13d430d85330c2a064444b834b06d202121a5c901065e252a17cc25b13a90bd612d8e4705610abe0198942844b13ec30a8225055e0bd44c6896c85eb011c2798275090610fc179c29d05150abe11284fb0c2a064430d8533091e0abc285897314390abe48087d313c108961ef84fb0c3617dc1128999130a2654223896e844b268427d86150322186c29984d7091e08946b3834b0dca1f72112c48f120231543f040858eba2582024c09d17cd011e023846b010a1c2c023808504ea089416282cf05ae26841ef80dd09ea012430a8c4b116e166c1ff80f507d20d5c15782a30f490abe0c88b928093021413a82bf1a42227421f851700920c12112c047055e02141ef80dd141608bc112832f0f490abe04282bf1a42227441b4225920236f447e40dd9126282c4914085808e11ac13a80dd059e0b5411282f505e60abc24d8dbb0882021426984cf02e21e5a157c225045e09d406e82cf0f360aba112c27501ba0b3c3cd8225134220746a1422589360af411281fc855f224c40e86050c2a1e2427a40dd808e11ac3cd84fb0c2a09d43fd898d055e037424d87930881037606e87ca855f13ec30a87fb05f20bec69c879b09f618543fd82f9131a09d46208c4b0f96096c15780230f911fee023846b04ea212415b883d0ff521263cd881d09360af410281fd1b76133c0b8808900f120765ce84d7131a207241ec46b04b60adc36b827909520a3c26788379abe10fa3c9c49b0f2636ea3fdc25b19c2340c3fd481d91261732403c485091e1d4a3cdc3df008d1e5e5c3800b118908966dd84250449011e27983e51b2209d402384f31a4604040688cbd106e285c12884fb0c2a1634134877992021de4407478989be1e5c4e64047808e10846dd8275008e1e6c4c8404789e61e2413a80471322037612d82b7059e338406e87fa808f011c4c847cd82f61cba023c4f304ea11dc0238d0b05f2096c157800d003e37523e5c89312451f261ff836307d11e5e70a89a88f2702146da40478f260afc27980470d22145c18240478f2609d43cb84f30d22145c15f84ef0842011a3d3c51b0609011e02383008f3713bc12d82cf19c21b5c06e8a5919e11e5e3c984f31a4611dc728479389e60f9427987930a361a423c9c99104ea148c16783008f13126c348413f827e0faa1a5c7dd0f8e1f343e583b9064e0d2a288c523057e0b9a13ac51100e209d46c88d2b0ced1c2e24d870a8f0f13cc1f2427584ea1e1c45f890b04aa1aa469d47878a2209d435488bf13aa094469d472387e23332385c72317891466242870a84eb138c27a86150b1a09d428c47239b2a19de44e8dba84eb348428880d1020232f413a86771b76224c4ac8a0b1ca6138c4dd8d2484eb144403882bf0cee094c27184f30a460a6417f82c509ea256471486130b2e1c8c13a470b891e24ea33bc8e909c6144403887890e16240415f877b0cee024c47e4677893612143c386768f13138c3c488e91bc61b623c4c90107be1de624288e910da241446f470b8936393a36ccd1512011ad6242870a8c6f121424787c88a231444235863709e61ad46dd84cf0cbe1b643cd822f09f6185430d858d0a661de43c687890f261bcc48c89771c291e4e3d389168f1322ec6de89008ef318e43bc4783891e) (ReplayFast.packedGroup 6 0x2d341c780af01421744000c001026208d46f64001807617542e8853b10ba000402742ab80062d342598b531b562d420a8c15115bd08d62548ace82a3014c0018b4d169e0e3c0a8885d0076284a0a8c0af00062d3405085d101730f041b88b46815f2d1c0018b4d00cb0d245094003814202e45398a13004e01a4001804f1aa601945a980bb167e284c05c8a7300d2000c49c8b41004e028402783410651000e0328b53011602240018d5316a2114425540a7821e0f9c567400380062d2c05787ba80072b7c0328b53014e369c00140af95be01945a980a7014202ec59f80b914e6284c034853d0ae614dc01d808719f608341048b45167a02bc0a8810d021e2b3c06282aa815f02ec11a8b3e814f04ac0948b4f015e2d12001cb490a7a15cc034806516a6284c01d8adf017229cc05d8b3f0142021c00183930d9e2d2c05783e7168a2b3c1758c7e800714dc0298929168a02bc5a780030c4e2a72034c0870a99019650980b914e6009c0508065169e029c6a98069009e0d3e61a8dec80d3029c5a4839b00ca2d3c05d8b3f041e284c01d80b914e6014c56f80a10a6e01a42a58125159d029e0328b4f168e02ec59f820f142600ec05c8a73004e2b7c045834d0f160cdc5e4830716960e5c1b6866f06b22b3c2e480690a9224e411c8c9c80cb2b7c09580b914e6284c1ce80a101762cfc1078b470076029c29d8b5106a6021c2c48d5300ca0d3c5e48b4b1936071c5fa478b8116021c6368dec8b13284c064c54d0da501a629c85430a6e2d1c05d8b3f041e284c01d80b914e6009c0298adf01421e2c494854b168a049c54e80c900d20db42c4406980d2019c0e5810d19f22cf23c5c3970b130f9c5a5454d8c4e37b2032c053142600ec2a585890a9a150c0138b3f162a2c4c032878a8f772d3c2078df881d303a46f641d98576096c0818325056a0b140d981d88f532efc6978580854b30542c5859904aa0b0471a81b3054a03d471e446582f6119430247a78b4e181455e474383ca1d0a3d2c485186d086e1608e3d018a017403a87a7058238f4062805d00ea1e9434d821b058238f43d4810302e11ea62678dbb058238f4062805d00ea1e923d3ce350f4b37c4105479b891e234a3cbc5251b2509961678d0304c91e4e242848f12d51e26185836d1bb62ae4033400d801a31e23c0ccbd168509963c082648d73328c35c89ff13b621aa35cc84f13fe229a05ac0b513b6277a329c4d70a2a226c69243af89d61ae2115c42108d213ac1d78163013a08ac19b86528f030adc13c448b847206545ad89f285eb122c0db8ba9182909e612d827905e91d7611c817b177e318447f46a18d421d723afc4d909b623723aec83504722212121c8df182624da105c187030a0092058c29309da0a7201fc20b034e00fa032c0b1039e01940a282428a5b211c0a782e985d2367446a817b110907963dd81e5028e256a187cb9b061d0bbe29682ee886f136c0bd84368e57148c63247279ad20cda38cc4db086d0ca622883288497026c043809919020d4c125470f93e2011a2abc1751bea011a01cc38b06ce1842001c5570b720f641cc800300711c2e015804f0c8a02ac5714709847208f438d41f183e209220ecc23703b11b9604e8c488aa300ec0208a3a87630ec42a846cf96920e645a746b988d21422350c23d04761fd2347c70904761c3a21fc89d087110ee21d8025030e32ca212c49b084a061421f468193ce20ba33ecc69074e0fa2339c3a7194e0e02321c4f50c3614cc1704641883e30da31ec9c7138918ce01b89f48c5312446848a508c07376421c45c384b6370c158401789b2005a2bac0c5004914b60bf817d10c114465708900894b1ae41e5416d89da05b4142423384661c240bf87188947096c1678bf90dad125e28b87a6891312a409f88b6888f03445f1441597920e1a204c2d900310da647589b6866326bc1f8899a846706045414215842a08ca187c25b0e550ba621587ea850f33d43734265859e0cc2100c11100e103fe07f82b482cb14b417f4111816a0a1c088849d1c9e02d4143811109e613ec30a830d18ee0e7c1ab80751a8a348c0c8816501f6091c100869b036605d43398465120105961868c7700ea351467480cf1a460ba408683e506820c3c1a68d9304ca13c41b482fb04021a6c0b2846086d32bf452088b3156a2a040938b8c84cb1c9c5e5800704ca35ea088c4f30222148c05a8287190e0a642884111816a0b9408842a195d22402088c28709e613ec30a81910b1a17a4354836506d21a2c4f58031022234c443688cb07ca06dc1a082a0876b04e41f54369920237a4137887c866708fc003430f86a60c32143c14302ea0a1c604830f091a33145e0430f89261aa45e04287828605d42468575061d08fe0118642827704ec20a4111850e22fa078c18b028502d603880b5090e03c4088823f09c6249c3d683f313c108fe07880b50222106c243850b09ea18542c684d9099615dc12989270e521eb2088c0f1016a121c28588f70f4215d449940f1847e317c19980b5117e15d43d084870a1608fc27a89071a4a18742af8d4d11de0f7c46f872f01ce2c6406d8dcd066e03c408883450f52299c1e48076816b24044f180b5125d0cce14387810d810a1e2978876847f0a1c246823f116a138c13a8175061f2f0420d8900847f09d40ba84931ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x2da45b58551005210b4184832d0b7616fc29f805102fe05f40bb86850a5203541ea8aa90aee12a40608ad280cf092423c8066810320140be886480f31c84396817b0e290196350824900ca11cc033c29d16dd019635080650492110c14e8b6f08f20d441a9834116d22dac5b68031061207fc60685ba80cb1a840c5824900b5017e124818b0fe61ae402dc29d1635013e54a8a0901da2b6201dcb7d14c206b459d403980b6017c6858a770d2500ae28d85171926125a013cb7915e5000e5d28a8b06da2eb2000cb4700020194509800314e6009c05180530076019c01c802b169a103c1d08adf169e04ac0278b4b072a0c2c1b68079159e017405085c70b9214ec2a480810aa902861ac8b4a810324e4052820704622d4404f824b167d01e60878788809f019c0278bc88057013c0338a1300560e2c0544003800201940018a13007201dc03c849d01022c4c01480a1169a103c1bd804515be2d3c5a581f303d202ac095839500b22cfc59e82090e4902860328001000601e403b806707660f7c6fb408180ca0004001807900ee127450981f7010201145a78b4d071e00ac5a34081882207e2033cb471426013c5a48039068a1d2a027c3df00c900ae0018065080200e40408645187e1842001c065080200e4086800314e6047456f8acf024a2d1c0158b4d0166054c2b8853b0c8a284a015cb47000629cc56f811d159e04940908065021a100401c8001142600ac05581530ae214ec02783411aa60e841e6837f0089000e5a380030146284a001c06500062a74017810d080200e40008a13095e2d3456f85d70ae215bc29d85430da6019c6a98b5106ca0e8460c400380ca04342008039018630c45a78a1315be04ac0a985710a76000c369408180020d941b8807914e501fe637802f06e20a1a032c081169a2d1c05080a706ca284c03280390056191429c85b50dce01fc5a440a1815e0d9405040af81022d345a380650072284c01586450a7216d4373831f16920c2c054cbc91695029e5a38081169a00e4050834100fe2d2418480a7142600ac3578644814f2d1c000837114e601e456f810d023a2b3c5098125016600e432285370a7a15842b98153080a2d3c61a80be814302045a680390e8d020604080a107d102060408001073e0f3a050cab3191102061b28b471426000456f80ab010202844088d52814302ac040802b0072013c29c85b50dce0c7c5a4830718990206015803906820d3402786e1169101fe1a88b5080d3344c1994039869e0fac2548dec80072d1c01383411aa60d245e48b4d189a2d2c58c810d0f11000603483eb00fe04340018b4d00d22d3c1c78001010e03346cf810b168a0ab412d8135167a00e453980b714262cfc56f8081080a0bac2b980e902ad00e6000807f021a367c5a280cd010e042c1568b3d00d22d3c09a8003169a0e3c0508a13007600e4109407f95be01a45a7812b00062d3420280010142021c03f81531bda032c072407f80d22d3c0958003169a10141c781ef0ad901a600080af00062d3456f80b9168e284c034870b005614dc29c85610a8601fc56780a70152156406f8a72814f029c53980330002031c06480d280ff2d1c057800300d2284c38585370b622d341f3807e814f2d1c057800300d2284c38585370b622b7c5a680a700fd03260648acf021a2d1c0008adf017202bc0018b4d142601a4385802b095e14dc2ac8a730ac2037e05b8b3f05d62d1407580bf81ee02fc54e40c9821a2d1c0008adf0172134c26880af00062d340508089142601a401d870b095e14ec53980b700d62cfc0e083e7167a2d2c1c5854e817304a40938b4501d62a7203fc0df1695000605c807f169200045398a1300062d34057834f168e1b4c29c85b5004e0dc437340b980fe00041a78b47016e2cfc5098003169a2d241c680a10116022464c8443096612ac5a9407f8002022c5a8835108aa31a2000c001169e000c5a6840515bd00065a7800114e6284c0018b4d071e02bc05080390baa02e201cc0af010e14ec064400180722d245a78003169a02dc59f800100fe12cc5a9407f969e2d2c56f812b016e2cfc5098003169a04c459e820900fe12e2098cb4b016e284c0018b4d011204c40a881e7195105465098b1511b22c4a098c003169a14dc2dc807f1889000605b8b3f00062d341c780af0142000429b853f0b72168c09883c109660c1c1b283ab16a5000656f812b016e2cfc0208003169a0e3c05780a100020f04259836516a22d4c0f68b3d0a9e05442de813083db35c40f6844f09a905461848b468263000c5a680b7167e12cc5a98a130bfe01fe2218bfc80032b7c509804100062d341c780af014217542e885bd000202dc59f8a1300062d34045820f04122d4c59e807f06c60ddc011830703d232ac2ff8443045901fe05b8b3f04122cf41078b531426000c0a88b4c80732d3c01c8131169601fc53980b705562cfa0a8c06f044e2d1c58a8db280ff2d3c01c8a1300fe000c5a6838f02a214dc0f7c5db07f105460578087019104c60018b4d071e02bc04381310baa174c29d85b70b8a054459f80b70b1229ca0a8c20f0412284c0578003169a2d1c01583671b660c2c1ad8321035a07ba098c0af00062d3405083c106ce2d1a01cc003169a2d3c0a88a73016e284c59f813105562d2c01c8b468263284c01d8adf0006) (ReplayFast.packedGroup 6 0x22540db893c845b183c444823d0ff108ae0bf883a8333094c11d8c4713a6066210bcc6508e9078e0bd822a83b7141c52a41d797760f2a0cccdbf176505660d78c1302b2085c1668303033106a6189831708cd06566a88aa30a420af4182828d000218c40d488b30e2e065439941a9857a14846a88aa30c6222cc3b3419797ea2e3c11640c7857e026416980fb018e048c33481e31add05be04c82d719fe0a1208bcd59082201941f5406391ce1e7c031886a81ab003401b829d1b22062202cc651032d015e2078499008a035408f83ea80a71bc402980570bfa185c27d405780a6016402b848508fa12fc26484f50c2a163413486a48227142c356405584b6285a029c1d702de0b8408b805500a618fc0a281130ad216b46d0866c82df0b840298057047606a42c185ab05e2051431d87cd0e5e014c02b81a90c9a160208bc2e10dea0b44363816f0a3e1bac08b81490ad216b46d0868282df0bb435e82b902de076c11b86ea83b70bb435e82b905c21bd433c8c0103b60fd436d42e182de19aa11bc51d17760bac0ed41d785a21b1a0b7c6f505a20f841708a0b02de0b840eb805500ae0bbc34a41d785c22514343805300ae1cfc34b8671029e08dc0bd81d7184d05be17086890d66015402b869902de05ec33a42ef8d4a2d8434142e185c234cc17742e185c201d437582f300ea0c1c1dd86da860f0b0402a805715a207ac28e8ad50a062b5a179c01d19fa0fb2170c6eb020601d436d86f100b2014c4ee85cb0be21664247805500ae11f431586bc85a30b441f086f485a31bd437582ef056e1484244851d0946076c35283f307e20f8c16886a71b6e0b82177c6bd05db1a942ce83da85d70fcc1f8866285c312641eb42d180b2014c02b86ab0c9e1b5436483cb077a036c5638a6906fa2a92165c495038e3874557429785aa390a0a9c29702a5085610a88f68593091c10242ad80ea12941864205985e0812013c2df004d0aae012826119c50a8e1238496850f11c43a78286815b2ef4056828e850f11c4441427f84ce23da13dcb5508de20ea0a3c8f70e5e17d40a38794817302e402d42738a2a28642ca825504d620ac0bd887e84df30a4182424b908e01e40a380d6846b29d41584233811230ca118c17f0ddd01462488050845b0d8c60d422b847221e2113cb19066d085660a8944825b024409683b08427065448b420f841e1be438d81490e3d083e46782ed0f0908266098944840f346c41d41ff8d1624020fbc27f047d07ce11e878283df106413d817f1a6907b6397817f0e2d07a61f88de683ab1254306407f868601fa0e8c4cf170107062148c1e8193137c06441ab9732392a0d4c491196d063e1f981cf03a2046a08ac3f3022905f631a817782ea19220abc46904562fd424d8c3a82a70eec39141518d7e34641b38966826b124431e41318e121a3a095c27f087504963728c250176320462789bc824308e40bd89b1140104666f784c31a35043e17989f081ef28ac2838a3481d708f458b40e982fe08f40d88d070af101a603488aa81bf336c1f5409792821cf406d890880cf2c345838345140900fe01f83e30ed500fe1ef8761007e1d6439780970eae019c3a689f90eaa063c0bf871080cf1d64242850b00cd025e01f872f0eb2137c5f884a104e6185430d83570bd214cc64b8dd307661d3406f85a10eaa1c740c0868a807f138427a86150c36184c2c6859b032217dc29980e9021e03dc39781210a260fcc25a84b707660edc1df8403024a32e404b864b0ea21bfc51184a7083e075410483570592112436883ef0b8e172439a80f5181e155412a82a3059600fc133409781d2043c27084f50c3614cc07b872f02420fcc28984b5076604941ef8119012e03ac505870681d713d430d85330c2a1ce4170849901d504961ef87530e0a0c3450580970e7504862708d150ed1046624e830d0c861c0a07bc0e901ed043e27084f50c3614cc6e980f78ed212843b340e989c203a424783f10ed2142c69240e989c213d430a80e90ed21d9439785e9153d03ae39785e90e6e195c38640e98b1a135c1ef89f9012611ac3a9880702ea142c0af872f0dfe282c609873481bf1d343ac849913f2190c3ab40d587d600dc34f40cd891a136429540cb94ea0b6403840c989ca268a063c2d31b2d03063e08a36803f007c55540bf8bda33aa05cc1a9165502be70e8851115205ec47d4079846601e2055c965135e05243f140a9857208141278073037e0092053c06310f204642b48584814b0eec48e40a390622d0a050c2b7037a0b44159406787e22872032c033018a0474069405f948606ac5b8405b990a290a028c4db179900a6124818b00be019401480510a5e016c11d82390ffd014602f8065091a00a4028818b04920a7458d823d1ac6217a028cd630fc900a61748029047608f43f8806500a2211c1748029047a08ec03387ef07be11e4177829d01030c745c4406780ca017c10084e100a2211c1748029047608f43f283df1a9a11e4177829d0e9e09bc2378ca7066e1b2c3f4405185d200a411e823b00ca017c3f884f90c2a184c2708401047608f402889070a2101463f2842d00a21db42668a0b0fd101462468214805300a4032805f010214bc6f2402980ce0d0402f8065091a138445c8cf3072213d430a869d04920a741198b6f138611cc1a884431456)) (q (ReplayFast.packedGroup 6 0x16342f0821517e61f7432187e082df26bc0b7826b120505be2c985e117e61f8a087c1d113e205bc45b40ed817e038424e838907c60dc41aa847307be2c2408740e189de27e405f849d071201bc03980610b420c341f18b7506ba1d041ef825d004a030c204827701da0a740fe80e081db0af414b8bbb05120a3c17d85dd049d02fe69083e307be03b44fc831904ba00a416b8447173a1f5c05f84fb143a18542c6832107e6035c324831e817f1ae434e87d702660b2c1ab838b04d609cc2c888f30fbe02fc3ec438b920223e446488f50b9d0b2e165880d109e215453687f681db03b41ef8d21071603641e989f100ca0d7444e83eb17ee0ffa1c5c3e308e60f7c1aa8189874e0fa41d68c7281db00dc0ba803f07be0f8c0c58189185a27e40068a0b091203b427d861506db15fc324836c81db02546f98b5914522bac0768aa686ff0f4c239437d815e24b21bbc03316ad0dc61a6870083fb2fb40fe80de86db0b844804365802610e4237874f08461084641435b802611bc3a783598742089a136c01308de31343a740118022090c08884f300e2003413684808617015c1384291882a0e84508422f89f618542c686c1045e273c3c686b51a49004608884f300e20044136cd9107c90046008877902ee090a008c1110932090c0ba801300e2393c10d801111ee1b0449340118c920ef443680111cad090e08880471bea1bec659422f8982138c13388be845700dc6024111822201c2111c5231b25044611181110c7224aa111c111101213cc23c801309e60a646e4872e840f13b428441fd9b720ed20efc3e9082231ca0ecc2710025075601b81890a0238a20ccc2bb0ccd05f61dc801282b30fd41854157830233da0aac17f1a0d054e36088fa8253127403a8cde802704a41f088df02aa25fc009815712a1004e4bc8129107605644bd801302a638bc29084a31786346c1f987af1c161f120acc12902a60daa0abc17d12f220ec11e819902b2169c0ab415982aa056449a897909b638bc0af85cd0f8614c44b4419982aa12144be417d82a604a41b5817d107625e4717897b091a08f46838d1b0b4e181420384ba82fb054c0948175044607520acc83b02b205d40aa8153025205fc4bd822312fd056641d8c130b1a169c4bc823d02af21a43a540138252004c46f874b0a42054c4b88bc312f224542ad87c68027254446f891512f205643e3819902ae1b742c685a70e962fa416280131a2d055e4bc88df02b21f1c0be815703ab08ac4bd419991be25e40ac87c702fa055c4bd8e2f12de0fc41034157922a094c4bc815702a604a4717822308d210840ba889107e22d0c4b7417d891a123c445897b043625ba0acc159090a26020acc4db1c5e057c2d38e3b1075055e4bf815591be26042428155122a055c7178ccf0bee296c41d41559302107c0ac81570886054c0948e2f11be136c41d8155090a044c3d285150c0a06cc2ca84b7045e08f44a882bd094607f40ba824282b3237c41d81570886223426d8e2f02aa18a20abc157025214840a98bc30f8e0fcc0ac415782ae04a41f089510886054c094897907e61f1c5e2874b029e02540aa850515fd055e4a888df107622344c08465148d054e46f815312a2146c0ab897b0a2e34e4446835902fa146c0ab897b0a2e34e4446823b093225bc4c084db1c5e1ea40ef89370f8e040c0cc417d8a36055c4bd85171a72223424c896f09b6120c7178915107605ec0be814d03b21f1a0abc157111a054c4a881291c5e07540ac41579c5e12741ad81571c7e081a0abc1571075054620d815082af0d6c24e81530cae17a4302895112de07cc4bc4153930209b428d85171a7220ec0a9812911be2454446848b02f625fc23480e702ae24b43a5426d9076054c4bd88df14fe24520a9c83b04da126c3af897b0a3604a424e82910a2e120c717835b06ca25ac0a9897486cb04a425189371c16237a1adc3e1025109b641d8129094605f64c088df126e1d74446415987c225e2094c98309ae38bc09485a513060f94094815906ca1bcc4bd87931b2213ec30f85af129e086c3e2883b047a38dc3a541599c5e19fa094c8df130604a41ad897a825305f44c188df0a2626041b6807112a209b427d86150c36187c41d858d0af614cc2d7823d1b42305c25b8dbd025205642ab815486db18e448a84fb107618542c6836d02ea05ec023821b11190db6680824282fb260c46f817d1cb10d9626b8e2f111616921adcd5710750d660bd883a869f11dc05143338b9a143c28584f712010cb67088c130a310ca640d883a8643211c104431f955e1e72189c8c3062634143584313918623dc3ce83f30db10c2e24784f6832f2fd45c78197121e1072158ca75020e0ac2183c58d0a1a304c5fd4209841223da181c80b1826209a0eacde90f4e0752179c89d0e1d07560c081d485df12440bd87ce85db30e46d242d789de0212169c2d3084213bc27d86150b1a1c3c0ba826704a21352169c42105ae024c16942d789f6186c29982d705da1264179824911be235c436822d05de2eda179cbe1084218b410d8b1916f50bbe1d9868085db0b5c47488d70caa203c2478a5285d72edc46b42d78f0e364416b42e1901e21b437e88ca85af1084169c70f09de18ca165c82b104a0b2c3f440d989320e22029c05301b10b460298526846f014c2a541b7932e) (q (ReplayFast.packedGroup 6 0x14cc03080bf00aa004c00b8bb510a501ce42b801709ae006427d861510860fc40894061901e0cbc416403f89e6006401f4017817e13ec30a858d09e6005c13580ad02ea009e24c80190c31005e05f802700e613ec30a858d002e0184169861b0bee185c26b87fd100a202c28686251006006406e801280c3038c3b7402780e602fc0138061016b006424c84f300260b4c3398477053a1d3a030c06109f6185426b80ad0f7e200a056c01702ee09d2030c0170efd009e03982b719c20b3c72680bf00e6009c0a186a302ea078403085230601018600b88f70eee194a013c4fb0c2a163427984990e56018447b86230d21005e0028851109a005c15f880f0e5605dc0a14017802e213403982d307be086c0238185030e38a424d802708222e0a013c4f308ee30ea00bc07305a6009c0238081008e05d427d86150b1a0c0c00b88208103040c15d803702cd009e03984f30032009a039c071015a01cc040884d057e13cc291801c810301c44078081003202d40a140818102090a056c0ad00e701c40398d91017f001442840ad80e202b403980cb017e0442065c2b70e56050c40780b582ea02d431c81590ee102d64018639102d02b603880ad00e701cc47b40ad901e02b41ef8110815b148c4fb8143010305d4360881e80e718e440c401789f6186c29987f9148e215a002c20109e6032c00280ad04ea0a7406780d101ae0b04039842b002e0c3c05a83df08e2020400940b5800a02b413a8a21002f03b427d86150b1a17a403980b50aa624045788017002502d6039849302fe305472d882910462f944f580b50429005e1ef8017042903b60398493155d032e0028143015b01cc24984fb0c2a17a40ba8433063a004c1ef8431099212f42c6801704fd01ce03984fb0c2a17a4002814302ea1a2c4cc4073800a266400288e9083601cc002893f09f61854309800516061332039c00500e213ec30a85e900e61a2c0ba827501ae096c21584f301960c9465d80ad14420f7c634827d050d032e13a807117ae096c27780bb9c0a1352056c5fb09a901ce00284fb0c2a24040aa883e80df1a6c24e82b9061a011405d82ac800b080406b849d000a32d45eb801909e601bc20983e480df035c24e8381071201cc03780ca800b006400980ad09f6184c2ec8615032216342f480d7038e03b4289831b1ac605d40c180f1083610bc07e813309960d5c13484c104ae001401e804107ba1ada07ec4fb0c2a34f405640f189f618542c680ad182a252a076cb9d0cfd038e60a8772819712745ba87b906ba032a070cd13122102b627d86150bd207fc0ba81911202121c06b841b085e142c30b80ad11ee1e841f980cc815b02b406b849d022e1472056c4fb01ae187c2d782bd015a235c407823d1c6e1cba056c0d7085613ec30a85e903fe240424381750322106c21780ac81af13ec30a85e90542387434540bf803203c205ac31d07be004a056cd0d0f4102ae4f88507051502a60a9892a80d336441ef83e1057e01a405480130446148c14c80ab16be09bc07181f908f2050c17b876b136a233442040ab80d207d472740a99c5a07d45ea4069857e088c291891f024604ec072806902220f8423c829911661daa034c523057e147448f8d231a020d84151824716be09f416a8068812f025c2b5811a812f144c0b986610ace15a412085ad04d6063c178403f8022009e169834e80330f8c00c4025920609544a6401d85320b9a00cc0ad13f2009400c801d006e0aba00ec019004a02b44fc83df007e007407387d70532013c05a86b9108e035c722872880330094056831907be348400e849d004e0af45dd809711a200341e383c3069a0d4c05f8a750032330c0548203048a091c23181071b09025e00e83df004a02b44fc809704020c4a04bc3df004a00fc3d1801d05320094099835d07be00740738a8f012e02ac006806507d622dc5658db901322bcc0e2829f15cd02ae24e803f07120d4c459402780e20a6c29280ab196a009a012c3df01c20c34012879681c30f7c50580ad13f20074070820109f618542c686b111f5038650580b9929a240c4da88b114da26e2056c0ad06a602e406c8472817301941f583f7015a007401f83df06a60dfc1ae803306be0d44073829909e202541ff8db90cbe2adc04c8df3160201c430a861d17d60bf42c685e102e23104610821517e638d405c88fd065e1ed205cc001012a02e46d640bf86f601941f740ad807e0074073829911650076056806106a600fc00e818b078a12241be4061815a02fc01b8060817f0d4c6594061815a2f8400e8b8f06a61e0200ec0ad078a00741f1803f069a0d4c3cb849d053a2b940d58061017e03841bd813281c3070414e81ab08c2182c0fd40bf843a3202030c29d15fa04140a386f71002079200ec01d057a127403080ad07860f1c12d8ce1037a0ac433d401d815a0074012c075057a127403083c30252034409180cf01fa0b24012401d815a02fc15e8bbb0c16003415e849d078a0f0c0ef801d0d1902fe05683c5093a01841e383c3052e024c1a98d8f02562d0c70480c3018a133c1478cff013222da056c0bf093a0c34030838900e603841b883e3007e0f7c1aa8b1906ee11cc21280d300ca030c07682bd0dae317408781691b76133c0564169893a01cc186817502d2328426e8caf07ee05bc27d86150c3a) (ReplayFast.packedGroup 6 0x5a10ec4e901c5055e0ab801c842b0afc2918299016d07d60c7847903162ca205bc3050a3a02dc0fa802a84072c3c586818314090806002817f002d07ee0c18b9483e70d0419141dd86820caa009c343002506e61a2801283070d1c00941798692004a025c04b0025052e1de801281ff0c9c009406f803201ba077c2b70469035615d80fe81971a0400940b984f2170a053c3f5014d02961dd812a80af0fc408040538406015c0238053019607ec002811b1c16024a029c0570032004c10081f31a9a322c19b8053000a37d406a830a80a707cc0e080570032004c28980e301d610ac0238025002e305453280b90b22162c2c9858d030605e462f85ed0a6616642af85a701e20c6c0ee81450372052c02980ee80af0064009820103e6353405280051bea035402b822704e1029600b81f3042a011c20d8def0412029210ac1171801082628989ca84030804101c0b507ea03b2100c0190cfa06240aa809503f607f62388baa83f707ec0fe41ff8032004c24c844101aa1d3a0fec1f30032126431a847701aa0d920fdc1fb09de37d458c86331bea10845f08b0b041507ee00c8df51732004c0f9829917b6015c5e9827083f3382c02341f381ba0fcc05a41e5863a004a0f1c6bb0009077e2838af680cf019c00940ff84c603fa0e2c019015d025e0a48096800b00144da40b9800a02e2012c005004906de00281b680c7001403141c1800a1daa0d5c00504e500e60028038832f00144db418f800a1ae20c4c00506d10616002888682ef00144644173800a0cc20b8c00511d505be002874882d700144864169800a23020b3c0051159057e0028e2282bb00143f94159800a38320aac0051be5054e0028a7a829b00142be4143800a23b209dc005123504ce0028894825700144734129800a254a092c0051315046e002877c822300143c7410f800a22f2080c005109503f6002885881e7001445040f1800a2592076c005133503ae002894c81c700144d140dd800a26ba06bc0051279032e00287b6817f001441540b5800a1f8a057c005108102b600288988153001443540a5800a1fda049c0050f3d0206002880c80e700143d54071800a36442e04061800a319a023c005137100fe00282e513ee26d2013cc71013d007e0028930803b00144584017800a240a00ac16b0346380c00a4011847a21ba002c00500220b4c00884fb0c2a06442c6803f000a005c00e806102ea007c10480270152029405789a1031234a4631894914ae252a013c01d000a01840ba84fb0c2a0db400fc01d00e23404008401d802201c4002801d0dae042461e8026803b004427d86150b1a00fc002801709ae2e7400e80a9004e02044d08175041202bc694815f0f6202d200ec03f000a00740568046803b00fc0568196802300fc002801709e6004400c804702ea007403984f1160218542c6822f140e348444e84d4803b00140088019008e007405f8d490a36024c00f8c3c817f007400880050032011c0498196803b00fc00280111a92146c28b809309e601c4505801c814b0404695820a80e72c0430d853311ee240403988e30ef6029464b40b589ae18dc2e640af89f6186c2998901017e01ce5498dd280e313cc01f8071000a149403980af019602d424d804702ea13ec30a84d7060e0ccc65a87b0819713cc36f40af815e12144b140af807e12144d684fb0c3e16bc00b8da1000a01cc05781491ac902be247848504362662040c04702ea0cb2039c03f00e2001400b822d016a279427d861509ae011c0ba8333008e05d44f280711376392406e80d6807f0014040803f00e6020400284f3004e00645f0801105a600dc5c784770f0101ce04080730009020600280cb05a600140408d91019613ec30d8533008e05d400b80bf091e0f7c00980eb0772258c64b89608103224c06584fb0c3614cc30a857f000a011c0ba801709ae035c04080af045a03742a382eb06e6173206ec4fb0c2a15fc30d853309ee0dcc25d4081802e001406580d709f618542c6804702ea22bc436822118261e440408880815f005c00280cb01ae011c27d86150afe05d426b80af0a8e24040a682e11a021e82057c0cb09f618542c68005008e05d400b8c131402130416980dd0102252c057894881bb032c0028047006e065c6168ce081af011c0ba82d3017d032e002804702ea032c48e86c111d1032e00280711b22011c0ba80170196035c35484f50c2a15fc2c686dd0f5a078c43b40d7800a01c46c8804702ea02043548d290d82242a065c00500e236440238175002e135c2a3886d117e24040a68bb90f421854040857f05c102fe27d8615032216344cc88e9132a304c6de8a23127e08f40d98ce112a902be25085e6815b00643c340a9803213cc1f28073803200446c880b4800b01cc27d86150b1a0014057826b11f501ce0028073002e02a447d87db0eca02b400c899305b63152056c0050fb6004c02584fb0c2a18742c6855f04d603cc0ba814504ea317c4af40a9800a1f6c4d989a71c8a1962039c00511f601cc05484fb1a02185469e89468153044400c800500e6050c0ba80a880e713cc014807300e213ec30a858d000a23ec60a8947058209ac0ba869b024a0c32039c4fb0c3614cc002801702ba264c4af80eb03e6004c1ef89a6804f13cc013827480c33484179401790ae01cc00884fb0c36)))) (q (q (ReplayFast.packedGroup 6 0x3d46bc83ea8007000c051802f06a20082018cc6b07d100be051801d07be065c023841f029a2e3c68e8bf502ea028c00c816b006e001c61684f119c2005c07d871905ea0fc44a24021803a065c0128047083e000c051801902d60324010847b0bfa06442f58605089200bc25b8047032e028c00c816b039e02b44e08b3106ea1902017c047003205ac23d86010b0e29c46a08a7d034e03f2010c42b036606d40108a71150a2a1c01881c900820c240f98a7d0b66310462585b905a202f401a8a89073207741ec80e50dd1008621581cd03962cc459a8b1f005e01041848c41189607cc2d982d1017a008201ac3df07fd008600c83df1bc20ffc0728b3716722a6c1ec807e8007028c00c816b004a065c023814d012a055420f89d10042000c01c843d16760f7c44e805319b230dc05081cd1515000e023841f00322fd401d8b7d189600d40f08363000604ac0e2813301f6139c670813a80772e9400c803b06c62eb4056800306ce33545d740ad8032071411c81328077006404e808b013632a45b2835519aa300c0018a8b039604ca010c155012a2e9400c86c5175a00845fa833f07422ebc1b380ec8043055404a80390042312c01d80fc8147009423b80a3012a055459d80ad1bb210f2056c19708ee03f45d580ff028605ec05640a3832e11dc5fa833b01fa028c07f80bf0285028e0518a54817f03f40ba801d047209ac2c8857b0362028e02581c081230f2c0b78189174d01ce05181ff07c900962398073032e001420c8025002e03f41888201091a17bc2ca8c1301d6002c0484025800a10640c7818b02ce005c4df84310d8617bc029859501ea009413340b981021f3c05f40b78132163a053c665017d027e00e80fd05de03aa041c12d005100ae23683e10056387c644850707c211b40158de10d4e22942908305056e387c6b983ea8057020c23685070a4213ac0ec8457089600ac15e8bbb1c620bfc10f8b0b016e2f4c04f8b191b3e107204fc2bd1b1a034409182a90272027c1d8833517a204443cc402b80562f0c0ec8bc907022c646568988810711b423485070a42020c043808b03b22f2411382bf17860a8c05b8383093d023614883ca80ab07ec520400b8946009c005805519c206fc64f400b814e003c00584a3059e33840aa81c7011a011c0d9805305722e6c05c84cf01be078a053c4a3038e023436b810901a5009e00b8027025a136c0298047029a121466785ed014e33840d980fd01aa195c277810d0009029e26d802700a6007c05381131c260012089c02700a6053468d80fc814f011c08985f3014e065a096c12d004e03360a68005019a178c023841b002e0c4407e412d802e011c242814d004e02d4078805309b6333c09685f904b601540cb8a230366389c162862f028a0702096c027002e014c0a6812c819b014c066412d82b6007a094c23b0039049604e8d7f0259046e099812b01ae0494094814f0476074a088c3e904ba334a06ac19701aa011a052c0a511ed03ee09980af02561d7406b40d582aa190201fc03f01e9024600f81ef01f9023e04380fb1ab900fe047803f004e127a047ce4f01a900fe28b8027007d0236013801c8013040c0888083011a023c04880091c9e368a088c3ef01ea044472782bb004e0fac4fe8123096201b415a80ef04c202241af807a80db0aec23f806d06be33bc50d411187f632ea07ac0271415035601380288143054c68c406b83d6006a013c1030576048c050806900120aec03583eb07f603541fe802681ab0fac03583ef06ae0284034800901aa34fc0b4800509b20aec1fd81bb18220504023814d0d8a0b6418b809f0836292411484d101da119c0aa865d10ce0dbc0a840a18142149415d851d02060fbc1f583a91b720acc0f581228143040c69f80f501420aec36b83ef07d61b1462181bb0752008c21388c7069503d606a81110206035402380f506ae0fba088c0ed02aa025424e8197003219cc0b881fc81eb00140cb841901ea043e0aa865c81df0aec15a82b30282339a06ac0ef00120aec0818cbb1a7214941fe83fb0962048c035809f037a26f406a82b505660aac2688c11043e08a41f781a902aa0a540ac8b7081df040c65d80ef07520fba077ccbb00d2040c0508adb1b160aec04f80ef14ea066426982b303ce36ea086cce100aa099207ac3bb01b901be037821b01ea03440c640f59bf6148400c849d00ea0b0410286e5183a0c3206fc20b1b75024e6c880738126317c0394093800a05a407e81970462005a039c19702ae0012010c33f0042003c6ea406380e61f4403180510a460a640b2851b057e0a640e0800d09020f7c0278691031d01ce03180510a460a640b282bf01bd018e62083fd05320ed417e405180a2018c6ee84830dae053408180530236044421b809280a3018c0a680f500a6046c088809300a201ca07ac2b70206085409140a794b603f2031c0471bba120c28580630dae03d408780a7021a005c0bd801c821b04340298081030a27ba053c1f5025602040548239014d07d608680530e31043e6ee8483056e1cac002841b003a272c00b4063856e018c3958299003207d2031c10d043a018c10e810f043a04340e0822305320fac674822084471f4408681c1053208860a180db19b2298a10ec2b70382148c14c801f1a62094c2c5859705fe0b1410e415782ae) (ReplayFast.packedGroup 6 0x1bc0a585450efd00ae0038103197602dc03580ee804f001c4ae88f7004e269c3b0884d009603a2013c003004e1bb444e802b0cee1ef421281d48057001c001876100562134124804b01ed00ae003895d047a2132013c0070faa2574003802b098e00c401a8027109900d60a58034807315a42f081151982102a01ac3f3081a14d402185650bbe0834097858d1a62343c60a82cd0b3e158c07c40318ec20fcc0a5840d0bca16bc6d08716805f0f8c001402b80060f8c015802d87c2000a015c02b000e235a015c8f707e605240a5840d0bca16bc6d0880e804f012c2ae8da080372c9459181b91411001e00183e3000e00ac00d8b190676141c1f0852103b2009c23a83cb093231744f688a50c11009e00180070a0e0f8c015801b16320cec0ec8003000e00ac00d83e307c2148423a83cb01563174016401d98060fa2003c00307c6006c00384ff06b5001e00183e107c6006c551801d057a0adc01383590796001c659802d806e31ea003c0670316092c0034029942a0f2a013c029004d0076001801b07c60074010802597920094113401d80060f8c00d83e11546337400e802f044e039c29080670062126460083d1183a062c12580891afe00b2018c00307c60f841e5402f80062a8c07383e107c602741d080671afe00bc1e54007800e283a017c00307c2006c29084991802312c0c5824b005b0bdc4968716803b000c1f083e31546148400e802d0f320c040eb88a4805b000c00e83e3005300845e48025875a0fa200ec00315460f8c01380031546000c1f183e10a420f4460e82f88037000c1f183e10a42006c551801d09fe009404d80c71c3e009e3938021802600b45d14013804229340098a54804b000c1f1801d09fe006c55180e707c214840128027005200b4009817903b500b65d381b914b900a600183e107c6006c551801d09fe2f2406780d100520fa2013ca4d102a2e8c0c18b9f004e37f43a3402998d20494639402797920c5462b83e8804b000c2908bc307c60f841e5800307c232241bc83e8804305e40c18b9e803b000c00d8aa3057e0f8429080211bfa0594001801b07c600746a8809b067a0762010c0030a42034415f851d00420bfc182813919ca048a010c0030036148415f8aa307c205940ca8a0a803b000c00d8521057e2a8c1f183e10796387c6fe81648037000c15f83e307c21484015801b042e0f2a00dc00307c60afc29085070056076419e8305189638a423a401785720aec107400f800629ac1d7400b847a1d12004c0551721001e59981b9165d00165c88b551c4a0152001c1c1000e005c001812d01d6001405a80f102b2373a002c00901ba00140038e2907be0b0424d8003008a10441f48bc9005d002600380050006100436f80070006002c00c800901d9002e20083e4801304b407880b502be005c26d879a800f00b4012816b000e014c00b801d016a136c0a6800a800f009400180070012005c26d804702be05ac08e800f02ba092407d81ab16d20dd453c400f80060a72003c025000e001400183eb07de1074362800f1716146c0918d5b199637e41ef802e8013000c00480f51976040c04780d107f60fbc6ae801b00da0224077400797ea00dc0ba80251a4205ac00180cf0042001c0f880b102ba30b40a6841d16d22d74081811d036e05dc53c83750e310086012800902be05d400181c1019e001400380b102ba092407e802707be10fc5b4811b06a62db41b78020804f012c51540258006001400c802510f605d40e0801704d616442bd80fd02ba012c0d8402580320f9401280050932011c01380d9070e0ecc207835707d6042406980371aee37d420b810e804f001424c801900ee275c1e481290195009600280030586319408b80030a49002e01281c0800b0334013800507be0372002c03f02be001400580ed09b22a84016814f0381009e0018083002e002c00280ed01d60794014400b819a005c013800a805f0a740ec4027804e000c0028d3d0c0a0c341d9848d02b212ea016c00301e100a60b080fc804f00fc0754025828a00b200fc14b0099002e01480038006007c01280691b22002c013847916320a64136402787be007a012c01f00a2000e00b8047004a009c0018005005e106c6f7825504121fa2001c003003e009403183df0382285c12880fd0096048400e4027890a136c0af81aa804b007c00b806900e2364402980050232029a00fc02501ea009c00b801f0381009e00184ef004a002c0424025804e009424d80170932011c04f80fb00620fc447b89450eba03ca012c02502e603f400b800502be346a018c057015d00be002818f14c9009e013802f040203f2017c027004a05a401780af02020fc405c402f804e001401788f703f22512017c017004e00940b4802f02e61f3a017c027004a05a4002815f03d2035a013c0031a920f92012c01907c9007e07180dd016a156c00f4003804e00940018093005e126c0188351187500c61d38030804f00940018093005e109400c849b057a34e401a8d95004e19dc12f4035804a000c049802f003201840aa8047084a05d40c38035083a01742ba4035832e107c012801718c60d5c02c402f893611dc30180730121000e0aa8095000500860b58719010202a405282390269000e051800307be0064010841d023a3362010c019001e01ec03e80871bf2)) (q (ReplayFast.packedGroup 6 0x3c02a842100060024011400b8006001401a80110952064c1408d870e7e002c0f6876480171c5c3978c130b2215ec00581ae8023001438b800300d612a464a8b1507d6027c04a83fe8007000400780050006005c14286e30092004402a80bc802f0004007801700aa014c22b801b0c16013c0188087014e05fc03e401b801e001400b80530002015458c8457089a00d40578b7b006e006c01881ed010d005e000802f06b5000e0078003002e00bc004c09b0002387c1138008802f014c22b8e1f03b1000e0078099000a0a14371808507690006000800f005e000c00b8e1f0c4d005e00b8137027d005e00b8023089a11640044023800a01ac6d24017800a01ac0114003805e005c000800f000a0a1400188b3000a01ac021805508ae32540ec803100360f2c6c980ac8007000c0218055006a364c05a4035809a01e2001c00500d60a24142819d0006117428b8bc9011a02d41c28b2d07a6028403c4017802e00bc2564017800a000403580171b6a0bb41424017801e114c00b40239b6a369200bc45b005e0022000c02f00010046002806100de067422f85a88003003c00280010466387c01180611b3200440cd80050d96111a008c00f000208cc70f8061000a00443714001800200246e08016802304f43134001801e01540ec844b08ae010c01c800500d6325414180111b260ca40008b14802301340a5801080470f2c1198e1f1bfa0182007c02f001e10ac01a847500120cf419d809d013e008c0d0827a806b00141198e1f0c4e02440e8807300c1003e01a800f007600bc0a580391b520f2c70f8627191200f403b8be1000a01ac44e887b04362fd426a80d116ad00f657b8afb07b22a3a01dc02f004d003e01a899d00761d6c0a7802f001e12643398030806b00bc3b28045004e053c00f804b13f5005e5e483e8802b00b470f400581ce0012007c00f004d0016017802d000a009a000c04d0582071c01c87470096005c01a89e913f600f409380b303b228e422b845100022adc1c88219046e15046488c7513b100460c58079108e013a002c02f005a0014007c3cb00bd0016016802f001e00140088015016e08f40a58039012608cc0288163145638cc025807880a300b401782331c3e024c1e580150022003c11e8b6f008637f46c980570316352c4398082802b00b4017814b007208cc70f8093016200440078717029e2bb411d8015008637f46c98057044a2ab43f3401591661c5a008c00f005a005401780630296014401c80930796012c00b8a2b1b2608e40084015800a003c016802f0076005402c80db009627a200ac00f005e0014034802d0e2e02c405b88b3008632546c9801480b3052c01c83cb012608cc02c804300aa364c03c405994822d545b781ad02c62ca200bc0430069005603d804e800b00bc007802d000a0f2c01c80590002380c1468bdf002a016a002c01f001e00b400b8dfd002a010c389800516aa07dc04f8338802f003c0168017034a068c044809d00460f4419c81d8802f005c6c98075043612740218713000a08fc6b540178002017402680c116aa2c5403f801717ea314411c80a916d606e45b4405b8072052c0478b7e80b305f4058814b0426261a007c00f005a00bc02c80890116069419e80bd03b200c4049807d162a2d5401b843500da328202cc00f005a00bc58c80a506760764018809307a20e9402d807c801f00b401780b9001e02fc02c8b190c1602f4323809f162a01f401880ab13f501660078069016a325438b8b150e2601640268043043e300404087b2817f022c05ec02f1632182c19b81d90062024c58a807c817300b4052c02f001a067c044809d044e0f440ec4079831601e40528b1a816f108402a8b42816b00bc1e58747007102ae62681790071016e02d80aa80bf052c01c405b8002017c02d84451b1102c619483cb0071005e24c8474800f001c00b400b800e002a002c007000900460038010815f001c0704003840e000a056c0070a5902ae0038742815303dc0014049800e0122053c007028d029600381308147001c10740a1800e316a04fc0070dc9025e0038708812b001c6124093800e3892048c16d0005023e00382c6810f001c0824085800e308a041ccd100050206003877480ff001c419407d800e1bda03dc00705d101de00384c680e72484001407186d6000a037c00717b101b627e800280d713b4001406989d6000a031c0071025018600382e280bb001c16f4059800e093202bc00705b90156234800280a711b40014051800e1cc2026c0070491011e2838002808b001c4af40438a02000a020c505000500fe00382928077001c4ab4039805e2e5400180390e2e076427e867d08d2115c64a876280732be436680c3186212a41f540358096290200ec09b011602741d1801c8063000c033850703be196c0dc8af4803f001c41c802d109a203c00f80310efe282c4168717029e08b40e94031800e007c3fc880f107200b4426871707e6025c01c84c50b2609a200fc0071c9a215c41c880f09b600b4426848500621dfc1f9814911a6007c00c88428063001c0018031105a39344228839101e136c016884d0e2e053c12c8aa1103e210c27682a504363252018c00710ae12147268839101e136c016884d0062210c469877f02060fac1fb82108063001c001880f09b600b442688390032) (q (ReplayFast.packedGroup 4 0xbc00380150011001e01780050049000e000800300d200bc0028017044e003428d8071001e0ae4115802d0012019c0098087000e00440c0864d0c0e00a470f8c1d1962189c58e8a0f125a2b345db8a6f012e30aa008c005005a029a006c00b000601a4016802f001e00341318a9117760f2c008400d80160004007802f000a00340168c3d01a600cc00b82270012019c1e58233183a300405181c314ed005e00e8011805e0004016801100110016007801704b6001200bc00300d2003c15d8d1f0175000e016802f00060fa41d3800f07d6042400b80010016006400d8067187a019400fc3cb1802188405182a7183a29da00dc00100060fa41d38203002e01da00cc00307d20e9c00b8001003a007a001c0170002000c1d6801d005e007a001c01b07de0ffc00183a7002e000400c8e1f003f01dc101401b801e041c1ff4003805e31a47108002802f003c0058d7d0056282a007c02f001e00b40134011979200441f4400f8002003c00b83e91792002200bc00f000210040048011875a2f24639400f88022f1c1f58401018a003c70f810a801f0fa41f584010016047c31083ca8003011c000400b80820002004c3550005001601f8000800700040238020800300b4017800300160004002806b003e012c4fd8087014e05fc64a8a088007) (ReplayFast.packedGroup 1 0x140058001005e00b400780030d3e019401b80070012019c00b800d1912007c1f4400d8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20168 : (runProg 6 (evenMask 217) (s20168,get4 s20168 0) p20168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u108 := (R (R (R u106 (R (R Z2183 u98 98) u105 105) 106) u110 110) u122 122)
  have u74 := (R (R (R u106 (R (R Z2187 u98 98) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2242 108)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s20168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5076 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1126,(R (R Z6788 u68 68) u80 80),Z1126,Z1126⟩,Z2454,Z3809⟩,⟨⟨(R u7 Z317 7),(R (R Z5234 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R (R Z6999 u28 28) u52 52),Z1384,Z1384⟩,Z2744,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨(R u109 Z632 109),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1656 u80 80),(R (R Z7461 u80 80) u98 98),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u108 Z3114 108),(R Z4745 u76 76)⟩,⟨⟨Z882,(R (R (R Z5704 u63 63) u117 117) u127 127),Z882,Z882⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z7740 u28 28),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,Z3530,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5102 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),(R (R Z6821 u68 68) u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨Z334,Z5296,Z334,Z334⟩,⟨(R Z1469 u30 30),Z7220,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u56 Z2826 56),(R (R (R Z4309 u63 63) u90 90) u127 127)⟩,⟨⟨(R u74 Z695 74),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1735,(R Z7522 u28 28),Z1735,Z1735⟩,(R u126 Z3303 126),(R Z4778 u76 76)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2010 71),(R Z7809 u98 98),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3609,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5146 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1202 56),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R Z2612 u98 98) u122 122),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u1 Z404 1),(R Z5328 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1546 126),Z7273,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2941 57),Z4426⟩,⟨⟨(R u71 Z751 71),(R Z5557 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z7581,Z1818,Z1818⟩,Z3372,(R Z4832 u76 76)⟩,⟨⟨Z1070,Z6397,Z1070,Z1070⟩,Z2052,Z3658,Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5196 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z6883 u52 52) u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2662,Z4055⟩,⟨⟨Z531,(R Z5366 u90 90),Z531,Z531⟩,⟨(R Z1602 u127 127),(R Z7416 u80 80),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u57 Z3021 57),(R Z4602 u107 107)⟩,⟨⟨(R u1 Z827 1),(R (R Z5646 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u109 Z1908 109),(R Z7645 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3441,(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨Z1103,(R Z6728 u68 68),Z1103,Z1103⟩,(R u108 (R u106 Z2280 106) 108),Z3762,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5082 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1132 7),(R (R Z6796 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2475 u44 44) u64 64),Z3829⟩,⟨⟨(R u71 Z321 71),(R (R Z5246 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,Z7035,Z1390,Z1390⟩,(R u62 Z2780 62),Z4203⟩,⟨⟨(R u109 Z644 109),Z5429,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),(R Z7469 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z3119 u122 122),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5734 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,Z3545,Z4930⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5111 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R Z6828 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2548 121),Z3875⟩,⟨⟨(R u7 Z338 7),(R (R Z5302 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1485,(R Z7238 u28 28),Z1485,Z1485⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4322⟩,⟨⟨(R u7 Z713 7),(R Z5495 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R (R Z7529 u28 28) u52 52),Z1779,Z1779⟩,Z3319,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨Z973,(R (R Z5846 u63 63) u127 127),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z7830 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3616,Z4960⟩⟩,⟨⟨⟨Z156,(R (R Z5174 u84 84) u117 117),Z156,Z156⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z6858 u68 68) u98 98),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R Z2635 u52 52),(R Z4002 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5338 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,(R Z7290 u52 52),Z1555,Z1555⟩,(R u57 Z2946 57),Z4471⟩,⟨⟨Z774,(R (R Z5580 u63 63) u127 127),Z774,Z774⟩,⟨Z1831,(R Z7590 u28 28),Z1831,Z1831⟩,Z3380,(R Z4842 u76 76)⟩,⟨⟨Z1077,(R Z6551 u28 28),Z1077,Z1077⟩,Z2071,Z3670,(R Z5008 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5204 u90 90) u117 117),Z270,Z270⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z6912,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,Z2694,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1606,(R Z7427 u80 80),Z1606,Z1606⟩,(R u57 Z3034 57),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z5658,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,(R (R Z7689 u28 28) u98 98),Z1926,Z1926⟩,Z3456,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨Z1110,(R (R Z6754 u28 28) u68 68),Z1110,Z1110⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3776,(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5088 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1141 7),(R Z6807 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 Z2486 108),Z3854⟩,⟨⟨(R u71 Z326 71),Z5262,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R (R Z7194 u80 80) u98 98),Z1427,Z1427⟩,(R u62 (R u56 Z2787 56) 62),(R Z4239 u117 117)⟩,⟨⟨Z667,Z5438,Z667,Z667⟩,⟨(R u1 Z1675 1),(R (R Z7486 u52 52) u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 Z3182 62),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5741,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z7752 u28 28) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3568,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5116 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1183,(R Z6834 u68 68),Z1183,Z1183⟩,(R Z2582 u52 52),Z3879⟩,⟨⟨(R u7 Z342 7),(R (R Z5312 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1496 u125 125),(R Z7250 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2877 u117 117) u127 127),Z4362⟩,⟨⟨(R u7 Z720 7),(R (R Z5508 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z7545 u98 98),Z1791,Z1791⟩,Z3333,(R Z4800 u76 76)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5858 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u71 Z2023 71),Z3620,Z4968⟩⟩,⟨⟨⟨Z164,(R (R (R Z5182 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨Z1235,(R Z6864 u68 68),Z1235,Z1235⟩,Z2645,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R (R Z5343 u90 90) u107 107),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1581,Z7338,Z1581,Z1581⟩,(R u121 Z2957 121),Z4494⟩,⟨⟨Z779,(R (R Z5597 u63 63) u127 127),Z779,Z779⟩,⟨(R u108 Z1852 108),(R (R Z7595 u28 28) u52 52),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3386,(R Z4854 u76 76)⟩,⟨⟨Z1089,(R Z6709 u52 52),Z1089,Z1089⟩,(R Z2081 u120 120),Z3689,Z5037⟩⟩,⟨⟨⟨Z291,Z5211,Z291,Z291⟩,⟨Z1358,Z6958,Z1358,Z1358⟩,(R Z2713 u120 120),(R Z4135 u84 84)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z5397 u90 90),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7437 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z3069 u107 107) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R Z7696 u28 28),Z1937,Z1937⟩,Z3471,(R Z4906 u84 84)⟩,⟨⟨Z1115,(R Z6761 u68 68),Z1115,Z1115⟩,(R u62 Z2362 62),Z3784,(R (R Z5064 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5095 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R Z6813 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2509 57),Z3861⟩,⟨⟨(R u71 Z330 71),(R Z5283 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7213 u52 52),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 Z2815 126),(R Z4263 u90 90)⟩,⟨⟨(R (R Z677 u10 10) u30 30),(R Z5460 u117 117),(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨(R (R Z1706 u98 98) u105 105),(R Z7510 u52 52),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,(R u126 Z3203 126),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z943,(R (R (R Z5749 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z7773 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3589,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5126 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨(R u56 Z1195 56),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R Z2607 u98 98) u122 122),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z364 71),(R Z5321 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1535 126),(R Z7265 u98 98),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u56 (R Z2901 u52 52) 56),Z4414⟩,⟨⟨(R u71 Z745 71),Z5535,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,Z7565,Z1814,Z1814⟩,Z3352,(R Z4821 u76 76)⟩,⟨⟨Z1038,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1038,Z1038⟩,(R u56 Z2042 56),Z3642,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R Z6871 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2655,(R Z4027 u76 76)⟩,⟨⟨Z500,(R Z5352 u90 90),Z500,Z500⟩,⟨Z1590,(R (R Z7401 u28 28) u80 80),Z1590,Z1590⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u45 45),Z7613,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3425,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R Z1098 u30 30),(R (R Z6721 u28 28) u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2207,Z3716,Z5045⟩⟩,⟨⟨⟨Z295,Z5228,Z295,Z295⟩,⟨Z1372,(R Z6982 u28 28),Z1372,Z1372⟩,(R (R Z2718 u84 84) u120 120),(R Z4147 u84 84)⟩,⟨⟨(R Z625 u45 45),(R Z5406 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1643,(R (R Z7448 u28 28) u80 80),Z1643,Z1643⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4734 u76 76)⟩,⟨⟨Z873,(R (R Z5692 u63 63) u127 127),Z873,Z873⟩,⟨Z1953,Z7713,Z1953,Z1953⟩,Z3509,(R Z4914 u84 84)⟩,⟨⟨Z1121,(R (R Z6782 u68 68) u80 80),Z1121,Z1121⟩,(R (R Z2425 u45 45) u63 63),Z3801,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5077 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R (R Z6790 u68 68) u80 80),Z1127,Z1127⟩,Z2456,Z3823⟩,⟨⟨(R u71 Z318 71),Z5240,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R Z7011 u98 98),Z1386,Z1386⟩,Z2772,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1657 u80 80),(R (R Z7463 u80 80) u98 98),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z3115,(R Z4746 u76 76)⟩,⟨⟨Z884,(R (R Z5707 u63 63) u127 127),Z884,Z884⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z7741 u28 28) u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,Z3531,Z4922⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5106 u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R Z6822 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2541 121),Z3868⟩,⟨⟨(R u7 Z335 7),(R (R Z5297 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R Z7225 u52 52),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u56 Z2828 56),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5488,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1736 u42 42),(R (R Z7523 u28 28) u98 98),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u126 Z3306 126),(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z7810 u52 52) u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3613,Z4953⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1203,(R (R Z6847 u28 28) u68 68),Z1203,Z1203⟩,Z2613,(R Z3990 u76 76)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5331 u90 90) u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1547 u90 90),Z7275,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u57 Z2942 57),(R Z4434 u107 107)⟩,⟨⟨Z765,Z5566,Z765,Z765⟩,⟨Z1819,(R Z7586 u52 52),Z1819,Z1819⟩,Z3373,(R Z4833 u76 76)⟩,⟨⟨(R Z1072 u117 117),(R Z6495 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2057,Z3661,Z4997⟩⟩,⟨⟨⟨Z267,(R Z5197 u90 90),Z267,Z267⟩,⟨(R u121 Z1280 121),(R Z6907 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2663,Z4079⟩,⟨⟨(R Z540 u76 76),(R Z5368 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1603 u127 127),(R Z7418 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z3022 57),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z7662 u98 98),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3443,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z1105,(R (R Z6729 u52 52) u68 68),Z1105,Z1105⟩,(R u108 (R u106 Z2282 106) 108),Z3763,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5083 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R (R Z6798 u68 68) u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2477 u44 44) u64 64),Z3830⟩,⟨⟨(R u71 Z322 71),(R Z5254 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z7036 u52 52),Z1391,Z1391⟩,(R u62 Z2781 62),Z4206⟩,⟨⟨Z646,(R (R Z5430 u63 63) u127 127),Z646,Z646⟩,⟨(R u1 Z1666 1),(R Z7471 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5736,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z7748 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3563,Z4931⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5113 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R (R Z6829 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2560,Z3876⟩,⟨⟨(R u7 Z339 7),(R (R Z5306 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R Z7240 u98 98),Z1487,Z1487⟩,(R (R Z2874 u117 117) u120 120),Z4327⟩,⟨⟨(R u7 Z714 7),(R (R Z5498 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z7530 u28 28),Z1787,Z1787⟩,Z3321,(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z976,(R Z5848 u117 117),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z7832 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3617,Z4964⟩⟩,⟨⟨⟨Z161,(R Z5176 u84 84),Z161,Z161⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6860 u68 68) u98 98),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2642,(R Z4005 u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1565,(R (R Z7297 u28 28) u80 80),Z1565,Z1565⟩,(R u57 Z2947 57),(R Z4478 u107 107)⟩,⟨⟨Z775,(R (R (R Z5583 u63 63) u117 117) u127 127),Z775,Z775⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7591 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3382,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨Z1079,(R Z6611 u98 98),Z1079,Z1079⟩,(R Z2077 u120 120),Z3671,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R Z5206 u90 90),Z287,Z287⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z6916,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,Z2695,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z545 u107 107),(R (R Z5384 u90 90) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z7433 u80 80),Z1614,Z1614⟩,(R u121 Z3046 121),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5659 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z7690 u28 28),Z1928,Z1928⟩,Z3458,(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨Z1112,(R (R Z6756 u68 68) u98 98),Z1112,Z1112⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3778,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5089 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 Z2497 108),Z3858⟩,⟨⟨(R u71 Z327 71),(R Z5264 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7199 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u62 Z2789 62),Z4248⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R (R Z5442 u63 63) u127 127),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u65 Z1698 65),(R Z7491 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z3191 62),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨Z917,(R (R Z5742 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1990 7),(R Z7760 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3569,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5120 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u56 Z1189 56),(R Z6836 u68 68),(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R Z2586 u52 52),Z3881⟩,⟨⟨(R u7 Z343 7),(R Z5314 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1497 u125 125),(R Z7252 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u56 Z2888 56),Z4371⟩,⟨⟨(R u7 Z723 7),Z5525,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1794,(R Z7550 u52 52),Z1794,Z1794⟩,Z3335,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩,⟨⟨Z1023,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1023,Z1023⟩,Z2030,Z3632,Z4972⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6866 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2646,(R Z4022 u76 76)⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z5345 u90 90),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨Z1582,(R Z7343 u28 28),Z1582,Z1582⟩,(R u121 Z2962 121),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z780,Z5606,Z780,Z780⟩,⟨(R u108 Z1861 108),(R Z7596 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z3388,(R (R Z4855 u76 76) u117 117)⟩,⟨⟨Z1092,(R (R Z6716 u68 68) u80 80),Z1092,Z1092⟩,(R Z2082 u120 120),Z3690,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z292,Z5216,Z292,Z292⟩,⟨Z1361,(R Z6961 u28 28),Z1361,Z1361⟩,(R (R Z2714 u84 84) u120 120),(R Z4138 u84 84)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z5398 u90 90),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1634,(R (R Z7444 u28 28) u80 80),Z1634,Z1634⟩,Z3071,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z5688,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1939,(R Z7705 u98 98),Z1939,Z1939⟩,Z3472,(R Z4907 u84 84)⟩,⟨⟨Z1116,(R (R Z6762 u52 52) u68 68),Z1116,Z1116⟩,(R u62 Z2364 62),Z3786,(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5096 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1158 71),(R Z6815 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2512 57),Z3862⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7214,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u126 Z2816 126),(R Z4266 u90 90)⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z5462,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,⟨Z1715,(R Z7512 u28 28),Z1715,Z1715⟩,(R u126 Z3208 126),(R Z4771 u76 76)⟩,⟨⟨Z958,(R (R Z5752 u63 63) u127 127),Z958,Z958⟩,⟨(R u7 Z1996 7),(R Z7798 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3591,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1197 56),(R (R Z6841 u28 28) u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R Z2608 u122 122),(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u71 Z370 71),(R Z5322 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),(R Z7267 u98 98),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5538 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R Z7566 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3353,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1044,(R (R Z6021 u52 52) u68 68),Z1044,Z1044⟩,(R u56 Z2044 56),Z3644,Z4986⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5193 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),(R Z6875 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2658,(R Z4030 u76 76)⟩,⟨⟨Z503,(R Z5356 u90 90),Z503,Z503⟩,⟨Z1591,(R Z7404 u80 80),Z1591,Z1591⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5633,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z7616 u52 52),Z1894,Z1894⟩,Z3433,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨(R Z1100 u30 30),(R (R Z6723 u68 68) u98 98),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2210 u44 44),Z3750,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z296,Z5229,Z296,Z296⟩,⟨Z1373,(R Z6990 u52 52),Z1373,Z1373⟩,Z2740,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z628,(R (R (R Z5407 u63 63) u90 90) u127 127),Z628,Z628⟩,⟨Z1650,(R (R Z7450 u28 28) u80 80),Z1650,Z1650⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z875,(R (R Z5697 u63 63) u127 127),Z875,Z875⟩,⟨Z1954,(R Z7716 u52 52),Z1954,Z1954⟩,Z3512,(R Z4915 u84 84)⟩,⟨⟨Z1123,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1123,Z1123⟩,(R u109 Z2429 109),Z3803,(R (R Z5073 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R (R Z6791 u52 52) u68 68) u80 80),Z1128,Z1128⟩,Z2463,Z3827⟩,⟨⟨(R u71 Z319 71),Z5241,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R Z7015 u98 98),Z1388,Z1388⟩,(R u62 (R u56 Z2774 56) 62),(R Z4191 u90 90)⟩,⟨⟨Z637,Z5418,Z637,Z637⟩,⟨(R Z1658 u80 80),(R (R Z7465 u80 80) u98 98),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u108 Z3116 108),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z897,(R (R (R Z5724 u63 63) u107 107) u127 127),Z897,Z897⟩,⟨(R Z1974 u110 110),(R (R Z7743 u28 28) u98 98),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3533,Z4924⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5109 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),(R Z6826 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2542 121),Z3873⟩,⟨⟨(R u7 Z336 7),(R Z5299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u30 30),Z7233,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u56 Z2829 56),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z5490 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z7524 u28 28),Z1770,Z1770⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4785 u76 76) u90 90)⟩,⟨⟨(R Z968 u84 84),Z5841,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z7817 u52 52) u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3614,Z4955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R (R Z6856 u68 68) u98 98),Z1210,Z1210⟩,Z2632,(R Z3994 u76 76)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5333 u90 90),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1553,(R Z7276 u52 52),Z1553,Z1553⟩,(R u57 Z2944 57),Z4450⟩,⟨⟨Z770,(R (R Z5571 u63 63) u127 127),Z770,Z770⟩,⟨Z1822,(R Z7588 u28 28),Z1822,Z1822⟩,Z3375,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1075 u117 117),Z6513,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2067,Z3663,(R Z4998 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5199 u90 90) u107 107),Z268,Z268⟩,⟨(R Z1282 u90 90),(R Z6909 u98 98),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2664,Z4099⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5369 u90 90) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R (R Z7421 u52 52) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z3032 57),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5652 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z7687 u52 52),Z1924,Z1924⟩,Z3452,(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨Z1106,(R (R Z6749 u68 68) u80 80),Z1106,Z1106⟩,(R u108 (R (R Z2293 u76 76) u107 107) 108),Z3764,(R (R Z5057 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5086 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),(R Z6799 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2480 u44 44) u64 64),Z3833⟩,⟨⟨(R u71 Z324 71),(R (R Z5257 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,(R Z7180 u98 98),Z1392,Z1392⟩,(R u62 (R u56 Z2783 56) 62),Z4210⟩,⟨⟨Z652,Z5432,Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z7472 u52 52) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4754 u76 76) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5737 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z7749 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3564,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),(R (R Z6831 u68 68) u98 98),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2570,Z3877⟩,⟨⟨(R u7 Z340 7),(R Z5308 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,(R Z7248 u28 28),Z1490,Z1490⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5502 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z7541 u98 98),Z1788,Z1788⟩,Z3326,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z982,(R (R (R Z5849 u63 63) u117 117) u127 127),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z7842 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3618,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5177 u63 63) u84 84) u127 127),Z162,Z162⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z6861 u52 52) u68 68) u98 98),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2643,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5340 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1579 u63 63),(R Z7318 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2948 57),Z4486⟩,⟨⟨Z776,(R (R Z5586 u63 63) u127 127),Z776,Z776⟩,⟨(R u108 Z1849 108),(R Z7592 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3384,(R (R Z4850 u76 76) u107 107)⟩,⟨⟨Z1082,(R Z6617 u98 98),Z1082,Z1082⟩,(R Z2079 u120 120),Z3672,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5207 u63 63) u90 90) u127 127),Z288,Z288⟩,⟨Z1341,(R Z6939 u80 80),Z1341,Z1341⟩,Z2700,(R Z4123 u84 84)⟩,⟨⟨Z551,(R (R Z5388 u90 90) u107 107),Z551,Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7434 u28 28) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z3048 121),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5661,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z7692 u28 28),Z1931,Z1931⟩,Z3469,(R Z4904 u84 84)⟩,⟨⟨Z1113,(R Z6757 u68 68),Z1113,Z1113⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3780,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5090 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),(R (R Z6810 u68 68) u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2504 u80 80) u110 110),Z3859⟩,⟨⟨(R u71 Z328 71),Z5266,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7205 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 Z2790 62),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R (R Z675 u10 10) u30 30),(R (R Z5453 u63 63) u127 127),(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨(R u65 Z1701 65),Z7494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z926,(R (R Z5746 u63 63) u127 127),Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z7761 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3570,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5121 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1191 56),(R (R Z6837 u52 52) u68 68),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2590,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z5316 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1498 u125 125),(R (R Z7255 u28 28) u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),Z4374⟩,⟨⟨(R u7 Z725 7),Z5527,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,Z7551,Z1803,Z1803⟩,Z3337,(R Z4815 u76 76)⟩,⟨⟨Z1030,(R (R Z5862 u63 63) u127 127),Z1030,Z1030⟩,(R u56 Z2036 56),Z3633,Z4974⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z6867 u52 52) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2647,(R Z4025 u76 76)⟩,⟨⟨Z497,(R Z5346 u90 90),Z497,Z497⟩,⟨Z1584,(R Z7357 u28 28),Z1584,Z1584⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4519 u107 107)⟩,⟨⟨Z782,(R (R Z5607 u63 63) u127 127),Z782,Z782⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z7607 u98 98),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,Z3390,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1095,(R Z6717 u68 68),Z1095,Z1095⟩,(R u57 Z2099 57),Z3691,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5218 u117 117),Z293,Z293⟩,⟨(R Z1364 u28 28),Z6964,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2715 u84 84) u120 120),(R Z4139 u84 84)⟩,⟨⟨Z599,(R Z5401 u90 90),Z599,Z599⟩,⟨Z1637,(R (R (R Z7445 u28 28) u80 80) u98 98),Z1637,Z1637⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z864,(R Z5689 u117 117),Z864,Z864⟩,⟨Z1942,(R Z7707 u98 98),Z1942,Z1942⟩,Z3501,(R Z4908 u84 84)⟩,⟨⟨Z1118,(R (R Z6769 u28 28) u68 68),Z1118,Z1118⟩,(R u62 Z2368 62),Z3787,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5098 u84 84) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1161 71),(R (R Z6816 u52 52) u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2515 57),Z3863⟩,⟨⟨(R u71 Z332 71),Z5292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7217 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u126 Z2818 126),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u74 Z683 74),(R (R Z5463 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1724,(R Z7520 u52 52),Z1724,Z1724⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z961,(R (R (R Z5801 u63 63) u107 107) u127 127),Z961,Z961⟩,⟨(R u7 Z1997 7),(R Z7800 u98 98),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3593,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5141 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1200 56),(R (R Z6843 u28 28) u68 68),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R (R Z2610 u98 98) u122 122),(R Z3982 u76 76)⟩,⟨⟨Z387,(R Z5325 u90 90),Z387,Z387⟩,⟨(R u126 Z1541 126),(R Z7269 u98 98),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2938 57),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),Z5540,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),(R Z7568 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3355,(R Z4824 u76 76)⟩,⟨⟨Z1051,(R (R Z6023 u52 52) u68 68),Z1051,Z1051⟩,(R u56 Z2047 56),Z3645,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5194 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z6876 u52 52) u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2660,(R Z4042 u76 76)⟩,⟨⟨Z515,(R Z5357 u90 90),Z515,Z515⟩,⟨Z1600,(R (R Z7409 u52 52) u80 80),Z1600,Z1600⟩,Z3018,(R Z4594 u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5637 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1899 109),(R Z7633 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3434,(R Z4883 u76 76)⟩,⟨⟨(R Z1101 u30 30),(R Z6724 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R Z2213 u44 44),Z3756,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z298,(R Z5231 u117 117),Z298,Z298⟩,⟨Z1374,Z6991,Z1374,Z1374⟩,Z2741,(R Z4162 u84 84)⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1653 u80 80),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u108 Z3105 108),(R Z4736 u76 76)⟩,⟨⟨Z877,(R Z5698 u117 117),Z877,Z877⟩,⟨Z1960,(R Z7732 u52 52),Z1960,Z1960⟩,Z3521,(R Z4919 u84 84)⟩,⟨⟨Z1124,(R (R (R Z6785 u68 68) u80 80) u98 98),Z1124,Z1124⟩,(R u109 Z2431 109),Z3805,(R (R Z5074 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5081 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R Z6794 u68 68),Z1129,Z1129⟩,Z2469,Z3828⟩,⟨⟨(R u71 Z320 71),Z5245,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,Z7021,Z1389,Z1389⟩,(R u62 Z2777 62),Z4199⟩,⟨⟨(R u109 Z641 109),Z5425,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,(R (R (R Z7466 u52 52) u80 80) u98 98),Z1659,Z1659⟩,(R u108 Z3117 108),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨Z909,Z5733,Z909,Z909⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z7745 u28 28) u98 98),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3534,Z4926⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5110 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R Z6827 u52 52) u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2547 121),Z3874⟩,⟨⟨(R u7 Z337 7),Z5301,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1481,Z7237,Z1481,Z1481⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4318⟩,⟨⟨(R u7 Z710 7),(R (R Z5493 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z7526 u28 28),Z1773,Z1773⟩,Z3317,(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z971,(R (R Z5842 u63 63) u127 127),Z971,Z971⟩,⟨(R u71 Z2016 71),(R Z7825 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3615,Z4959⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5172 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R (R Z6857 u68 68) u98 98),Z1222,Z1222⟩,(R Z2634 u52 52),(R Z3998 u76 76)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5336 u90 90) u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1554,Z7278,Z1554,Z1554⟩,(R u57 Z2945 57),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z771,(R (R Z5576 u63 63) u127 127),Z771,Z771⟩,⟨Z1825,(R (R Z7589 u28 28) u98 98),Z1825,Z1825⟩,Z3378,(R Z4838 u76 76)⟩,⟨⟨Z1076,Z6515,Z1076,Z1076⟩,Z2069,Z3665,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5201 u90 90),Z269,Z269⟩,⟨(R (R Z1310 u28 28) u30 30),Z6910,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2665,(R Z4107 u117 117)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5371 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1605 u127 127),(R (R Z7424 u28 28) u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z3033 57),Z4654⟩,⟨⟨(R u65 Z845 65),Z5656,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R Z7688 u28 28),Z1925,Z1925⟩,Z3454,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨Z1108,(R Z6751 u68 68),Z1108,Z1108⟩,(R u109 Z2336 109),Z3775,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),(R (R Z6804 u52 52) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2485 108),Z3835⟩,⟨⟨(R u71 Z325 71),Z5261,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R (R Z7192 u28 28) u80 80),Z1393,Z1393⟩,(R u62 (R u56 Z2786 56) 62),(R Z4218 u107 107)⟩,⟨⟨Z654,Z5437,Z654,Z654⟩,⟨(R u1 Z1674 1),(R (R Z7481 u52 52) u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z3181 62),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5739 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R Z7751 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3566,Z4935⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5115 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,(R Z6832 u68 68),Z1182,Z1182⟩,(R Z2581 u52 52),Z3878⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1495 u125 125),(R (R Z7249 u28 28) u98 98),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2876 u120 120) u127 127),Z4342⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,(R (R Z7544 u52 52) u98 98),Z1790,Z1790⟩,Z3328,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5852 u63 63) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z7848 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3619,Z4967⟩⟩,⟨⟨⟨Z163,(R Z5181 u84 84),Z163,Z163⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6863 u68 68),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2644,(R Z4007 u76 76)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z5341 u90 90),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1580,(R Z7322 u28 28),Z1580,Z1580⟩,(R u121 Z2955 121),Z4490⟩,⟨⟨Z777,(R Z5594 u117 117),Z777,Z777⟩,⟨Z1850,(R Z7594 u28 28),Z1850,Z1850⟩,Z3385,(R Z4852 u76 76)⟩,⟨⟨Z1088,(R Z6619 u98 98),Z1088,Z1088⟩,(R Z2080 u120 120),Z3675,Z5036⟩⟩,⟨⟨⟨Z289,Z5209,Z289,Z289⟩,⟨Z1355,(R Z6957 u52 52),Z1355,Z1355⟩,Z2706,(R Z4130 u84 84)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7436 u80 80) u98 98),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z3059 121),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5662 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1935,(R (R Z7695 u28 28) u52 52),Z1935,Z1935⟩,Z3470,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z1114,(R Z6759 u68 68),Z1114,Z1114⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3783,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5091 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),(R Z6811 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2507,Z3860⟩,⟨⟨(R u71 Z329 71),(R (R Z5267 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7207 u98 98),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u62 Z2792 62),(R Z4259 u90 90)⟩,⟨⟨(R Z676 u30 30),Z5457,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1704 65),(R Z7499 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z3201 126),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩,⟨⟨Z938,(R Z5748 u117 117),Z938,Z938⟩,⟨(R u7 Z1993 7),(R (R Z7768 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3572,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5125 u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1193,(R (R Z6839 u28 28) u68 68),Z1193,Z1193⟩,Z2599,Z3927⟩,⟨⟨(R u71 Z363 71),(R (R Z5318 u90 90) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1530 126),(R Z7256 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z4385 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z5531 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),Z7560,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3351,(R Z4820 u76 76)⟩,⟨⟨Z1032,(R (R Z5868 u63 63) u127 127),Z1032,Z1032⟩,(R u56 Z2038 56),Z3635,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),(R Z6869 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2649,(R Z4026 u76 76)⟩,⟨⟨Z499,(R (R (R Z5351 u63 63) u90 90) u127 127),Z499,Z499⟩,⟨Z1585,(R Z7390 u52 52),Z1585,Z1585⟩,(R u62 (R u57 Z2966 57) 62),(R Z4539 u117 117)⟩,⟨⟨Z783,(R (R (R Z5624 u63 63) u107 107) u127 127),Z783,Z783⟩,⟨Z1871,(R Z7609 u98 98),Z1871,Z1871⟩,Z3422,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R Z1097 u30 30),(R Z6719 u68 68),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2204,Z3696,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z294,(R (R Z5221 u63 63) u127 127),Z294,Z294⟩,⟨Z1368,(R Z6980 u52 52),Z1368,Z1368⟩,(R (R Z2717 u84 84) u120 120),(R Z4142 u84 84)⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1639,(R (R Z7446 u28 28) u80 80),Z1639,Z1639⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z868,Z5691,Z868,Z868⟩,⟨Z1948,(R Z7709 u98 98),Z1948,Z1948⟩,Z3505,(R Z4910 u84 84)⟩,⟨⟨Z1119,(R (R Z6771 u68 68) u98 98),Z1119,Z1119⟩,Z2401,Z3789,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),(R (R Z6819 u28 28) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2518 57),Z3864⟩,⟨⟨(R u71 Z333 71),(R Z5294 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z7219 u98 98),Z1461,Z1461⟩,(R (R Z2821 u117 117) u120 120),(R Z4306 u90 90)⟩,⟨⟨(R u74 Z684 74),(R Z5475 u107 107),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R Z1734 u42 42),Z7521,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u126 Z3302 126),(R Z4777 u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z7801 u52 52) u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3608,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5144 u84 84) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1201 56),(R (R Z6845 u28 28) u68 68),(R u56 Z1201 56),(R u56 Z1201 56)⟩,(R (R Z2611 u98 98) u122 122),(R Z3983 u76 76)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1542 126),(R (R Z7270 u52 52) u98 98),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2939 57),Z4422⟩,⟨⟨(R u71 Z749 71),(R (R Z5541 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z7578 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3359,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩,⟨⟨Z1054,(R Z6395 u52 52),Z1054,Z1054⟩,(R u56 Z2050 56),Z3651,Z4991⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5195 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z6881 u52 52) u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2661,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z519,(R (R (R Z5362 u63 63) u90 90) u127 127),Z519,Z519⟩,⟨(R Z1601 u127 127),(R (R Z7413 u28 28) u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u57 Z3020 57),(R Z4598 u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z5642 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u109 Z1902 109),(R Z7641 u52 52),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3437,(R Z4884 u76 76)⟩,⟨⟨(R Z1102 u30 30),(R Z6726 u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u108 (R u106 Z2279 106) 108),Z3759,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5233,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,(R Z6994 u28 28),Z1379,Z1379⟩,Z2743,(R Z4182 u84 84)⟩,⟨⟨Z631,(R (R Z5413 u90 90) u117 117),Z631,Z631⟩,⟨(R Z1655 u80 80),(R (R Z7452 u28 28) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u108 Z3107 108),(R Z4740 u76 76)⟩,⟨⟨Z879,(R (R Z5701 u63 63) u127 127),Z879,Z879⟩,⟨Z1966,(R Z7736 u28 28),Z1966,Z1966⟩,Z3528,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z1125,(R (R Z6786 u68 68) u80 80),Z1125,Z1125⟩,(R (R Z2452 u107 107) u127 127),Z3806,(R (R Z5075 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20168 ok20168)
