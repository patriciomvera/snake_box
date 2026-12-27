import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754095341912116) (lf 90117) (lf 90117)) (node (lf 15503515811) (lf 14227783764) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 138001997692998) (lf 58829979623499) (lf 58829979623499)) (lf 1153058410180837560)) (node (node (lf 112160656171140) (lf 837769593363054646) (lf 112160656171140) (lf 112160656171140)) (node (lf 1369129474381414416) (lf 126458870415456) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48384216432660) (lf 1071957876451164182) (lf 48384216432660) (lf 48384216432660)) (lf 3195173)) (node (node (lf 84023517546408279781031942) (lf 1080973874214862906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 1130494775867523092) (lf 1515703) (lf 1515703)) (node (lf 140752589652128) (lf 8781532989073698357310) (lf 140752589652128) (lf 140752589652128)) (lf 136347495612423)) (node (node (lf 2214846491) (lf 116561655185492) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1130534359360454692) (lf 5033746499) (lf 5033746499)) (lf 1648379043718676558) (lf 9150666010240467468316))) (node (node (node (lf 1335443) (lf 13423247412) (lf 1335443) (lf 1335443)) (node (lf 101166882275492) (lf 1080980466318524500) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 138004682096744) (lf 42336231399437) (lf 42336231399437)) (lf 17248952513)) (node (node (lf 3288473609) (lf 7822338321638029361206) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 131956831289446) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 828755801064947750) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 14563844233) (lf 9150593969139103825978) (lf 14563844233) (lf 14563844233)) (node (lf 34088820293674) (lf 1103478675795738646) (lf 34088820293674) (lf 34088820293674)) (node (lf 57731139264549) (lf 1071975465952723032) (lf 57731139264549) (lf 57731139264549)) (lf 9150395794262824747036)) (node (node (lf 10625756950164884652048) (lf 123158724952160) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953868503918561476612) (lf 138001058709546) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175186096) (lf 837764094731173932))) (node (node (node (lf 10000343173) (lf 1008905279020646452) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1035953265466703958) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 5534689831825006821388) (lf 5302214727) (lf 5302214727)) (lf 3227913)) (node (node (lf 14161207443) (lf 1080963973643943990) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1130496974085505032) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454554312) (lf 972878685991010346) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 8265060184905422045248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 1130500273828397082) (lf 12953559197) (lf 12953559197)) (lf 65428391780391) (lf 109961632464924)) (node (node (lf 15235063971) (lf 16107765872) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1130514568956166192) (lf 125908377182341) (lf 125908377182341)) (lf 2056419) (lf 954857686116761644))) (node (node (node (lf 145136608681990) (lf 123157382692916) (lf 145136608681990) (lf 145136608681990)) (node (lf 1450155) (lf 15033172058) (lf 1450155) (lf 1450155)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 117108525670547) (lf 1080963973644107830) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 1130485979237498892) (lf 105015777091735) (lf 105015777091735)) (node (lf 105784551419033653416149022) (lf 1071965575314260038) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309935)) (node (node (lf 17594132414484) (lf 1035933474525855808) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584096) (lf 138001058627616) (lf 4362584096) (lf 4362584096)) (lf 66527500755045) (lf 85769021210652)) (node (node (lf 12148121765) (lf 9150611993433217990732) (lf 12148121765) (lf 12148121765)) (node (lf 126457260597442) (lf 16443179112) (lf 126457260597442) (lf 126457260597442)) (lf 7986798647) (lf 125355869110316)))) (node (node (node (node (lf 155655) (lf 8412553066105004310580) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 14227816532) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 138002266128458) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056381)) (node (node (lf 139275) (lf 900825490804703286) (lf 139275) (lf 139275)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 855768597904474138) (lf 121510330671253) (lf 121510330671253)) (lf 3227943)) (node (node (lf 10134659209) (lf 9150503897146556252218) (lf 10134659209) (lf 10134659209)) (node (lf 12953526453) (lf 138001058529300) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 909831583702794302) (lf 6913040483) (lf 6913040483)) (lf 737291)) (node (node (lf 2080595991) (lf 123158724870230) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 134702523793446) (lf 14161584323) (lf 14161584323)) (lf 1974385) (lf 810742496698466348))) (node (node (node (lf 1089541) (lf 9150503893848021368884) (lf 1089541) (lf 1089541)) (node (lf 101166882259080) (lf 131955623329876) (lf 101166882259080) (lf 101166882259080)) (node (lf 43985633050636) (lf 6493884492663606050824) (lf 43985633050636) (lf 43985633050636)) (lf 3187075)) (node (node (lf 5436219409) (lf 112162400469046) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 16643981418) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 891813892429758502) (lf 66526963769429) (lf 66526963769429)) (lf 3227973)) (node (node (lf 14564139169) (lf 8855473085556978401338) (lf 14564139169) (lf 14564139169)) (node (lf 102816351084699) (lf 1130512368188047382) (lf 102816351084699) (lf 102816351084699)) (lf 55531914428452) (lf 819740899860201500)) (node (node (lf 123708011454621) (lf 1035953272043389028) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 1130514568553513002) (lf 125907571876035) (lf 125907571876035)) (lf 974931) (lf 954873083708735532))) (node (node (node (lf 13221601413) (lf 1116991671688151092) (lf 13221601413) (lf 13221601413)) (node (lf 24741830492172) (lf 15301640278) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731143) (lf 6124985642184786214924) (lf 7449731143) (lf 7449731143)) (lf 3178765)) (node (node (lf 1220629) (lf 8412724203990356328502) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 138001058430984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 50033349713947) (lf 7305766430581369323562) (lf 50033349713947) (lf 50033349713947)) (lf 3178841)) (node (node (lf 102814874558611) (lf 9150539929242110165056) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (lf 127008828350631) (lf 1080973872201596956)) (node (node (lf 55528894275619) (lf 8855392030659290234956) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 138000521216048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1859763) (lf 1026915279752052780))) (node (node (node (lf 221195) (lf 125356405981236) (lf 221195) (lf 221195)) (node (lf 1400999) (lf 126450951569498) (lf 1400999) (lf 1400999)) (node (lf 6107586579) (lf 972878683977744396) (lf 6107586579) (lf 6107586579)) (lf 3277079)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 1130496974353940492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 118759604551760) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 88521223397525) (lf 131954281152576) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 137999447359520) (lf 106115691389089) (lf 106115691389089)) (lf 61030076801067) (lf 85769021243420)) (node (node (lf 15369412773) (lf 9150621000632472748108) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 1130514569895690302) (lf 110514274869385) (lf 110514274869385)) (lf 16577781943) (lf 1116987273641803820)))) (node (node (node (node (lf 548875) (lf 105565196386356) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 9150593983432754987092) (lf 12416589991) (lf 12416589991)) (node (lf 13691871426) (lf 16442523728) (lf 13691871426) (lf 13691871426)) (lf 2007261)) (node (node (lf 647179) (lf 954873084379824182) (lf 647179) (lf 647179)) (node (lf 16174686381) (lf 1117018059967381604) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 1071957877122252832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162411)) (node (node (lf 12416458903) (lf 1026922976333447226) (lf 12416458903) (lf 12416458903)) (node (lf 1581241) (lf 137998642053140) (lf 1581241) (lf 1581241)) (node (lf 7181459523) (lf 104460584615998) (lf 7181459523) (lf 7181459523)) (lf 15435874315)) (node (node (lf 6375596055) (lf 131954818023510) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 1130514568285077542) (lf 15235342531) (lf 15235342531)) (lf 62129454063665) (lf 7822239236948668891180))) (node (node (node (lf 4630585349) (lf 8265096207105371308084) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 126450683035734) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 112713499443340) (lf 720650712538939400) (lf 112713499443340) (lf 112713499443340)) (lf 3252619)) (node (node (lf 5570207763) (lf 8486457137089800208438) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 1130485978969063432) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930389) (lf 101166210596902) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 972878685320429716) (lf 131953878499386) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224218816401005428890) (lf 134700241502230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 134155788370084) (lf 9150404801462079504412)) (node (node (lf 2617548835) (lf 15302459492) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 138000118562858) (lf 117111747322053) (lf 117111747322053)) (lf 679987) (lf 1035937877001551916))) (node (node (node (lf 73735) (lf 98963160776756) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 131948912394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 7010429357724455305228) (lf 53331750395921) (lf 53331750395921)) (lf 3293453)) (node (node (lf 46732801187861) (lf 9150593966940080570422) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680295) (lf 137997836746760) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101305045) (lf 1071950177185284138) (lf 15101305045) (lf 15101305045)) (lf 3162463)) (node (node (lf 102265051635858) (lf 12885606464) (lf 102265051635858) (lf 102265051635858)) (node (lf 1432179320012849182) (lf 134700510019610) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 135805189808295) (lf 8265096193911231774748)) (node (node (lf 10773132750418740527108) (lf 1080976068271849548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 1130534360165761072) (lf 56630687883331) (lf 56630687883331)) (lf 2007269) (lf 1116987273641672748))) (node (node (node (lf 42334217805837) (lf 1116991671688314932) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958055) (lf 16107044954) (lf 1958055) (lf 1958055)) (node (lf 116562394103954) (lf 855760900383555596) (lf 116562394103954) (lf 116562394103954)) (lf 3244315)) (node (node (lf 99516339626117) (lf 105565599039546) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 1130514566540247052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 1071975470918910040) (lf 53332287299617) (lf 53332287299617)) (lf 105560230330375)) (node (node (lf 88521223348365) (lf 1035940077903855692) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545776) (lf 1130534359092019232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 60480320978986) (lf 123155772080156)) (node (node (lf 125906229436549) (lf 9150666036628746534988) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514207752328) (lf 138001460822078) (lf 110514207752328) (lf 110514207752328)) (lf 66528373178456) (lf 136350985551916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930678283665460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 9150611997831264501844) (lf 11879620745) (lf 11879620745)) (node (lf 1663170) (lf 1130534362850115672) (lf 1663170) (lf 1663170)) (lf 17249018097)) (node (node (lf 2214731789) (lf 1035937877672640566) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 136354743648356) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7305766427282834440228) (lf 48934106488855) (lf 48934106488855)) (lf 3178801)) (node (node (lf 14564139159) (lf 1008908577555562554) (lf 14564139159) (lf 14564139159)) (node (lf 1531963) (lf 1130491477466808342) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 104460584730686) (lf 15504007363) (lf 15504007363)) (lf 94568469331996)) (node (node (lf 35736342732817) (lf 126457259802714) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 137999850127398) (lf 1613893) (lf 1613893)) (lf 62129386946608) (lf 8855256905078282829868))) (node (node (node (lf 2483200005) (lf 8855392017465150701620) (lf 2483200005) (lf 2483200005)) (node (lf 102266125508770) (lf 1026943867054456918) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (lf 3326211)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (node (lf 3557179428) (lf 1103472077786349576) (lf 3557179428) (lf 3557179428)) (node (lf 16711885013) (lf 855775195645329446) (lf 16711885013) (lf 16711885013)) (lf 3342663)) (node (node (lf 1269787) (lf 1035937878343729216) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1130491477735243802) (lf 12685107373) (lf 12685107373)) (lf 61029942616135) (lf 9150422815860589019164)) (node (node (lf 6644097059) (lf 15436677222) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 134702523875376) (lf 125907571875973) (lf 125907571875973)) (lf 2056439) (lf 9150503889449974857772))) (node (node (node (lf 1188959098322862084) (lf 8486511179185817124916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 16107044950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 666609716033650700) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3244303)) (node (node (lf 10537312403) (lf 9150611981338590085174) (lf 10537312403) (lf 10537312403)) (node (lf 531458844581576742) (lf 134699302060040) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832803997) (lf 104465953439806) (lf 14832803997) (lf 14832803997)) (lf 3211625)) (node (node (lf 18143888236557) (lf 123158187999296) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583414) (lf 1130494776672829472) (lf 105565935583414) (lf 105565935583414)) (lf 1108012517094375590) (lf 85767947468828)) (node (node (lf 15369281699) (lf 8412724216084984234060) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 16443179088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 9150593961442522431532))) (node (node (node (lf 112710479093893) (lf 136351522422836) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605713) (lf 8855464099248444571744) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 855765299369590804) (lf 48933972254741) (lf 48933972254741)) (lf 3211553)) (node (node (lf 7822230220957683957892) (lf 109963645763642) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 1130534357749841932) (lf 12416639157) (lf 12416639157)) (node (lf 53332220182560) (lf 7305793463174249873470) (lf 53332220182560) (lf 53332220182560)) (lf 1080980466318344199)) (node (node (lf 8117414157133615939732) (lf 116561655021652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602263833815416992) (lf 1130507971080994852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129856929895) (lf 8855473069064303984668)) (node (node (lf 1324114368157466630) (lf 1035944469373567060) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 1130534361507938372) (lf 1663051) (lf 1663051)) (lf 1153058410315284696) (lf 819754094268170292))))) (node (node (node (node (node (lf 155653) (lf 8855256909476329340980) (lf 155653) (lf 155653)) (node (lf 1499303) (lf 1008922871206723668) (lf 1499303) (lf 1499303)) (node (lf 58829174300739) (lf 1130534361642156102) (lf 58829174300739) (lf 58829174300739)) (lf 2056379)) (node (node (lf 112161729912964) (lf 8855274924974350483510) (lf 112161729912964) (lf 112161729912964)) (node (lf 1369155862660481040) (lf 15033253984) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 119311307530437) (lf 828753601236353050) (lf 119311307530437) (lf 119311307530437)) (lf 3227941)) (node (node (lf 12282159251) (lf 1117002671233892410) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1130496974890811412) (lf 16711622839) (lf 16711622839)) (node (lf 140752589619360) (lf 7453376422963449479230) (lf 140752589619360) (lf 140752589619360)) (lf 136347495612427)) (node (node (lf 2214846487) (lf 1080980472224153684) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1130496976098770982) (lf 6644392003) (lf 6644392003)) (lf 1648378493627318350) (lf 131951865233436))) (node (node (node (lf 1597587) (lf 7822338320538517733428) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 1117009263874359380) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (lf 17248821441)) (node (node (lf 5435957257) (lf 8265060179407863906358) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 136354877866086) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 828759099599880230) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 14564139157) (lf 123157785346106) (lf 14564139157) (lf 14564139157)) (node (lf 34088820293658) (lf 1130500273559961622) (lf 34088820293658) (lf 34088820293658)) (lf 57731139018789) (lf 98966515908636)) (node (node (lf 10625756967207516225552) (lf 1080987069293920352) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 11953940561512599404548) (lf 1130507971483648042) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140753663541424) (lf 9150422824656682041388))) (node (node (node (lf 13221568645) (lf 1026919677798563892) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 125351439925334) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 5682263784414951669772) (lf 6375989323) (lf 6375989323)) (lf 3260681)) (node (node (lf 12013756563) (lf 1116992771199778870) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 1103478674856214536) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909905995) (lf 101166479032362) (lf 52232909905995) (lf 52232909905995)) (lf 3260753)) (node (node (lf 85232590831888008332066826) (lf 9150503900445091135552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058221) (lf 138001058578458) (lf 12685058221) (lf 12685058221)) (lf 61029808136231) (lf 1008916278163537948)) (node (node (lf 8338730055520019054755) (lf 16644636792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 134701986218032) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056403) (lf 8855392013067104190508))) (node (node (node (lf 1122437) (lf 8486529193584326639668) (lf 1122437) (lf 1122437)) (node (lf 1450151) (lf 1035953265466703962) (lf 1450151) (lf 1450151)) (node (lf 6107603027) (lf 738667311682322444) (lf 6107603027) (lf 6107603027)) (lf 3227925)) (node (node (lf 117110136283283) (lf 12214681654) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 1130491476795719692) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756454942) (lf 111063023091786) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342703)) (node (node (lf 17594132414476) (lf 126456722931776) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738289045536) (lf 1130507970812559392) (lf 35738289045536) (lf 35738289045536)) (lf 66528037642343) (lf 1080949679992782876)) (node (node (lf 11611185285) (lf 125358016593996) (lf 11611185285) (lf 11611185285)) (node (lf 15436677319) (lf 134706147819630) (lf 15436677319) (lf 15436677319)) (lf 7986667575) (lf 8855473077860397006892)))) (node (node (node (node (lf 286727) (lf 837768493851426868) (lf 286727) (lf 286727)) (node (lf 11879637157) (lf 8486511196778003169364) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 1130534361910591562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105589)) (node (node (lf 139271) (lf 8412580088802280210486) (lf 139271) (lf 139271)) (node (lf 1581233) (lf 1035953265735155812) (lf 1581233) (lf 1581233)) (node (lf 9003002018649834406084) (lf 1071941381092261914) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260711)) (node (node (lf 12416376981) (lf 8855392020763685584954) (lf 12416376981) (lf 12416376981)) (node (lf 1515701) (lf 1130507970007253012) (lf 1515701) (lf 1515701)) (node (lf 7181475939) (lf 909831584642318398) (lf 7181475939) (lf 7181475939)) (lf 15033171975)) (node (node (lf 4228112411) (lf 125357748158550) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 138001058676774) (lf 15235326147) (lf 15235326147)) (lf 62129856913489) (lf 9150395803058917769260))) (node (node (node (lf 872488965) (lf 112162266251316) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 828739306377019400) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 1204243) (lf 954863182332723254) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 136355548954736) (lf 12282388643) (lf 12282388643)) (node (lf 1549291054346977364) (lf 909828290939273254) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3260741)) (node (node (lf 14564139145) (lf 126456320278586) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029098) (lf 1130514567211335702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57181383196708) (lf 8412535038512355262492)) (node (node (lf 15101075617) (lf 125357748207716) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 134701583564842) (lf 117111747289283) (lf 117111747289283)) (lf 974899) (lf 109962706206764))) (node (node (node (lf 11074183301) (lf 12080300084) (lf 11074183301) (lf 11074183301)) (node (lf 26391299260428) (lf 126450951569494) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (lf 3195149)) (node (node (lf 29139004465171) (lf 8486511180285328752694) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 1130507969201946632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51683154083914) (lf 855777393997496362) (lf 51683154083914) (lf 51683154083914)) (lf 3211609)) (node (node (lf 102265051635858) (lf 116561118134336) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (lf 135805726941383) (lf 13423050780)) (node (node (lf 29140078338053) (lf 116561923440716) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 134701986414640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1728691) (lf 1116987273641639980))) (node (node (node (lf 352267) (lf 8855473082258443518004) (lf 352267) (lf 352267)) (node (lf 1564843) (lf 15435874394) (lf 1564843) (lf 1564843)) (node (lf 102157552558725185994768402) (lf 101164465766412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3293463)) (node (node (lf 12147925125) (lf 900825491073138746) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1130500272888872972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 130854232637520) (lf 53332690018385) (lf 53332690018385)) (lf 11543085063)) (node (node (lf 88521223397517) (lf 136352327729216) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 137999447474208) (lf 106115691323553) (lf 106115691323553)) (lf 61030076604459) (lf 8412724189696705167388)) (node (node (lf 15369281669) (lf 126457528238156) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 138001460625470) (lf 119310502125705) (lf 119310502125705)) (lf 136356019617974) (lf 11543593004)))) (node (node (node (node (lf 286739) (lf 954873084245606452) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 123159530176596) (lf 11879637129) (lf 11879637129)) (node (lf 13691871426) (lf 16845176912) (lf 13691871426) (lf 13691871426)) (lf 2007229)) (node (node (lf 647199) (lf 109963377295414) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 15301689444) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 828753601907441700) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195179)) (node (node (lf 14563942551) (lf 1080966172667199546) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 137998642167828) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1071961172301447230) (lf 15504023779) (lf 15504023779)) (lf 131948912394247)) (node (node (lf 6375858207) (lf 136352864600150) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 134701315129382) (lf 14161633475) (lf 14161633475)) (lf 62129789796432) (lf 8264961094718503436332))) (node (node (node (lf 1409392645) (lf 8412670159695316156468) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 131948912263254) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960038027404) (lf 6493992579054663139336) (lf 120960038027404) (lf 120960038027404)) (lf 3260675)) (node (node (lf 1812127763) (lf 954863183674900534) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1130488177992351752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272277) (lf 101166210678822) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 972878684649324680) (lf 136351925076026) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227823600260169882) (lf 137998776385558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1099004218327990436) (lf 100066027552796)) (node (node (lf 2885984291) (lf 126457259835494) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 134701583761450) (lf 125907840344261) (lf 125907840344261)) (lf 64877763379250) (lf 1080973873275338796))) (node (node (node (lf 188423) (lf 1116991671688183860) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 136347495776342) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418129) (lf 7231790286609372577804) (lf 62127843418129) (lf 62127843418129)) (lf 3326221)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (node (lf 30239992635415) (lf 1130522262853320712) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305037) (lf 1071950177185366058) (lf 15101305037) (lf 15101305037)) (lf 3277151)) (node (node (lf 12483518610) (lf 1008911876090445888) (lf 12483518610) (lf 12483518610)) (node (lf 106115691405495) (lf 137999044902938) (lf 106115691405495) (lf 106115691405495)) (lf 1108016365720846534) (lf 8855392004271011168284)) (node (node (lf 10773348923200854310916) (lf 13690912844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664488512300269574) (lf 138001461477438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2007253) (lf 11543461932))) (node (node (node (lf 80999653353768227677749252) (lf 12080463924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958079) (lf 16643981402) (lf 1958079) (lf 1958079)) (node (lf 1744981) (lf 855760901323079692) (lf 1744981) (lf 1744981)) (lf 3277083)) (node (node (lf 117108525670533) (lf 918844287629230138) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 137998105182220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332622901328) (lf 12348883038) (lf 53332622901328) (lf 53332622901328)) (lf 123158724870151)) (node (node (lf 103914654638221) (lf 112163608674380) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 1130496975964553252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 60480320782378) (lf 8486529180390187106332)) (node (node (lf 8412526040113556504708) (lf 131955086458956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 1130534361105285182) (lf 972888033719779464) (lf 972888033719779464)) (lf 8121139304) (lf 900819993112264756)))) (node (node (node (node (lf 1204357) (lf 1035937877538422836) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 125358553464916) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 16845176926) (lf 1679437) (lf 1679437)) (lf 17249018081)) (node (node (lf 3288473613) (lf 1080973873946427446) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1080990361923174502) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 855774096133701668) (lf 47834326425623) (lf 47834326425623)) (lf 3211569)) (node (node (lf 10805747849) (lf 102261695660090) (lf 10805747849) (lf 10805747849)) (node (lf 34638576115739) (lf 1130493676490096662) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 1071961172301561918) (lf 15504007331) (lf 15504007331)) (lf 7527082315773431414812)) (node (node (lf 53330676293661) (lf 1638490) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 137999850209318) (lf 55531042021443) (lf 55531042021443)) (lf 141303419363505) (lf 9150404810258172526636))) (node (node (node (lf 4630683653) (lf 9150539922645040398388) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 123152416637014) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 855758702299824136) (lf 5436465223) (lf 5436465223)) (lf 3350935)) (node (node (lf 14161191059) (lf 1008906378532274230) (lf 14161191059) (lf 14161191059)) (node (lf 3557179412) (lf 1130493675550572552) (lf 3557179412) (lf 3557179412)) (node (lf 15101272265) (lf 8781505954281794551846) (lf 15101272265) (lf 15101272265)) (lf 3162443)) (node (node (lf 50031738724379) (lf 1080973874617516096) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 1130493676758532122) (lf 12685107357) (lf 12685107357)) (lf 61029942616103) (lf 9150449837458353291292)) (node (node (lf 11208532131) (lf 131954818023530) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 138001058758704) (lf 125908377247941) (lf 125908377247941)) (lf 2023651) (lf 112161729380396))) (node (node (node (lf 1188959098322862084) (lf 1008905279691817012) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 846773498580123788) (lf 16643981398) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396716473473078771728) (lf 7969660049559096819724) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3260687)) (node (node (lf 12147925139) (lf 125356540198966) (lf 12147925139) (lf 12147925139)) (node (lf 531458844581576726) (lf 1130534357481406472) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832738461) (lf 1071961177267748926) (lf 14832738461) (lf 14832738461)) (lf 3162479)) (node (node (lf 15944730714125) (lf 1026926275271098432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1130496975696117792) (lf 1581121) (lf 1581121)) (lf 1108016365720617126) (lf 1008892084881113116)) (node (node (lf 99517413499043) (lf 123158993305676) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520195) (lf 16845832272) (lf 127007083520195) (lf 127007083520195)) (lf 8121147479) (lf 123156845821996))) (node (node (node (lf 112711552835717) (lf 7084387493895012302902) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446957) (lf 9150612004428334268512) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 909808493958610964) (lf 48384216547396) (lf 48384216547396)) (lf 3244321)) (node (node (lf 1237015) (lf 1008916280176803898) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1130485979774369812) (lf 12953526455) (lf 12953526455)) (node (lf 141302345441441) (lf 882809985938522174) (lf 141302345441441) (lf 141302345441441)) (lf 1080980466318344203)) (node (node (lf 8117414157133615939724) (lf 1008922878186094676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 1130514568150859812) (lf 1597507) (lf 1597507)) (lf 62129856929871) (lf 126454307012636)) (node (node (lf 1324114369164140550) (lf 116555346788436) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 50033081294923) (lf 1130514570432561222) (lf 50033081294923) (lf 50033081294923)) (lf 1153058410315284664) (lf 8264961099116549947444))))) (node (node (node (node (node (lf 286725) (lf 9150404814656219037748) (lf 286725) (lf 286725)) (node (lf 1892519) (lf 116555346821204) (lf 1892519) (lf 1892519)) (node (lf 58829979639883) (lf 138002265931850) (lf 58829979639883) (lf 58829979639883)) (lf 2105595)) (node (node (lf 112161730035853) (lf 9150422830154240180278) (lf 112161730035853) (lf 112161730035853)) (node (lf 1369155863667154960) (lf 9150666047623862812768) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 117112149942421) (lf 765696605356900378) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 12215050386) (lf 13423296570) (lf 12215050386) (lf 12215050386)) (node (lf 16711622839) (lf 1103478675661520916) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214430691488) (lf 891817186132803646) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 704523)) (node (node (lf 4228128799) (lf 1117009269243183188) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1103478676869480486) (lf 13356277955) (lf 13356277955)) (lf 16175194343) (lf 136349911810076))) (node (node (node (lf 1597603) (lf 918833285802065972) (lf 1597603) (lf 1597603)) (node (lf 101166211170440) (lf 14227947604) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099844) (lf 6051162634893771505672) (lf 43985633099844) (lf 43985633099844)) (lf 1157561459784024256)) (node (node (lf 3288604689) (lf 8412634131997808754742) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1117024657037197418) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 855785095410728998) (lf 66526426882133) (lf 66526426882133)) (lf 3178821)) (node (node (lf 12416458889) (lf 9150611983537613340730) (lf 12416458889) (lf 12416458889)) (node (lf 32438948806682) (lf 138001058545686) (lf 32438948806682) (lf 32438948806682)) (lf 57181383442500) (lf 900819991501651996)) (node (node (lf 12953329821) (lf 1117015866312949856) (lf 12953329821) (lf 12953329821)) (node (lf 112713432342723) (lf 1130511270018580522) (lf 112713432342723) (lf 112713432342723)) (lf 17181843632) (lf 9150449846254446313516))) (node (node (node (lf 10000375941) (lf 98963160743988) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309604) (lf 1080989262411497558) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 5903624713299868942348) (lf 7449731147) (lf 7449731147)) (lf 3293449)) (node (node (lf 14161240211) (lf 12214517814) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1130500272620437512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909905947) (lf 1071957877793341482) (lf 52232909905947) (lf 52232909905947)) (lf 3342673)) (node (node (lf 85232590957989897477251082) (lf 112163071557696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058205) (lf 1130507970409906202) (lf 12685058205) (lf 12685058205)) (lf 131407143526599) (lf 1026930676673052700)) (node (node (lf 1351717) (lf 954875276960628812) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 138000521101360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056371) (lf 9150539918246993887276))) (node (node (node (lf 1646729) (lf 8855464075059188760628) (lf 1646729) (lf 1646729)) (node (lf 1564849) (lf 1117018059967332442) (lf 1564849) (lf 1564849)) (node (lf 6107619411) (lf 828753600296828940) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 10537312389) (lf 9150666024534118629430) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 1130493675819008012) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393488019486) (lf 972888582535184458) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3252619)) (node (node (lf 15944663597068) (lf 1080969471202246720) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 1130514567882424352) (lf 4362469408) (lf 4362469408)) (lf 66528037642341) (lf 1116978477548617756)) (node (node (lf 15369347237) (lf 1035940071595622476) (lf 15369347237) (lf 15369347237)) (node (lf 15436669122) (lf 138004682702958) (lf 15436669122) (lf 15436669122)) (lf 16712130791) (lf 9150620983040286703660)))) (node (node (node (node (lf 155659) (lf 9150422829054728552500) (lf 155659) (lf 155659)) (node (lf 12416508069) (lf 1008922871877861460) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 134704670638160) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2105565)) (node (node (lf 253969) (lf 9150449851752004452406) (lf 253969) (lf 253969)) (node (lf 1974449) (lf 9150621013826612281444) (lf 1974449) (lf 1974449)) (node (lf 9003002018649834406036) (lf 828753601639006240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309863)) (node (node (lf 14563860629) (lf 9150539925943575281722) (lf 14563860629) (lf 14563860629)) (node (lf 16711622837) (lf 1130514567077117972) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 909831585313407038) (lf 6778806339) (lf 6778806339)) (lf 15301640199)) (node (node (lf 6375596059) (lf 126457259802710) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1130507971215212582) (lf 13624729795) (lf 13624729795)) (lf 62129856913457) (lf 98967589650476))) (node (node (node (lf 1409359877) (lf 954862082821095476) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 123151745499222) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960038027460) (lf 8781280757807751200776) (lf 120960038027460) (lf 120960038027460)) (lf 3219847)) (node (node (lf 1543675923) (lf 8265096208204882935862) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956297300) (lf 101166210482214) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3342661)) (node (node (lf 828750302433935496) (lf 1080966172667363386) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9224227824150620029082) (lf 134700241387542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 125909316706469) (lf 8486322014807327686684)) (node (node (lf 123158188531868) (lf 1080989268317175908) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907840311491) (lf 138000118448170) (lf 125907840311491) (lf 125907840311491)) (lf 811091) (lf 1008916279237279788))) (node (node (node (lf 13221666949) (lf 1008905279020679220) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1080990361923141718) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 6493920523659648335884) (lf 62128917192783) (lf 62128917192783)) (lf 3244301)) (node (node (lf 46732801122323) (lf 1008906379203444790) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 1130514566271811592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083866) (lf 855777394668585002) (lf 51683154083866) (lf 51683154083866)) (lf 3227993)) (node (node (lf 10470252690) (lf 1026926274868330560) (lf 10470252690) (lf 10470252690)) (node (lf 35738356244511) (lf 137999044706330) (lf 35738356244511) (lf 35738356244511)) (lf 135805726941351) (lf 7822338307344378200092)) (node (node (lf 55528894341157) (lf 1008918473160179788) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 138000521297968) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9224480056518695862450) (lf 11543429164))) (node (node (node (lf 614411) (lf 9150620987438333214772) (lf 614411) (lf 614411)) (node (lf 1958059) (lf 131948912394330) (lf 1958059) (lf 1958059)) (node (lf 14295916739) (lf 1071957875780075532) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 14295408773) (lf 864793389076840506) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 138001058463756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 118759604600920) (lf 53332690018337) (lf 53332690018337)) (lf 954863182198259719)) (node (node (lf 121506840682651) (lf 112163608510540) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115288670369) (lf 134700912672800) (lf 106115288670369) (lf 106115288670369)) (lf 58830516477995) (lf 8486511165991677591580)) (node (node (lf 99517413499013) (lf 1117004865827848268) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 134702925856830) (lf 119310502109321) (lf 119310502109321)) (lf 2039929) (lf 9150666019036560490540)))) (node (node (node (node (lf 548883) (lf 109963243077684) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 8486529211176512684116) (lf 12416508041) (lf 12416508041)) (node (lf 1671371) (lf 138004682096720) (lf 1671371) (lf 1671371)) (lf 1810621)) (node (node (lf 9961593097067841011718) (lf 1008916279908368438) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16174817457) (lf 9150666049822886068324) (lf 16174817457) (lf 16174817457)) (node (lf 52232775721031) (lf 7010510435711887654948) (lf 52232775721031) (lf 52232775721031)) (lf 3244331)) (node (node (lf 12416376969) (lf 1116994970223034426) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 1130534358286712852) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 972881979425620030) (lf 15369789635) (lf 15369789635)) (lf 16643981319)) (node (node (lf 1318945) (lf 1638486) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 137999850012710) (lf 15235375299) (lf 15235375299)) (lf 62129789796400) (lf 8412535047308448284716))) (node (node (node (lf 2483134469) (lf 8486457135990288580660) (lf 2483134469) (lf 2483134469)) (node (lf 12550774955) (lf 136347495645270) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 828753600028393480) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293443)) (node (node (lf 10134659219) (lf 8855392018564662329398) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1103469878763061256) (lf 1482805) (lf 1482805)) (node (lf 136903762026697) (lf 1071957877524906022) (lf 136903762026697) (lf 136903762026697)) (lf 3260743)) (node (node (lf 972878685320429704) (lf 954873085050912832) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559227) (lf 137998776467478) (lf 12953559227) (lf 12953559227)) (lf 134155788124324) (lf 7527109337371195686940)) (node (node (lf 2886000675) (lf 1080990367828803686) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 138000118644778) (lf 125908377215173) (lf 125908377215173)) (lf 2056437) (lf 13423181868))) (node (node (node (lf 319495) (lf 12080332852) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 868438) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292496) (lf 7305577262904345001996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162383)) (node (node (lf 10182836931262867980292) (lf 8486529194683838267446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 134699301978120) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 972878686393663536) (lf 15101304989) (lf 15101304989)) (lf 3318163)) (node (node (lf 1286173) (lf 12885639232) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 1130534358689366042) (lf 12953575607) (lf 12953575607)) (lf 1108016365720846502) (lf 9150539909450900865052)) (node (node (lf 11611185315) (lf 1117004865827717196) (lf 11611185315) (lf 11611185315)) (node (lf 12027736546106338197510) (lf 138001998348358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007221) (lf 8412724198492798189612))) (node (node (node (lf 81000833945388945089052676) (lf 9150666023434607001652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731369638) (lf 8486529217773582450784) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48933972369429) (lf 972854491232206860) (lf 48933972369429) (lf 48933972369429)) (lf 3293467)) (node (node (lf 117110136348821) (lf 954873084648259642) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 137998105296908) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332622901280) (lf 130854232637534) (lf 53332622901280) (lf 53332622901280)) (lf 1008922871206674439)) (node (node (lf 6936696433977169445004) (lf 1117004871196672076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595480224) (lf 1130500274499485732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 58830449360938) (lf 9150611967044938924060)) (node (node (lf 1368103) (lf 136353133035596) (lf 1368103) (lf 1368103)) (node (lf 118760746303624) (lf 138001863278660) (lf 118760746303624) (lf 118760746303624)) (lf 8121139288) (lf 7822239241346715402292)))) (node (node (node (node (lf 1335429) (lf 1080973873812209716) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 1035944469642133588) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 138004682096734) (lf 44535388921925) (lf 44535388921925)) (lf 17249018049)) (node (node (lf 5435957261) (lf 1117002670965456950) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 1117019159479009382) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 8781505953182282924068) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 12416458901) (lf 12482986042) (lf 12416458901) (lf 12416458901)) (node (lf 34638576050203) (lf 1130494776001740822) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 1071961172301643838) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 8412526031313100505116)) (node (node (lf 53330676293649) (lf 1026943873765376096) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 1130534359494672422) (lf 55531042086981) (lf 55531042086981)) (lf 17181843694) (lf 100067101294636))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1080987063388209238) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8781505937789120135176) (lf 6376005711) (lf 6376005711)) (lf 3178761)) (node (node (lf 10403111059) (lf 1026920777310191670) (lf 10403111059) (lf 10403111059)) (node (lf 29140413874196) (lf 1103473177297993736) (lf 29140413874196) (lf 29140413874196)) (node (lf 16711950553) (lf 909828291207708714) (lf 16711950553) (lf 16711950553)) (lf 3195211)) (node (node (lf 50031738740763) (lf 1117002671636545600) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559221) (lf 1130494776270176282) (lf 12953559221) (lf 12953559221)) (lf 57731273252903) (lf 105563585773596)) (node (node (lf 11476967587) (lf 1638506) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1130507971886301232) (lf 117111747289221) (lf 117111747289221)) (lf 2023635) (lf 954857684774584364))) (node (node (node (lf 1188959098322862084) (lf 8855446060660679245876) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 846771849111306380) (lf 1026943867054456922) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078755344) (lf 666609716973174796) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3293455)) (node (node (lf 14295408787) (lf 8855473083357955145782) (lf 14295408787) (lf 14295408787)) (node (lf 531454995955236886) (lf 1103463281961631756) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332690034775) (lf 107764488208452) (lf 53332690034775) (lf 53332690034775)) (lf 3244399)) (node (node (lf 18143888187405) (lf 9150611986836148224064) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1103478676466827296) (lf 35738356162593) (lf 35738356162593)) (lf 9076870067985174806694) (lf 1026906483659030556)) (node (node (lf 125905692565667) (lf 8486529206778466173004) (lf 125905692565667) (lf 125905692565667)) (node (lf 13423403202) (lf 16443179102) (lf 13423403202) (lf 13423403202)) (lf 8121147447) (lf 1026915280154820652))) (node (node (node (lf 112711552966797) (lf 900822192269770806) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672337) (lf 125359358771296) (lf 62125695672337) (lf 62125695672337)) (node (lf 48384216547348) (lf 828753600967917590) (lf 48384216547348) (lf 48384216547348)) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 1026930678686318650) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 1130488178797658132) (lf 12953526455) (lf 12953526455)) (node (lf 140752589652184) (lf 882809986878046270) (lf 140752589652184) (lf 140752589652184)) (lf 126450683002891)) (node (node (lf 8117414155484147122316) (lf 1026937276695609428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 134701180911652) (lf 4765294659) (lf 4765294659)) (lf 13503521126143666995278) (lf 1080949679992946716)) (node (node (lf 10847144912192639614982) (lf 1080980466318360660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 138001997496390) (lf 50032947060803) (lf 50032947060803)) (lf 9445854497302812229816) (lf 8412535051706494795828))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 1117009263874228308) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 138002266046538) (lf 58829979607107) (lf 58829979607107)) (lf 2056413)) (node (node (lf 918828892453707908) (lf 102266795671606) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450157) (lf 131956428636256) (lf 1450157) (lf 1450157)) (node (lf 119311307415701) (lf 101165405290522) (lf 119311307415701) (lf 119311307415701)) (lf 3211559)) (node (node (lf 10805764245) (lf 918836584605384762) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 1130500273425743892) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 891817186803892286) (lf 1859683) (lf 1859683)) (lf 7114276871)) (node (node (lf 6375612447) (lf 14228717652) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1130500274633703462) (lf 13624713411) (lf 13624713411)) (lf 16108085478) (lf 6715425585324827770924))) (node (node (node (lf 106663500726404) (lf 8412634130898297126964) (lf 106663500726404) (lf 106663500726404)) (node (lf 101166882275464) (lf 9150666041026793046100) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336164282380) (lf 6124949611188743929864) (lf 42336164282380) (lf 42336164282380)) (lf 3162371)) (node (node (lf 5436088337) (lf 9150503894947532996662) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 16107044970) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 882806693175001126) (lf 66526963769431) (lf 66526963769431)) (lf 3195205)) (node (node (lf 14563942537) (lf 125356808634426) (lf 14563942537) (lf 14563942537)) (node (lf 105015911276699) (lf 1130507970141470742) (lf 105015911276699) (lf 105015911276699)) (lf 57181383442468) (lf 7822239228152575868956)) (node (node (lf 15100813469) (lf 15034024032) (lf 15100813469) (lf 15100813469)) (node (lf 117111478853827) (lf 1130512369530224682) (lf 117111478853827) (lf 117111478853827)) (lf 974947) (lf 918844286689706028))) (node (node (node (lf 11074117765) (lf 1080962874132316212) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309580) (lf 1117018059967332438) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989319) (lf 6051198665889813790732) (lf 6375989319) (lf 6375989319)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 12214550582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 134702523547656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 7231979454286396899370) (lf 52232909840411) (lf 52232909840411)) (lf 3342675)) (node (node (lf 85232590957989897410068490) (lf 8855392024062220468288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1130511268944838682) (lf 12684992669) (lf 12684992669)) (lf 131407143526567) (lf 1035937875927810076)) (node (node (lf 29140078338083) (lf 8265096220299510841420) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 1103500667773452336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859795) (lf 116559775957036))) (node (node (node (lf 106507) (lf 9150611980239078457396) (lf 106507) (lf 106507)) (node (lf 1958065) (lf 15301640282) (lf 1958065) (lf 1958065)) (node (lf 6107586627) (lf 7453250294686092181516) (lf 6107586627) (lf 6107586627)) (lf 3227927)) (node (node (lf 12147990677) (lf 131953610063926) (lf 12147990677) (lf 12147990677)) (node (lf 105015642742935) (lf 1130494775330652172) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 111063023206474) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3187075)) (node (node (lf 17594132365324) (lf 12885770304) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389105) (lf 134700912476192) (lf 106115691389105) (lf 106115691389105)) (lf 1621357445551800420) (lf 10469687324)) (node (node (lf 12148056197) (lf 8855473095452583051340) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125765) (lf 1130512370872401982) (lf 119310502125765) (lf 119310502125765)) (lf 16712130743) (lf 126455380754476)))) (node (node (node (node (lf 286731) (lf 9150449850652492824628) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 8855446078252865290324) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 16845094992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105533)) (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 126459138850916) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 101165807943712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326247)) (node (node (lf 10805764233) (lf 116560715481146) (lf 10805764233) (lf 10805764233)) (node (lf 16711622837) (lf 134700107169812) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 104459913527358) (lf 7181492323) (lf 7181492323)) (lf 126450951569419)) (node (node (lf 4228112407) (lf 13422641238) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 1130512369261789222) (lf 14161600707) (lf 14161600707)) (lf 62129856716849) (lf 900819992575393836))) (node (node (node (lf 2483101701) (lf 954862083089530932) (lf 2483101701) (lf 2483101701)) (node (lf 10994520700901422022666) (lf 125351037190230) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 990904631520952460) (lf 7305586267904576503816) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227907)) (node (node (lf 1812111379) (lf 8412670160794827784246) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1130484879457419272) (lf 12550824099) (lf 12550824099)) (node (lf 123709622493385) (lf 972878685722574886) (lf 123709622493385) (lf 123709622493385)) (lf 3162439)) (node (node (lf 972865490509791368) (lf 12483117114) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150619963546) (lf 1103500666028621846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 134155788370116) (lf 8855256896282189807644)) (node (node (lf 1335331) (lf 1117018065336205412) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1130522265135022122) (lf 125908377182403) (lf 125908377182403)) (lf 811059) (lf 1026930677746794540))) (node (node (node (lf 13221798021) (lf 1026919677798596660) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 15435874390) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 828743704692031500) (lf 62128917192781) (lf 62128917192781)) (lf 3260685)) (node (node (lf 29139004465157) (lf 8855446061760190873654) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 134699301863432) (lf 1499191) (lf 1499191)) (node (lf 50033282596890) (lf 8781505956480817807402) (lf 50033282596890) (lf 50033282596890)) (lf 3277145)) (node (node (lf 12483526811) (lf 1080969471202082880) (lf 12483526811) (lf 12483526811)) (node (lf 35738356211743) (lf 137999044821018) (lf 35738356211743) (lf 35738356211743)) (lf 131407143297191) (lf 954848888681562140)) (node (node (lf 55528894275589) (lf 1026932871938097228) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1103512762401538096) (lf 1630279) (lf 1630279)) (lf 2040053) (lf 1008900880974168108))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (node (lf 1564839) (lf 868442) (lf 1564839) (lf 1564839)) (node (lf 14295916691) (lf 7305766414088694906892) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 14295670933) (lf 9150449853951027707962) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 1130507969470382092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 118759604682840) (lf 53332689952801) (lf 53332689952801)) (lf 954863182198259723)) (node (node (lf 86322065875085) (lf 1008918480139583564) (lf 86322065875085) (lf 86322065875085)) (node (lf 7121298999747529801888) (lf 137999447556128) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 60480320979018) (lf 9150593952646429409308)) (node (node (lf 125905692565637) (lf 13691076684) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746303684) (lf 138001460740158) (lf 118760746303684) (lf 118760746303684)) (lf 66528440295513) (lf 131952938975276)))) (node (node (node (node (lf 548899) (lf 1008916279774150708) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 8855464092651374805076) (lf 12416589989) (lf 12416589989)) (node (lf 13691871426) (lf 134704670687320) (lf 13691871426) (lf 13691871426)) (lf 1153058959936684220)) (node (node (lf 1140957193) (lf 1026930678417883190) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 972878685588357156) (lf 52232775720983) (lf 52232775720983)) (lf 3309867)) (node (node (lf 14563860617) (lf 12482953274) (lf 14563860617) (lf 14563860617)) (node (lf 2039993) (lf 1130488178931875862) (lf 2039993) (lf 2039993)) (node (lf 15369789603) (lf 8781623061066245931070) (lf 15369789603) (lf 15369789603)) (lf 900814493943431196)) (node (node (lf 35736342749213) (lf 123158724870234) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 134701315244070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129789599792) (lf 819749697295401004))) (node (node (node (lf 4630618117) (lf 954862084163272756) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 737366) (lf 102815948431523) (lf 102815948431523)) (node (lf 120960037978252) (lf 972878683709308936) (lf 120960037978252) (lf 120960037978252)) (lf 3318163)) (node (node (lf 10403094675) (lf 9150539923744552026166) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1130491476527284232) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 7231979452087373643814) (lf 14564368585) (lf 14564368585)) (lf 3293511)) (node (node (lf 972878685320413320) (lf 1008916280579457088) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107381) (lf 1130534358420930582) (lf 12685107381) (lf 12685107381)) (lf 1892455) (lf 837755298638151708)) (node (node (lf 3422871587) (lf 1117019164847833190) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853765) (lf 1130534359763107882) (lf 117111478853765) (lf 117111478853765)) (lf 2007219) (lf 918828887755554860))) (node (node (node (lf 581639) (lf 8412724202890844700724) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 1117024657037197398) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12396716465226540220432) (lf 7453151215494289850380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211535)) (node (node (lf 10182981046450943836164) (lf 8855464076158700388406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161703) (lf 137997836861448) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804045) (lf 972874282441506864) (lf 14832804045) (lf 14832804045)) (lf 3342687)) (node (node (lf 18143888236565) (lf 9150593972437638709312) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325111) (lf 1130493677161185312) (lf 12819325111) (lf 12819325111)) (lf 1071983720075411622) (lf 116558702215196)) (node (node (lf 12148056227) (lf 13690945612) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504854511622) (lf 138002266783818) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2023543) (lf 1008900881645305900))) (node (node (node (lf 81000834017446539126980612) (lf 131953475846196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1026943867457142880) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 828753600833699860) (lf 46734814781461) (lf 46734814781461)) (lf 3178785)) (node (node (lf 117110136283269) (lf 109963645730874) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 137998105378828) (lf 12416639157) (lf 12416639157)) (node (lf 53332622835744) (lf 130854232637544) (lf 53332622835744) (lf 53332622835744)) (lf 1008922871206674443)) (node (node (lf 8117288054694580748428) (lf 13691846732) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933327044768) (lf 138001058660388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1957999) (lf 125354795368476)) (node (node (lf 1324087979878400006) (lf 1008922871206690900) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 118760746287240) (lf 138001863393348) (lf 118760746287240) (lf 118760746287240)) (lf 8121024600) (lf 819754093999734836)))) (node (node (node (node (lf 1597573) (lf 1117002670831239220) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 126458065109076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 134706147213416) (lf 44535388921869) (lf 44535388921869)) (lf 17248952545)) (node (node (lf 2214731785) (lf 13423263798) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 15435907174) (lf 3959873587) (lf 3959873587)) (node (lf 4353827965996922093590) (lf 1071946878650400804) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3309873)) (node (node (lf 14563942549) (lf 8412724206189379584058) (lf 14563942549) (lf 14563942549)) (node (lf 32439015923739) (lf 1130496975025029142) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1071975465952673872) (lf 1876069) (lf 1876069)) (lf 810733701947621404)) (node (node (lf 10625612834976808796176) (lf 1035951073020133472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042021381) (lf 1130500274902138922) (lf 55531042021381) (lf 55531042021381)) (lf 140753663541424) (lf 7527109346167288709164))) (node (node (node (lf 9463472261) (lf 98962087002164) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 15033172054) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1071931485487611912) (lf 7449747535) (lf 7449747535)) (lf 3211529)) (node (node (lf 12013723795) (lf 1035927976699150390) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 1130494775062216712) (lf 3557064724) (lf 3557064724)) (node (lf 16711885001) (lf 101166478917674) (lf 16711885001) (lf 16711885001)) (lf 3178833)) (node (node (lf 50031738707987) (lf 13423345728) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 1130496975293464602) (lf 12953559213) (lf 12953559213)) (lf 61029808365607) (lf 954873082634993692)) (node (node (lf 12013838499) (lf 1117024662405972080) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1130512369932877872) (lf 125907840311429) (lf 125907840311429)) (lf 2023603) (lf 8265096202707324796972))) (node (node (node (lf 145136138895364) (lf 9150593965840568942644) (lf 145136138895364) (lf 145136138895364)) (node (lf 846773498580074636) (lf 1080987063388209242) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 1130484879725854732) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034719) (lf 972886383511928902) (lf 53332690034719) (lf 53332690034719)) (lf 3285391)) (node (node (lf 144131132739452940) (lf 125357211287616) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 4362584112) (lf 1130500274231050272) (lf 4362584112) (lf 4362584112)) (lf 62129454243941) (lf 1035913683047989276)) (node (node (lf 125906229436579) (lf 8855464088253328293964) (lf 125906229436579) (lf 125906229436579)) (node (lf 126457260597442) (lf 16845832286) (lf 126457260597442) (lf 126457260597442)) (lf 7986798679) (lf 9150611975841031946284))) (node (node (node (lf 94568470126724) (lf 837769592289312822) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446929) (lf 8855473106447699329120) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734747664404) (lf 972878684648833046) (lf 46734747664404) (lf 46734747664404)) (lf 3326241)) (node (node (lf 10256777031044682629126) (lf 1035937877941076026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 1130491477332590612) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709823844512) (lf 882809987549134910) (lf 123709823844512) (lf 123709823844512)) (lf 131948912230411)) (node (node (lf 8117414157133615890572) (lf 1035944475950366804) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730115) (lf 134701181108260) (lf 5033730115) (lf 5033730115)) (lf 1648379043718709326) (lf 10469851164)) (node (node (lf 12282290339) (lf 1117009263874195540) (lf 12282290339) (lf 12282290339)) (node (lf 58829040083011) (lf 138001997611078) (lf 58829040083011) (lf 58829040083011)) (lf 1121531563521802424) (lf 8486322028001467220020))))))
set_option maxRecDepth 524288 in
private def p26287 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3436a86b69b532dac6d88bde979b06d40fc47e384de36a43f18bcd178a029c0878b5e979b2b1404f8b5f1b62089a3f1cda9011a37ac1378b8700aa2c8c1358b9f036a1f8c562809f16be37746fa8b4103ee02cc6ec868a8fc709bc170826b17762e1c5cf81b51be6015430486050c0617042dc821b0b3e15545e682570a7607e434486310dba2f142c587e30afa08b44944ded8c12181430185c50b720bbc1bc83589b5337ac1378b8705c237ec1358b9f1bda36a46fe4ded836a01546fc8db3168237cc02a86890c6219646f680949bff150c1ea4dfb80d637ea6fecdf300aa025432c86310d1209ac5cf81b51bf137ee1358b9e9beb180c1678df506b136a66fe8da91bdf37745af4deb85c237cc1378b8700aa2bac1358067173e37bc6fd8dea9bfb06040c18b411b662c8a6fdc1b500aa196431886891bf307e46fbc53b179937be6f7860306b22bac04c8b5f1beb0da45dd4def84de0b846f78bc49be711142248df1978227a45df4def970e09ac5cf81b500aa0b3c0fb86890c6219645758067013a10fc6f5c0951bd636cc5a08ded831a2f226f5cb2303222f22609c58f0b1a304a6f4c06b047e026c0054de793d22ffa6f2cb4913d22d2a6f1c059000603f234dc6e90d35378637286669bbf199c6edc6e50cb137666aa80fc8d3f18dc34f4dd3831206345994dc1800e0f52005c2811b461a64005805300ae18a458f8b290d2227a41188dbf8ad62caa6d6c06900d62cfa6d4cb4103122c8a6d2cb3f03122c7a6cecd9d16ed367e0b88d9a9b3b08f45d046658dce19926cac0591b230254339cd9f0c790b9e36f867285c30b841328bd085c30b9c170860904ee09ac12b4c1980aa180c04a8da30cb20d6c31883590d120b3c0fb4be59b5e0d6c167835885cf09bc173815506ce2d546e982e104a22edc5f28d9116e20da46d88b37025206246df8c19092e30726c8cdd305c2094c5e88dd915b609445db8b9d00aa01ac11d86031b5236b46d28358962b367434242e79ba637045b88ddd16aa36441678dd915b601441708251176e2c5431486650d0a36bc5ce82e7166e36540c480fc962b36446e982e104a62f446ec8adb014201446e08b710b8a16e431e80591bb600b458a811d04de0bba6eec16b06cd36466e08b710c0636441ac4ddb80a2041c6e3c059005a2c526e0cdc11bb22b6a6e0cdd305c209bc5ce825317a2180c6d6835906b637026d6cdd305c2094c5e88251176e06d41678dc71b59376610d8be49baf1b9c3424dd58dd219ba6e9c2e104ca1824135825a8d5f1b9c3574dd18876015c0c680950caa196431486310d7e1acc22a84dd07a5373e374865685c30b845f24dcd8cee06826ddcdbb0cb9372e0cf80951b3e19da1b3c603029d0b861b3826b176e180c1378265173a2f4411e823f17022be4023807f02aa0b841ac835b06d22dc46e0821b15b537060528da900aa067c33d86310c820182170c26b176e0d9c1328bd1047a2e0411f8af9008e01fc1378b9d036a0b3c1708b3704362b6c6e38b7102d605c46e04dc780aa07dc34286290c7a02846d48dc71b93000c02c4dc780aa03f46e2c1f71b8719a436f868a9b832d54059818900aa2c5410d8adb005a02846d5c0fd00b219946cec6e70c791bae33c86618dd219821b3c3670dd536461b48be48dd7180c1ac8d910c0609bc1ac85c50b720c0417743678dd60d9c5f246eb86b609ac5db86eb00d636ac6ce8bd09b7f36fc6cac0ab016636526dfc0530c060d64167826f02022e746dec66b036a36ee0fb8db98c6e1a326dbc50b0add36d634680950c6e19726d9c6031b4d36c630182e106d20d626d4c6030302060c6d44daf836a07da6d5cdab183936b66c88b369b57180c0c8818d1b532cdc5aa8da7817a054a6d2c35b1b3b367460a4da38502368604a86991b3f1b9c32a4d9d81520a0434c86290caa025421c843b1b2d366e022807e9b33111c2218d97980627a46054d9596aa364e30181529b230b845f245f9852a169225ac5cf096a17e26c4c5d51b11363e13b835e9b1b129c2fa4d8b88c211f26c4c2a1058d361e2e786190bf536162e786190bf1360e2e783050bfd360619d80e71aff173c151830f058d35f60ca80e902f135ee23284cc9af3129c3e44d75866e35d26bbc19b06c135d61858d709ae701941fa4d718ba60a8c07782c69adf03146b6c0c30b9935ae2e785f89ad306a42824d678682185a6b2c4d7077610b26b1c46308d20e8400c86a50dce189a297c5d10a5d3586230847a9abf006c01183c49abb0cb41358d589ab70e3420849e9871a10624f3c5d5060e0cf416249df93be279c2af856513d1279e4f8856113cd277e4f089df0ac62772300c61b0c010cc630183390661356630183309aaf0cfc30b4d558dbe19a20e0c33705460b120dfc1bf038217326a9c4d30865354630e86009a9f17942ff4d4d887211626a5c02307120e2c07c82c10b991b4637386d09a93134c21b4d478b9e18026a2c603125d350e37386be9a832b342638ad69a7f17540f485349a7b07c40ef80269a77136c30b4d398802132a2b9c4010ae534de26986169a6b10042674a0f818a05324fec9fd141e129451e49fd894e12a44fe4d338bba17d2698c46d08de009a697c5f51a5b16ac15c4d2b896e2072694c29f06960c82693c4dd08ca132a692c893094e2252691c27b0489) (q (ReplayFast.packedGroup 6 0x190213cc0551c2d050e5c889e9171d040602980951bbe0402005c26f05c2180c3f1814304f218b45c88b1d1c2a27a40298b8f089209ac5c1806b00160d6416784190046364c59e81890166025432c86310cce0404169c49d1731002e316826f04f22e4417087e3028618a41358b8300d627a45c784490b7217042ae8e15163a0b4c302860306b60da45ac81830016167c5cd822d0b1a14e4494462993d22e3c2248b1d00a6385430185c50b720bbc1ac835b04d629b45c1806b012a19545ca86290b1e1a64142462d82860b843f1805514d209ac31689e90832008c1bd8d9312c22ca458f84490a862f3434686370d6e0f524b0cdad13d201545d08bd5168606d42248543031207e434486310cb22f6c387c0a9012918b6534827917ad0b4e0a182e10fc609bc1698b3516390b4e13787e304f216e417085c112c227a42ae82d30c0a167c4b242d384de16e42e082e10fc609e430182d306b20b3c0a1870f00a625844f4855d00d606d46d786870c5a1a4c11886050b3e259c6f4827b1802150c54d49618c0a17042dc8b910b3e15546f48c088e1f38644b480530c060d6416782e10b8216e44f4855d04d610645c18ba7004611242a18d9312c21c3c0fd8da50d1218c432c86dd012a09fc2be42d385a629a46ec496984d62ea2169c27905a62f5c13782d305c22e2c2dc85c113d215745ea85431c16383a169c06b04f2050c3f1826f05c218142e085b906d2167c2aa8965166a37a460c81831812029416989e9089230024b2cb91173627a42c68b8f0a722a6a496c0a501422ada13cc7e304de0b844b4892d176a15ac57b80a504f20da460c427995ee25a45da81b505c215ac02a806d0fc618143018359059e36bc343862d0d2608c413c827d0b3e259257bc2e1176a15ac6f6892d12d2111403687e304de0b4c0c1818917ca08fc60c83690c0a17042dc859f0aaa259c13d8a9b0a762bdc6ee8b5297cb06d402a860304621a4434986290c5a1a643438be5050129a6301831114d1306630285c10b72167c2aa8de916dd0b4e0da80550c06306404a823d0cb218c43448daf059e0b4c1ac8307057221ca5dacded125a25a402a82e1088a01b43f1826b1c3638745ad8183012a196431886891c3e2b0410d8bb516e614ec0d881f89c3f01540c180950cb218c434486550c5218f402c8005176a14ec0fc4e1d925a180c1b48a689c3709ac05280a116b604945604ded92d20b840a187e304de37b470cc26b163d37b62b58b358c0a17042dc859f0aaa2cd46f4c58d0a762a6a496c143164a24b40c88bde925b09bc0a18ded04d6180c2dc85c505de0d641ad82e1088a1f8c5d08de915da37745a182e104d62e842b58969088a01b43f186050b462f6c054858f12592b9611e8ae492d309bc4b48b8a9c2f00b402c4a6d83222e624b4c2e104de1f8c1a48a6d16b20da4302859f173616341b0896894db0b8413787e302862c74029844500da180c0528183012a1954314869917361634142835b14d30c041ac414384d6050a18fcb910a862fea0a1c14304de0c7c5348a6d1721384e374864a9b4336841414a6d84de0b844f48b8f0a722e6a534c2e102860c7c29d8a6913d23022534c2e10a8614ec600492d836a01543018a6d125a384c09e8629012a1a6432c82850c620d6c3448359059e36ba389cb3d1696150c4f48b48863f36cc0a1826f05c20c7c59e853b16a50c7e170871304de0c7c5344e1581522e52534c56b14d22e6218fc2e10e2615ac0a185410a7e29bc26485b3063e3512709c6550d22025409e823294d3131c53747139b6636b40a182e10fc609bc3018b83167e01542a18ba713d21c4c5d48bb1088a063426380950caa195c32c86290c5a18c434c86bd0d1229a40fb82cf06b20d6c1428e098af229ba534c543174e27a45d484450c0a005c20785790b4629c22c1c04700fd050e6d982e10fc609bc70489e90b0609ac5c18bb1167e2ea4225806d0e2601545d88603031a050c04a8da30cb20d6c31883590d120b3c0fd4713814a02845ad810f1581050e5d884c7031a01b402a8db30476050c04a80a101362b045748dfb1c01050e11d806d00aa195c32c862d0c6219bc35e868903f2004c00b81430812055420d8071010a2ba22c1ce091b660b843f1826f0b061c4c2b58e0f167a29a45cc4e0f80d601540da8bcd04621a1c6edc6e90d2529a6170826f0fc638242c187130ad617042dc84c70aaa29a2389c06b13d236cc5a58b91180e06340da844b183202940508b65021e2b322c1c06b13d236cc389858f0b1a09f42c18b4b1722301c0c68055179a112c6da47079bb61a222c1c56b181e160c02a8e0f0e0d160e222856b0b0618c43448bcd173538360d483788b071b742c147139b663834222856b0afa1b7431886890e262e64708c05517991c4e302859f0e2629b45e68e0f898e2cf2706c06b13d236cc5a58b91180e01545e6844b031a1a243188659012a02a46024e0b9bfa08b454f4e0984de16e42e0855d05c21f8c30285a318262a82703c18102b2025403a8e058caa1b9c3244e038092020a700c03f00fd37f6301892a9bf71824303810f1bf304240bc465f888a11245fd463b8d72025431d865e9b831a1434686290c6e18f435b8dc09beb196404a4df3812a195432c86290c6218f43598dc19b8201726f5c6e50d6537661358ba09b63) (ReplayFast.packedGroup 6 0xb5c18d84c504ea1e0c2bf80a304de2faa2bfc4c505ae0c6c13a87830d4236640c6806900a2025432a86590cba1b9c37286d50d7e1acc3708bbf04de2ef47248beb0b1e24c42bf4bbf84c609d2498c051177e15e44984bbf80a22fda498c45b08ae137420d83d306f6105a3c1c18d00d20c74131878304c63664028809517e6195432c86e70dca1afc3598bbf0c0a180c2d18bc5182624c25dfc603125e27a46cc80510c0a168c49885790b1e2efc5fbce5f07ae0dec26e8e41082d2fce302860317a230542d189310b22308213ac4c506360b5c13a8bf705ae0c6c262827508320dec6cc818d00d2014404a86590dca1acc57b82d70d4201447248dff171909d64f4822b06920c7413a85b90b8215743018bf3125624bc2bc828d12612fce2dc85c10aba2fcc5ce4bf78142028c5f5826517892fce601860312562f6e29e8c208d430b845f944c586360b5c6cc818d00d2014420c8387098a09a41318ba5173e00c40508d94898b0c6c20c80250c061a841308239098a1e0e05080a31789131616b85b9063627a42e0855d08320e1c20a8d99031a01a402880950caa1b9c31e87830c0e181430184370b4601f4262813b125e24ac2bc89308f0701445ed8bf88d430c6c20c837b082a106c7238dd117590d464f486050b3a0d42262c7830efe15e43bd43518c0624bc2e085b9126215e42a9892a86370b5c26384c51b3206340348051180a028c04a865b0dbe1a8418d8ba906a22cd45f44351898e301460586050c060c741a8826317ed0d46263835118150c6e6cc8069031a30140518051012a197436a86e118161814301826b04d209845f48b910b462f042c789310b020c6c2a0853f0b652fde2d18bc10b1e24c25facc050c0e181430185011c7a2d921a8c18d06a10b5e5fa82d713d210645ff838717ee00c4607806900a2028c21d827317de062c6ca42d797ea301c2648e5b00d2014460780a3087209c4139826d17322fbc5d881b50316025432b86590dd21b943498689046636bc2b682d69cc310e4028838107a9397e02883d49cb3028404b8aea9c6f0284223853d1be52fd613984c717ea39245f48beb082a106420d837b1ba12fd61388267098a131c0c68e5b00d2014472c8e5f13d2105420c841b06f60e1c73085370b0e16247318bc517fa2fd405084471c6d398e0c6806900a2028c21e80950caa1b9c35f84569cc306340348e61178a2ff405084471be539860c6806900a2028c21e8dd11c562e3a72fc051180a2e44051843d036a02546da86570cb21ba437286930d1208cc0fb850f05ad396613684c71cb21f8a72dce5b1cbe09cc5f74e5f863a09b45d84e5b9cb6397c1398e489cbf131c72d8e5f082a106420d837b04e637445f54e5f84e62fa26ddcdbb0129396e18e8e5b04da391a72ec5371b69396e18e8e59898e396420a841908360dec6e8826d1759374603480a31ba139661368ba89caf307424e8b369cab0144729c00700b9394618e891c9c9f0c743018e309c9b2ccc2638b2a9b2f30742638d969c9710e460a4e4997ce2fbc4f484c717d1391e3f184c71761139e301891d063a2c7c5d8849d09cd391671d84329c87012403f4e418836115271fc05101fd38f627789229c770e1c20c4a9b829e2a6c5aa4e398ad6103a71bc0950caa1b9c31e8e1a9c6b2f6c5a34d4389de350a719c3690d8138c62b5892e9be701446f9465f8cbe300c2208c0a9c5f08f45d14e2d8caa0252715c1b51b69379622184471bc938a62218c049c4f0c7448c4de79bce301a712c35d12a915a61ae84c712a90d46301831d123a0d4449784c7098a15a45c882d785ae388e16885b29b6b36d40fc4dab85aa36aa710c603118e0d2c48e4b8180a22e0234ec3690d3936466c880609c3f068433d86418dca190404f8e1d80a201825c0c02f00b109365db824d17012c060288d948ce701443394ae7805600b45738b731601386e0288bda9c330d741424e1589de116a6d5c0511bc61b5434681f7002600146d54de380a219143358de29b33112c6cc47078e0e07ea705c443012938165de82d5164519c66f086709b9f006404a8dcf0c5509360de824c8d531b9435446b98d461ae26f6ce05012937a632b80949a87025422d8d430ca93766133859c849b180c12682389b4b18a40cf405b80a2025c039805b1a8b0da43264d4188ca137426649dd94c610044ee4c1980d608ba34bc6c50d46194a2c1c6970daa1942129c2530b05300636a86348ce719cc02d4be58cba0252593cb451b662c9a5eac29b05752ed618082ea829f053c6a249658c0608e40108d92829f25940a78bb517a92f6e018805c97ab238c1808b42976b053c1a5896706222d0a0a7c349176a0d2c4b386090c0a180c188814e976b36cc1a48bb4829f0dcc0d2814e976b16d42e285c10b72238c17682f3060608341038aa90a622a7c2ec8a93173715842f949658c1216d42e28323053e0a6c471887305ee0b1c4b28b3516892dce3018b72972b180c015802d15de2c2c5b9c0b702de054259ac27315ef09940054ae585360c8a54dcb3f0ad62d2a536c4630b6529a66a08ab292d309dc139800a8287111c221814292cb02dc6c9496185360ae2494c231012a373c34946918dce1a42316c62d15ca2ba23f1cba913d22e9a31bc6e50d1118c6050809b155918b6121823f16e518a633d83698dca))) (q (q (ReplayFast.packedGroup 6 0x199c34487e315f60b4e58e82d301fd2bee3018153016e02ac6d98051036a00640168afb05aa36ba3f1c60302a602dc581827917051e0e0058b4b04e2051c0058b4100162cf40368275169e38dc5a942899c2e2c0a0a3c00b029e180c1338147168a1a840a98023051215ac345c41917d10a263c1814784c6002c3018147051227a431dc4191692008c0a94289828e099c2e285b90c7636cc17982888cd3014459b8bb7173a063c16a8dbd18250a26130860302a602ac6d9800b029e014413a83d117b61f8c5c88b2b036a0b5444380fd045a19a43ce86df05121a2c473857903f92f6e3018153015636cc005814f00a201b4222856b17062c7c16a80fd0cd21b7c32d8095013e025c5ad8ddd15d10f4600582750c06054c0558db300a22edc60e8c1300d6366433486df0cb60f4404a463b84c2371a0a3c5b904ce17041e7855d0016014413a814707f21064011837b1b262d54389844907aa1c4435986e50cb218ec04a41478b72099c2e083cf0aba002c0a785c50cbe051c6d48db305e609845d2806b15e615ac18f8c071b222caa579c60302a602ac6d9800b04ea2cdc72b8b9d05aa04041e8c09f012e2f6a0a3c267079e197c0058275029e01442e285b90c06028c0a38db302a60bcc0558261174a2bcc03580950cb21b94359866707a2304c24e8dbe828f028c1e7865f00162d5459e8b4b0a86051a6e3c00b153536a60058b4c9b2312745274ba58b7217041e7855d177e2e92610c0511b8d304e0288b3717fa2e72602c18f166e2cac601c56b163d2ff616a80fc97b72dc46ee8af895e70f3c2dc85c10aba30745cc8b330a862bca5dfcbb70a862e0a5d2cb83163e2bce16a88de926314f45a9463b8016027c04b80a316d22bcc6ee8b4c8a7f1abc31e4275831e064c5998db3169d051e028806d0c763982005c00b0142028c5e2826504ea002c05080a30c062f1429f8bea8017002c0a38931177e2ff2498c00b028e111c607424d9c422552005c24d180a304c00546bd8b1a29c2271c05100b1103611c823b1b410b862aa8a6a828f138c1268147001630820a3c27304e22f6c170893104ea01a4028814717ce2e344f4826d17d22e8c04a81b50cae0d4437485870cde1af42c48da1047608fc11e8aef16f2011c041807f08360554206822d0289051e0348051012a195c374866f0caa1b9c31e8ba5028d24c612680690c0a2ef40c5826d04e22e7c5c381b506a216942c342e1849a09d42e085b90c0a0f3c60985a3184209bc170855d180624c45c34ba5863a2e92610c24d0c0a304c2d1827500d20144610809503161a846018bbc984319543738c158c7a3872609c273180b2f6c03480511b21051e602826d00d2014404a86590dca1a2432b86e90cde195437386990c7a09d45c18ba317e6017429b8003000a161c0a381f70b120d2c1424c05849a09b45cf4ba584ea01a40288ba49807163c5384bff97921274591424d84c609325fcc60312392fde24e80fe97b7062c0c68bee975f13bc2808a6089c710ec271424d84ca0932383c707012909361268baf17d52bde3508b8d0b8216e41e78af6977f27a47148c0e975f093413a86030a7f394429f43d78dd21af21e8c05107ad093613a806900a2093427183d117de2f9c0c689e917d2099c35080950caa195c37386e90c7a1af472a8bda89c710f421c8de687a3093413a8bf700d2062c02880950cae1ba433786550dce18f40c5827500d201441e884e3063a2e966e4814689c7196c36f86d30cae1ba435e818b04ea01a45df84e3133613ac13087e3175e10241f3841d17492fde301891d063a09845d34bf380a2025432a86e70c7a01740028db497b738e43c14bbf84c22ec2273c155081f012404043d18caa1b9c31e8e54849b09d42e085b9079e099c2ae824d171a24c4350424d84ce10ec13a806900a217142dc818b012a196432d86e50dbe1acc36983d7049a0f4420c802304c2139c082811105d50f4632c86e50d66195c37486bd0b720f3c2e0855d087609d403483d11cbe103c18f85431c7209845c1440f8cb21b94359843b04ea16e41e785c10aba0f4472f8bdb17390f461e88a6a849b10ec13386590dca1acc32b86e90d7a195437386bf0c7a09d4126840f082a106420d837b08ae382472f440f88760f3c13a80691caa397c18f8543081e2e645ac85791c29093630286070a0209d43018c1d16e209342778e2687af0f3c1e983d706f60e0420c831f18152bde2ae89318a8629aa3c1c2611745150602885408aff02546ef80fe8a83394c1e9453f84c22eb2030c0610c52068a1a8c0511cb90b5e18f8e2a849b1954373863d1702093213ac2d704ea14fc4f48bff0f0615041a88bef0afe374c0c08da88aff30742bf844900d201440da85431b690d4618e835118391e0e16b8275183a14fc4f48bff089201a45d882691732150c498826b17de062c3c1493184ea2ec4050826117911e0e4f48df317fd14fe13a853f0a83028c607453f84ea301c29f854117dd15fe1378b988a830b5c57b453f85ae09d460e853f04d2393c5d8453f85ae09d460e844500d2062c02880950cae1ba43498b990a7e2ec42b5831d036a08ca29fc27517320b5c60e844500d2062c02884c904c22f2418dc31b0b1a306a262c5e30b650c6e04a86590dca1a243018da1047608e40d78db503ee150429f8e2284eb) (ReplayFast.packedGroup 6 0x8ec7008d9f02aa2c4c0578140881b2ec418fc4c7024a0f4213cc6090c0e180c12d843304f20c74206831f178a303c11f84c70f411036304825b0c062bac57a84c70f4218b410d83d18c1217142dc860505d60dc4126431f8c06107c3cf8907047e131c5e4427995d22ec45d684c704f1051602e82d70c1218141ba831f00aa062c03483d1063a06d431d86570dd219bc349822f047638042068155028a05040598e4c8c77130c5e28b69181e029470544c38872025405480a716bd103630486071bf238021e8c6050c0e14045cf8b5b17622eb41ae84c709de254a18fc6050c1201741ba8607086605ec304825b0c0e1814301850107a20c7418f84c70e6e241c48c88ed0f4201c40cd8ae287a318143038501173e2ba45ad8bb1175a107c1ae84ef12810b5e0c5806900162afc5688ac1158a01540548439063a06d404a86570dd219bc349822f047608fc11e8aad1576011c16b8d9f155e01fc057815502810b5e18e82d686a312ec282431f8c062bd45b58c0f02b2107c39a42d78c0a181c280800b0c0629a456b8ad1156e13bc48c42d18a762a82144c4651a710176130805c84f3107c4eb42759bda01da02ec00b00ba099c54d8275020217142dc82f30c060c7413c8b9116560b544434279863a17142dc82f30c0609e4144891b05a615ac16a8b9c851309e42638e4d05aa2e6213cc31d0c0621fc44084c70ad63072080c101159509d61338a9b0b8a16e402e82f317462e0c58f82d504ea0f3c72388c684eb17042dc8ba70aba2efc46f4101843a2f4a02ec10104ce2a6c13c810f0202099c54d8275079e09e41448be916c63924350856b1bf601743b4815915dd0a261e78a9b063a0a247278bf51bcd0a2618e83cf0c062dc46cb8dfb00ba1cdc0ac8af884eb09d45f48be715ee131c5f742758b7217042ae831d04ea2e445fd8c0b0a8637f213ac31d0c0638c413a8c1c84f3002c3018acb159a2b6c18e856b14d2246a13ac31d028f131c5fc410180162b0410e8ba080bb37ec1438e0080172cd4005860300ba2d140a980230d16002c02e814f02022e341348ba30ad609c4350410180da002c02e8b27168a180c0a980b716160d9c0aa814715f62e5413c863f0dd2192c080818316c62fac6ee8aef083e01d2080c14700ba002c5a2860302a602dc5858afb04f218f4373865500da014404a844317dd01760a3800b02020174134827104ea27a400586030c76180c1688289001601445a08b171b5a2d540508449012a196437286b308320dec1e9849d169d0b4600580511b662d046d68b550142112404a86550dce18f420c83871c6901760058275028e04044f483f9001601746f88b49171e02846d9891c80bb051c080860300ba0a260a981438046106202ec05d07f2002c0288b5516822cf4389844901422fcc6e0800f03f101764f4800b00a209b420c8023070e364c5a38b4116922cf459f80310142017431e86e70d0a24c45e641018016053c0a1810104d2371c6d98c05028604041348dc70c06054c05b814715f601441448b0d175200b40358673012a36646034289828604041348dc70c06054c05b814715f60144036828906a20252144c00b029e09a402886550dce18f4168856b05110b4632a86e70c7a3082080c00b04ea051c0a1810105a22bec6d98d910286051c08082d11b6617142dc82f305ae0c7c1a8c4451c950c7e4b2806d0c06054c0558afb1b66014404a86550cb21b9c372863d0cce304c18f835115ce01621a8c06d00a2025432c86e50d12195437386990c9208ec005814f0506368c2bc8e211b6a07ec200800503620b5403b8b1b04a22b8218fc05116462ff45c342d78c06054c0558db317b619a2168c00b16aa371c5a08b4b16922cf4036844504ea0284005814f00a2180c04a86550cb21b9c372863d0d120b4458b82d50e0e07dc2bc81af08190b46050800b05a202d413c8afc85a3002c0288b8100b22cec0148031037a009c1c28b468203050c0a3800b029e04041348dc71b662bec6028dc70c06054c0558db3079e197c005814f00a20b4403680950cb21b9433382d305ae15ac72b80fe85af01445fb8bb085a7300c59b42d180a22ea45958c0700d612742bf4101801609d40a1814705a236cc57d860302a602ac1e7865f00a20c7c04a86590dca199c1698143028e0b446d9831f0c06054c05585c50b720bcc57d83cf0cbe0b5c080896504760d4218fc5b9079e17042ae806d18162cac603831f093a1bf21a8c3cf0b7217042ae805115e6368c2a18dfd06961c1a080cbc11c0a2c8c5ff806d02010b5e1688db315f60f3c32f80510fc62e941e8806b05ad0b461e785b90b821574005860516aa2d0459e85430b462d342c78aa0828709c4581814705a22bec136805106a22e0c5738b9900d6050c6ca4351828e1e0c1688db315f6180c0a9826d0046130c48e83e5176e06d403580510a6e0d445e684430d1a2ccc36a82d51bc524766d58b28898736ac58f42d180162d2c59e800b04da2cfc0da814f0ada01b45a080a100a2180c13a8b4f1bca36d404a83510cb2161c37285890d1236846d7822d0bc20b4448e84c30b651e0e13887831b662c0c0a38afb04da1f8c6c8cb91176f36ac5954b03801609d257dc09f014237bc72c47e387021104036860302a602ac6d98051012a195432b86590dce1ba4372863d0c56)) (q (ReplayFast.packedGroup 6 0x124e313801880b3027c0288058892301546d74177830205da247c3371afd123619b8d708917173c300440d8b9e353a203c5cf1aa1100e2e885308593175416442cb8baa0b2a196c60306590f462e9848c86ef174429a436f8ba214ca1b6c5d309250cce2e9848e865f174c245432b8ba61242163c5d5058d0b362ea82cc858b1754162431f8b9e17ea18dc5cf0bfd0bce2e785fc85c3180c19942d38c060cba168c603065501761fc805c84f317946c241c18baa070213ac38d07b9002e0058ad2849b002c56641f980162b120c2c00b159501666d2805882ef01a4057815702810186278806082eb187c2d2414f82ee18540ba41478686095a080c69b0d25026e306861506e102561bb860f06dd01761328035806a2f5c02e803517a5017604a805d06ce05a46ee806d027217142dc8db3006a0bb40a78605020218241b88279049a1014200814704d22c94029818f030a083c3168b7716122bb401c809b04e9061608080351775051e02e81390b8a16e46d9803505da053c30281010c120dc404a8ddd0c0e0b84219831e812b00d45e9805d020200d42b4806d027217142dc8db305da053c302860906e20934202809504d2083c0a38bbb16c2063c02980a506ba36746d1414780da36cc58c8b23030a0d74169409580ba17142dc8db3006a0bb430281010c120dc46d98139029e0b84168824d080a180c0a980ab164a063c07e8ddf06d900d6080805d1b66002c04a8acd17d22f0459582150436014c5c88b7b05aa06c40fb868d0daa19440a38ddd06ce2bc40aa80670136090c01a8072828f0174080809500162b3410a8b9104362dec0d88be91b662cac02982d503ee1a1437386990b8a16e41798bc10272053c30486050c060dd45b280a506ba21ec140822d047625945d44095812a085410d81251b660b4409c8147164e2e345b18bbd17e22de40c180a51b2606c40368139029e02ac05b8b0b00720c6c6da81f908060f4218dc06d0a761a8418d8bea828f181430483751b6617142dc82f300da04e40a7824d080a101c6d982d1030a180c0a980ab016e051c5ac8b5715fe0b540d8803903ee0f4600c8c010d19051e3018153016e0d9c0aa818f1b660b440a380a506ba372a0a3c2d1170e2c1c5ba8e05036237140a341859b662c645918b1b030a02941ae8da3047608f44b28b1e812b002c565809504f301b41b3816902aa37746d9800b158a2ac43188aad155e014c0c7803307a201cc32586e90cae09e456843d1801608ec11f896515810b4e13486f104e20b4a04acdb300162b144968ab1156e063c1ae800b1b662ac4029806d06ce05540cf867d0dbe196c04a844315ad0db603684c3012a2f140528b68828f02b407e41018016040410882131591040602e8db3001617142dc82f3028e04041308ddd0272053c6d9836d07a2099c303843308190f460d2836686db0db410e83d0863f0c7c12642e185c22c922b4c00b15910f46126800b0c0e2afc5668ab105aa100421988a8828f002c080826100ba051c10e83d0899302dc013440d97ae0934169840111520b545c1856b17390f46304860506e601746d985c50b720bcc5eb824d1b660b4409c814f0c0e01b4202840117422c940c782e1115210cc5b98b8b1b5e1a3436a865d0cd6025407e80ad15fe029c588431f880222a2170c2d517150b4602980551639051e09c814f00162b341338adb0ad60984560405d801601740a38ab3042a2d0a0a3c05d00160b4402e82690c120b8418f8147042a083c12b8bd7063a180c5dd8bdf098e1e8411e8b76828f0c7c18e82e100ba09a400583d1028e0834564414780162b1430486031576095c0a343d1801629a218fc05d04d2002c560821517410b8602e82130016084456442d1959608545e941458206031a02ec05d028a002c55981251685017602e8145168a18143048375167a2d0459c80a5169601b40c28055169e379404a86550dce1afc1ae8b4f167202945a5814f0c0e18145a6850109de254c2008d4d0b222d4a0a2c14505c20b4218dc1b1015210e402a82791b6a195429b86e70b0e1a642c4826d1c5e0a0a170cbd30016049456542d1828a2fa45b18bef098e18143038baf17d508be26485b2828b08bc02e814518162f045c885c10b7218141684145828a08bc02e831f05c20c6c5cc85c10b7218142cf855507a10c6e2e085b90c0a0c6a18fc00b15b60c7c60e42d18b3e15541688c088637167c2aa831a87a3306c168c58d05a10c6e2638a7114de15e453542e19792131c5e88b870b8216e46fb82e0828f08f43d041458c0a182402e8375045e05145c88bc116ca01541ae80a5180e2d940c580690c06366404a895511e2195409d86e70cee067a0a2c05d028a0f44302860900ba0dd4117840d0ad20c6c0a38b988ad318145b88b6b098e167c35e8b6e86371814304837506ba15a44aa80a50c0a18241ba81470992111402a818b00d20c6a2b4c569183910360058ab714d238921e8c6050c120dd40058ac5028e2f2216bc05503f1051e2e285b9028d08be136814580ba0514117800b159a04945eb422f97520c745e086090c0a0dd45b2835d0c0623c20a3c4c707a2093408a82f2828b05145c1831d028e2e620a2c05d05ae08bc0a2427988721c3a117c055031609e4206831d036a051c607843900d22f2405480950cae1ba43378693045e) (ReplayFast.packedGroup 6 0x130a36ac15d0da91b3e01980990d9d358e2e3832a9abb135c1dd8d57960e0caa270c4e10c5a19b26a8c12902fd34a61168d289a9f066c27c4d4d836a19ba126c1cd057d017602e824c9a9716ac15d41b9837206dc2d94c098a26100a5fbc5d51811199e03486668ab718845fb45578ab616ec2ab4d45805a138a367c15d0d9d32f603e8436984306c43374c1d88c611ea367c0750d9e035a5a6cb4d09c521fe00b800510fd306e14c8bb09827179c17f8ba68d3b1a741414c0f8bf60e82599c3471665302e14c8461098930261a28d3a95fb2bf41624c078a261562602c5df1645150632186b50a81197632e82d69807171c2e581c28ed71d74253876a98031a143604411870e10425ffc07f01062ff619d8d3a8d1f05ac03f462f872a17322bec0c1020909f62a1806d0ad606d433782d71c1e1a3c13e862f0af922061a3817b110202dc0a94bfb872a104a5fcc2fd06e52cde19a8b3697ef180c19a861697eb188c6ab4bf18a1614925f7c5a908f92fae26a8500967b0be459e4be98a4e169c2f944778b5a11dc2944be782f605e4022808297bf144c2974aff880614bc0278afe97b715e4287856e97af0d1c03e825a97a70ea41dc802697a30c2c0328132979b01240434bc988be16ca5e2c0c905792f060f082cc977f187425c82f28dfb1bf42714bbd80ca08a25ddc4bd16312ede0e682449763178428785b2975f09dc1224bad86222e9a5d4c44f09e52e9e30e831e974b12f41794ba383560de25d0c06502692e7e0d58372973b100465e4b99873a11ea5cac4011a4d2e4626d8432971f07a42014b8d81d205f25c3c4af065d2e0e2ee85f297030a6415d4b7b819205f21fec3fb07fa373a5bcc50b0a4d2dde2548ad096eb10042b74b7381920aea5b8c4010ae923b6015844111d92dbe2548d32963b0cfc58e4b6b88c611f25b4c22d06412d9603684430c692d8e0d881d096c303ac1664b5f89d613925adc565136926b62b1856113592d6623184cc96af142c2944b5584f60d7a43dc87b07a52d4e015841f00e92d3e2b5840a8d4700ec3514b4d898618fa2bfc0530afd19c60c481410ce203fa5a5c04f004d2d260d9824118312d1e28c8b458bd21732080c281020230625a1c1b3047a08c25a0c4490a720f5259fc0bd02092cf61508345058d2cee038842896730d2411582d0966f0d4c15482d09667136c03e817e965710742794b29897a122a593c1ab09a21412592c461094611f2591c5090b652c7e2848526963b0a3c1bc4b1b861a0b1a58cc313080d2c5e1878b1381ce0b1a588c1e105892c360778309058d2c2e2688616961302dc0a54b078b8e14ba1efc38d07bd2c0e30c8616879b073412443c38786007c1e64aff870e0f1257ec5c906dd2bee0368067155a0cca57cc621052a167a57bc4a90be92bd61da836c95e7187c30b4af18c3e1412577c5c7080614bc027838907892bb615082c895d70eec1b74ae9894213f2573c5650be52b8e252847c95c3145c0134adb8c1e167256bc06507ed2b4e310829506f12b4623e8acd8b5217d2565c5a70a492b2628b8515004d2b162ed85f4958312cc27e4abf894217d255dc0f505952ade2508ab381d20f42558c27b048d2abe0688164955b0e642134a9b894a17d2534c1e90589259614d832492a701b4035892c92830c1c16649318336058a496c50b0ae9247623184ce9233015435b8deb1b7237d400782d6920f185421648f1882a10641c38d4891db0e0443f48878142138a440c4d502fd21fe1ea887b8a7e138a3f1c03f0101140e05e814a89ff140c30684fe83e7101c24581ac837f17340df80270a2a07ca3d0c18f05aa03f23cfc06900aa062c6dd47838a8a152c2e64737876210b239ac391071e1732389c34505891c3e269842c8e0f14f402f86fd962a0b5a378c68107891ba62dd831e8dcf0a8416246e5887a18d2371c02b0846138c370cd4500e91af604b86bc8cf30aa46ac419f9baa19e40cf46df89e2115236dc37d07a51b5e05a81048dab068403a8e130cf11b4e34083c88d9f18e432646cd9c3a38cc22a46c789e2387a362c42300e91af601584e28d7713c40d046b39aaa14ca356c29b0641095612a861686470a7c19146a78c6a3732351c47901ad1a861c283e48d3714dc1f2469386fa0f52346c6bf08a905ce0b9807e8d171a14326468986d23872342c36909c51a0e1c283c88d030e2c1c485cc8cfb0a6415c42f18c32351a174c2e90b7e0bc2339cdb107a9018602880608cdf01546da466980aa1c1a333c0991c0d198e2338d628cbf01346a5465d80ae370232dc0a308a9196621e8e1480b7019c02d46578c06357232ac1831c7d017e028805e828301a40a041f780aa07da03bc06700ed08c6035823087ab015c1ea407380ce01ca205c06d08150f4e02b83d287b3015c1ec41fd80aa07f20fdc05503f503fe02980fe81fb014c07e440980da102203ac06700e919462278424846701ac11945318dca14c2325c6e50d9918ee37286828c731b9433146358dce38b2249c6e7092518ce37386da8c631b9c35d446b8d4611aa317c6a30dc518b635186d68c571a8c36246278d461ab2303c6d50dc1180636f86d28bff1b7c36745fd8dbe19f2261c6e9098517ee37486a68b8b1ba4340446b8d8e11aa00cc639003114d631a80188a6718cc00c45318c5e0062261c62b0031)))) (q (q (ReplayFast.packedGroup 6 0xae42d782970aea15bc11585771da30b442d083491b1d3b3e0ae82be9d9b0a541b84ecb8c4217e2764c19b06c937666ec85a49d8f3a0c33e4ec589521d0a761c5c90cad3b060e284029d7f128c4ca4989894a2622743c5e91d0d3af60e68e0a9d7718647584eb9857e0aec2d885ab08fe148c2f94eb7832a0d9275ac8610952379a757c5e91d5d3ace1fc8e969d63179c757c303063d3ab61038bb49d57073415c4b9b8bc22e6a754c47505753a9e25288bc9d4b011c0434ea384ee1682750c1cd0cf93a7e23c8b569d3b0e744968427048236ba317c3930c5d3a6e0e28c089d3338c453e4e979b6e15dc2ce4e95866a0aa41a9832c9d2717a46e04e9180e20922747c071084d3a3614c8e7a9d170a4412b4e898bb217d2743c2070ab13a1630f8df29d0707141bb4e75852239d212dc19b06720cc41688139069224c41b1806f04ee096a740c0d11bd92abe09c8aae9cff176c4a84e7d95fe2f4c2978377072a07bc0134e7b838a0ae273cc065044537b66f6847e9cef03445684b9988c22e6273ac1e504ad39ce14c8e7188ca16ca737c8c71a6629ca736c9551a4e2542735c4a50eb538fe1fc8e3f10c11fe669987f89c7b0ce40728e3d05a609cc7204e69829a0cc2727c29104b538ae698832f07a20e1c07080269bfb0e1c2438027029205f26e6c5f113f7176c2ee88c4910308dc03d8d3109ae27ec1dd832b01ba22024fdc4d70c060ce411b822b07f238ac4fd8e671bfa12846e649fb9c5608ac4fd4e2b9c5612dc4de4e2b846e37f603d8d3109ae0cbc6fe83d09b07179c6c1407b89ae0ef403d84369bfb0e1c06e80269b9b38b45628e2a89930cbc1e88387099127ee1fc892d125f29f45248d2714cd220673480268ed3006c0a64143870e050a2abc4b907a108d62538d32828712e419740e584560fe411a84db068e01f4072814302a605ec0d385570ed220246fe476987f227ea2abcdcd0aae08ac1fc880900fa0d1c26d87688aaf01f4497888104da09a44f48556980b0694599492f84da27a45378df910122aa42318269068e136c73385b90b8215744978a93153e295414d8c049bf329bc1fc8e4e9be303245ea4881834e22026e6c8091b99155e54184a90bea17642ab8a9e81cb039411a4b73894a12a451c40e59be203946fc807d068e136c11583f90ed31da42ba85af101604e45b94e4d85320af2711c5b1099d039611b83f914de393454181a71666039406c8e23004d37c61a382371be139a61ca852e9ccf173c30d861696e72dcc0be4e658272247272dc29104bd39663fe8b6f10ad388e1c38cbc9bf308dc6e683471be301f465e84db075a0efc013814901b205f26e6c22b07f2388a192c399197908d611a822b07f20c946e68809125a3964405813b124d373611583f910121da2502c46114651da64968a66864b08d419287690efe08ac48d892e8ed308d43b48324923704ec4b2476992361da4502885181a22f52405cdcd0ae90c9611a83251013106438fc3951cb51c761308df8864b08ac1fc8df10e3e24b41928809109e04ec38e471f9016214438f813b1239398e25489a09cc312a44d14e5f87662f7a72ec0bd0299396e1c3852e9cb324b43bb49fb941a281469389fa9caf15942fb4e559a9617ca729cd2714b1059e0cd81669ca314242af85249c9f2a0c726cd2714a9392e2f285529c93129c4bc4e479a4e2802720c2910b4138fe42a8d2710952c0e2e78b029c7b1064011814c9c73187c28042938c420a4c2d24ae388c22b8a43fc87f026938de2ed8d8c9c6b176c4254e3181a22dda717c4a5158938b64968a989c5724b45244e299a661caa713c0d117013896068847c9c4721cc49688689c4307bc1b74e1987660fc270bc78101a2289a70ac3bf086d384e0e282be9c1f034415d4e0b81a20afa704c1e506ed381e25489ae9c0b079420145ad8b5a15d26ffc26d0b4105860cd81609bfb24b450d4dfb88c236626fcc26d0b3d37de032812e932712a425189929be70a442d24df1906624b441b4def88fa37b62d882ba900f177440343258aea16bc28583251011379e69988069bcb12a443c4de38952207a440c4d511012ffe3018bfe8d8f028c3634061814601826efc5611b391b5604c86d48a83028c2a04ddd813e06825afc43d16bd127e2ed849e9ae301546b84b63805e2d8a5adc56116b51b1604e86c48ce302cc33846e3813a1b8a32cc0a70cb137560528e18970f13445c3440988721022589c345162532f626d8cbc977f0c545df4b0d867a2c3258bc345162d374e2af8b1e9b6b0a8c6da4b3d81ce2cf26e8c06507e137362d684ce9b97143c2ba4dc98bb617c26e3c0c9057d371625784fc9b830aa41754dbf862e351a6dec317063d36ee2f28bac9b6b0cdc168487f8dae04da32ec87f0cb936ce0da81fc8097012c07c4db18aca158c5454daf873a2d5a24fc4a508c2127a6d6c4d107a1279658f85270a1627926d5c9b90af226f26d4c81912fa03443a249b78abe15944db49ad935e26b44d4405b8056016a6d2c4f108b5368e28d80269b4318842d1440986fe10742044d9f8c320c3e187831e9b3b17642f94d99853216ca6cbc54305ad365626b832a8dab00cc36a4ce78d0e0b5a661ccf519ce15ac6614d938322127407f4d9184f60d926c2c473078935fe0c78daa80b3060c02c46858d0a19ea6b8c06b036a) (q (ReplayFast.packedGroup 6 0xeec1d783b50782160c0b04723880219444e04583894e26520b0c4d90bda0cec2c181611d9e1c8c7708e6e9d9f1004213806f02fa04e42fa85a9099d05860b08e9b1a5d2f5e26c8bd6957f1364767416182c217d2525cdf917be292c55f4eed89b203a425b836c9dd717a410385130aa9355e250836c957f136455f4a0b94160ed44d34a0b9506298440484d90676180c5058a89147e11945818a871aae276c20084cf17b604e4540851306de071432b829705713ab62f48eac941713645ef8a0b15013ba673d836e9aaf136421a833b1dce05bc6ab4ee79d8614ba771c0c91c253b8615485d10c06144c2f485cd1a620824768c3dd0ab13b3e5838ee69d9317445fe45a38456168a729ce5314e113262f382a906760b4413484c8872712e41c94eb7869206541b14b7b84f63b3a124c2bd049201bc5bd4eb5819206540bc4e6988f217da727c4bf081938fe13d8ec89c7b07141b74e2384f6165a6fec51306dd37e61da89bc9b83090c15f4cbd894e29525ebc4a107252b6e2ed85f294cb0714125488181ca2b0444048cd9d422332440c0771bf10e4e074836c8287129c4c7407781ca01dc20a84d708320e4c0a144c9860a370203bc0e5158201dc20a407b839a3ad203bc07700f6217c42983f91a4e212203dc4c9110201f4072807b09ae2b6c65e48818992039403b888117ae172c22f833b07f229946efcddf12592f5e03b8809153129962678a729103135c44088091532142c5328e3b1d69299614c88e891030cec26b83f90552202454c850b125a08ac3f88d59039a04e475a8e2314e51cf62f4851b0b99132607284c909ae01dc5328dfd11021cf4727832b086e03240378bd69bfb37f423684189bfb37f41cc8b571c7707343f84dfd89ae0cac6cd843697af1e14544816712d5299603b83f91012299453d8d27148d01de03b84148ab7145c297407780ee03947708e3e80ef03942ad8076925f34cc46d455b882a13262e984d70ab501de20a892f01ca01dc2648bd71c7639fc4f485f509420fbc49f4bd789ae0fe46db892d0aee08ac5eb8e3b1dcd2f5e19d85cb1da12b6e6fe823717ad1da62ed8a368993039426b84c91102393c773873d8b9611bc73444c989921cf22d8c5b11d6913261fc892d045636dc2bb80e509ae3adc2508e3d06922b6c77482d305a21da415784c8925f0394770892e9da703a46ab4a0b8bb22afa497c0e507f224bc26b83bb14162afc715c5d90bb6293a55fcb07157d37f619d8dfd1c5501de03b84149cdb12842f8407781ca3b840728ee307f236dc2bb8e4100ed168e1a482d280ef0fe47698e6d07f236dc2bb850b0aea08ac26b841b02aa0c640cd8d7706ca0d2413b8ee900ee04e4169860f0b453ba62e5846f029a0b82773c32f065612842c1c0c90b053b4e1fc8db70aee25643ed81cd15b63b4a771cee308292b062688ac09c9f0ce42158e4e9dcb10dc70083f09dc7039477083f9101224ba770c4d715813ad615e8eb50a512afe55f832e9a9703245c04b498a2e076420145839a9617d20b0c5d913d501de496893102c2032406783d1065612841cc8d4f16ae02740e68b490b0601da75cc39916ad19d618086749d6f34bc0e687189583187c5604eb5873203241954eb3896e270a751c4b707a138b65c08d33019212841e840e581ca38b45124e978c3236f2749c5cf0c060aa42f385cc9c7b3a8c1af4e2d901238b2505c5130a5e0eb420c49f993f2282a38fc71f082d38b671e861f1d6638b271ec0e514120fe47238a1293f3129c4fc4e2d81ca286a60dc2771d6d2fae23289fe949717642ed8a4a95a3118c2308a348eff22a460d89ea8897142c6cc879281cb112c0728ad10c32173c3bf8bfd082925ce1ce897281cb2b4422580e50c3e1dfc0d38bea81cb112c072880915262ffe43987eb15523ad4541444b88962b4440486190b9e0fe420a8bfd1d2e1dda5fec60317f9112e716844b0c3e10542698e39083223c400f817317fe1a3c2db86569c5b112c20a88f100fa38f2225c8090895377e09c822b1ab11c8e7448a6a8ceb081c749444b81ca2b441fc87231dc2112c3c28a990fe238b419d81cd045619f448e88e9027219e2225c4630b120c647718db71d720334265891d089606340a086750c0e377c2c04ee38eee29f419d84a90bea169c2ee891d0aea236c09c822b0cf13b865308a7314ce1f4c75ac4a91ccb073469747238e4621a442a8879067624b475a822b05523992072c4151c7a03945eb4e99894a28fa73ec4dd14912f5e1488bd695a320245688e7d10e60344549824d0fd539f60aa8e3d082e009401183951cfa055471e8ad11d313b6e0ad84269d3329bc549887313de118c068839d08fd2b464048ad102aa105471e860307f23a647598a991db6173c7704edb87f224ba74cc61f0c322a245398ae99a4e296a568c4151db6034475c84190e3e3b8c0688e9915a2134c5744ee38c3e3a62770c4d3083223c430b8ee30a013b6e76d83f9101221a46db85771dc21672771c01f02e53b8630c88789ccb39946ac4edd8952218276dc3f91db624b46db822b0aee3b7276fc5bf0b92154a76ec855123a167409c860f0c3e35641548eb49db720244344ed98b620af217fc2a9166e0d4c2f382ff04d20baa76bc4bf1631216625488589dab15dc2d04ecf86ca3b3c1254ae186ee100c1df8ae09da7) (ReplayFast.packedGroup 6 0x3604301833b09b62c0c20d895f10d22a5c54987e10e1a292453384dd08ca13342658405055e217c46d42af84f6178c6cc867d06ca15b40e58667156109266c086030676136c58185a3055e0d24264832d05a60a5c1158363039a09222abc0e90aad0d8e3ce87cd0fa611942f18d990a161faa157c6030676136c581885f111e0d8c14c82af06c10d8e473879d04f607341b1819513af092c037817a911f223c4aa895113ae259a3c6c50b0b65168e19d887710221e34425827b14d205f40bc806f032a2ac42d1836294d303240748b25107927ce285857093df042c088817892b70ec477647dd8fba09ec4ad49d78a16131614c84650989156e39a83e48a230e7460e4279873a2fc20b0c3491b6905060b085ed028206e6151816d86162c4a0b0c1611552275c0b6887282c30584539816d13ae21520b0c161151205b44eb886082c309e40b083b30ab5058613c8161067614445158ecf027206e2288c16d02c20cec4f78511107927be0b6846313ae20ac7708d3893af0cec288c2a3061a29a2189c1e906dd09e613c851102820cec151865702920c4c678852f08060eb469e49cb97be26e2429c3f9105f0e64216477f8cc21ac2288c161130e266c19d827902820a8c32b813912ee39244de431381e207c4165427982da3604410416d856a050413c816d1dae26f20b6c77f02c20ad40a082790a220cec0b68313175a16fc32b43138c3a3b2409c83131d262822189cc13167e04e47248a37164a032425f8315034a04c20b6c82f056a050413c833b0c06214c581816d06262b4a429c13902c20ad40a082790c3a3b243bf88531b762b32429ce4913351dfe0b082b5028209e430e8ec913de18747648dbb1826272c4eb84630efd20be19d882e8e1701240be42798a2233b413c8abf0a26214c38589f31146231a4f9c51313e631fc20086511a4e0e641b781c50cfa231263fc8a3115127ce4f984011ca52afe13c8ced0a22058463f8e23159a37ec19d8463157e27ac46f8e4902723b0c4514abf9d6a0a6455f4eb597622afe4738abf11513aa65e9852e9c47058419d885f02723a4c6fdc9d714e229ac3e98955089e15e471142798282058419d86031606186426d8dfb0bca09e45ef8c09063e12fc0278513078a0e1410685589bf7180c19d81411606136c676851102c23aec41781391d2629ac50488c7146e143c2f08dfa9d2735044e98e491401378e2df831e99db33b428848538282144c0b0833b1d261c2c42f814910a6144c749816115dd1c2e2898de30e1533b619d882f027229bc6a08a54959b272c5048a1f14522afe2008bda94cb09ec2ca4a2d87720dba501c241084d144619d85111d86228c42f88d291473b0433e485f8552195a417cec30cae100c14b8e7a8d2b15e454045118282058409c85110c3a3b245418695027220ba288c13902c21444541882f0d29214e5ef83a908e120be4ed8e4914c11a5650189c71a6a11944fb451182820cec30184db160614445438de309b604e44ac87db14c209ec678891d07f21a52385cced17bd1a56219840300de299211ac7f5046a20b2157ceb5057505060a082af10a605844178e2f107d0abe0b08141055e20ec63f882910be118c4388ef11a7119c66998802855f05040b082af107a12a433882a91bcd19c60b08c7f02823bf441e42af82c220c471788408373195c77382af05622f4a0a0cc7f028206e22d5cea9176106e60dc8a728a6708042ac41b995522a2455f89f4828305040dc4531836614c434a8c18837306e429984a9159a12a423d83990bea16ac2ec8a6b0a263ba2299c161141106e60b08a031c5e28b20a0cc7f0a66050425481b91a6619c447184011a4e2312338c4a91a6622a20dcc1b90552118c72381391a8234d452a41b98552391c09c8d4113a505065418eff1146118c69a806902aa0c644e684a50ce21c2c46982990bba0b7415c82bb037200e40a049cd9a66234a451c8a3139a34ca77fc2a91506118c4ed8d350272391e19d8656939b12944e645ad862204da299c5330a22058451284011c8d14ce0b089ca8a23058450941419a7216cc69a818d0a2202bc0a042e78802109421384eb048216b4265414182820b9c2994efd86763bf409c86569dfb2474415840110e53bee041817c9d9f24744fa8401155139262318d34803b007401283c49017100440545a98bea16a423d4b458ba2144c5a24e1583d60dda678c5170a2a3b3a13ecce519e2111413e4ced875a33b42014de389b601e470a49938bb221ba4c4c8171bc6204a4bdc97b132639244c2497b92f626244d24c7f98fe156a676c1d91d9d31fe1df83ad16923b3a13ecced19e231fc66f8caf19aa3304672819104f90396072842c949717742ec88de8ab7156c28a852e8ab7136c21b80790ab63b3a0b0ca4b07820ebc19d8161054603d416581df1d9d05865258161076a208277cc4d901d2380c0be481f903e3bde25388149deb214c253883e9de7143c2bc85709de313744244eef840a1562770c85509ba212a767c33b1afa39be0138df98292195a6bec2af0562009a505c1eb06dd1c8e06b86eb03410586505816114960ed44cd8df9076a0eec1cc84d90676180c4e18b030e4613742328d3912ed1c8e39183bb13a50e4e26c839295d3136426e8d4109ea04e46be4abf88022ba2525c4d91da505865258abf0732))) (q (q (ReplayFast.packedGroup 6 0x38e203bc0771aa50d8e3f8896b00f6135419d8aab04f629cc23e80c9096a04e42678363038a073416588788f0f01ec19d84d50c06399a17fc2ff146913162858d98896b0cec1968eb702f1112e2318bea82ef157c2bc870c828313641e8407b80f605040bb8a7c879b143c2b842e79a6622f2124c39907e505de0bb807b028208d671b8a48837303241e84177828201ec0bb8a9880f701ec1e682a30372216c3eb82a9119906e61e685cb0372136455b8235098906e625a82e7037201ec1e682a904921efc3c987cf0bba118c2254249862a092225ac1b90a1601ec1e682a905460a5c3fd88310bba29b442642e7837208d603d83cd0552273203dc3cd0b960b9c26c8ab7079a01ec11a84b505520a5c15c81cd0f2d12d611a807b02ee1fa417384d9079a172c4b3423580f60f341518177046a21c2173c07b079a0aa415181b905ce12a441b88b31d421f02173c3cd055206e403d88a8846b0aa425a407b85ce08d426c84c50a160f3415482970b9601ec42984a70f990b9e1e682a3055213141738789094e1e1a173c235098a0f3415482a302ee1fe41738de6846b08d426283cd05520a5c75587bd10a508d626283cd05520a8c0bb882d11c608d23cdc4a11a6513160bb84c50a160f34154881f0f361f2c2f18e730fa1207e26281b909b2142c1e682970b9601ea262c3cd054627521e6c3cd15062d6455f881f056a0f3426c833b098a28fc2ed8ae7150e29844d34b958a32368a5c6ceb906d92d660bb83cd15112afe1e68abf15052ba60e68526959b17746cc4abf879a207c55f81b88a67146c2994abf942609343ed4ab180ca089251bc73d004d28262368954903f0f340b68860900334c43dbc3ab06550f363db83cd197a2ac23dbc3cd1562129c250881f146e200426c8a0909b20cec3d58eed01d2256c77c83d10f6e04e422f8d34941312840e682bf16ae032450447979a661e5a558c81f079a399456287cc903f0f340b68ab1094e1e2442283cd156228dc0b68177157e0b9e28584a7103e2f5c4ad8399104a0b9c2944abf879a2ac40b6817710592ac651b816d10020cec574884a8f0f34cc3c34aa78c423b32416c4a71bca20b2534c3491d591ef625384a90f7928de1e68e37146d298603b87368ff33bd43fc4967839a101615f82b9019216bc202832a90bf21e442f87f0879b05dc4b3816d10f206e41e6813902ee350452d4a0987320db21e6c4d9067635643f8822b079a01bc5c649d78cfa1e6a4eac17710f1259e0bb8a7292ab075c0f38026928b17a4103851907b61562447c39901c9214e699879c900306e40bb888f0952214c5ff89451002307428883991056136c0728e5710ed25163e9824d10a9238e6f38d33049a1e72429c88f167a12a442988a99a66238a429c4a90676195c09c84c91a66231c4548c1d123a136c42948ad894e2802447ca091c8e04e46a08a00837305dc0a08a9902ee06e43f8456d86222b4a0dcc56d037205dc43c81cd034a19f44748b3706a60bf41158baf012915b60bb87f102ee06e42b682a910f2217e75088e88adb05dc554817710be06e419d887912d629cc0e6856d16ae27d41cc84db0cae04e448e836301ca2aaa42fc177145509360e6824d1d3e34ba400c4a91a5e307429185f68ff339943fc45a78b4e149a264c39d1b5e1324240470d96f2165411e89f28d2b03c40f382ca8cf308ac2bb8570896b34cc4004315839a2d5c23c82be85ff2e644ea417785fe05dc0a08a7c85ff05dc5418177062a0bfc25a431582ee0cec18a8679055213165308a3f13b6119420084c48cf305dc25acd8109690c560bb8d810629168e19d8df8862b0cec26d84b50552180c581895914c21f6c51f831508ca13166ef84ce896b1f6c4698ea110c10c564308a87039a0d8a124cea11159067e34a8a8682ef050412482ff033e360418c815506b629245338a9310d2236c23284dd05322ec45478d410bca05dc5df8a1a833f168c124819f09b212d20cfc2ff06760c641ad8155033e29bc52a8a251a8213740bb419f8c3a0d6c0aa850b0e1a19e418a81a506f209dc262846316b234e409c81770f9a274c0e684db13ad05de2518b2509ea13cc0bb8181014e067a262ca01098a22e2386c50b0cf2137476b89948cf328dc4638c0b1411168e124833b1b02212c43988551dc2119469c882b1a82136c0d28a69099b04e40bc44b5977e16f42ab439389462e62169c4db160509260a0824905a6299c4f18a93172a2922169c2490726360416985a3099a12d44398aa7039a186433e8eb111c512d62008e9d1a4e394c500884b0c32073433e88c50bce12d44ca46678c323aba2d1c33b1056274c3dd81cd1a8219f409c885f115115b62008e9c899303240e282ca872709246c084c905a60e4c3dd84cd8fd62e543e64393867609ec266839310e629540e68d41048a19f409c822b0cf2238a1c9c4011a4e194474e839907262802266c82b13a607346a08d230cfa04e4115867911510b4e6c082d30fa513264a2895112aa2e544b3442f861a0c6a1b1c3f904f6092c0378b57073210ba169c855039a19f4169424986c605041248139149235045334405873214a21b1c24902720d8c3e68d410fa50d8e6c0836310aa35044254363839a19f41698d41118a179c182831b097e2652169c8c7055f179c182831b097e266a124c2490282) (ReplayFast.packedGroup 6 0x131e2638c829817064424b8a0497ff111c36d4bf988820e041e94beb89da061c6ee4bd786fa2ebe23c83a0974b07141114b9181520d92339c449036219ca559c4d915652e3e09d8d40971b13640748ea296b30a7c1a582d8964f27cc0e2822b04ad2c461da8bde903f0d1440f40e5867a03922abc4d90aad1cde26b873694c30cdc53043058bce186c1828ba487fb01b41fe487b8c462c9a339c5430ce6365a32ac183140915062a08d550caa0054001887a95ff37041b24af390e22c5a578c29103c208a2570c1e518112ade1a18b1094df14bc5a48bd2941701341e24981820a0a9c1634809896636b2296c513171d0f8615682ab0a2625145e98a0b10bd085e731898080b7016c063c34503d20c2c454405b80b6031c1a3807d03ca396a063c82d00b6136c06383bb1da5031e10b852f0a2a17242e38b4900b62adc01380d912f60f84063810317be2bca288ca551506137453743e181b2136c21b8377017a05ac2608510842f25ec10b427d82060bba10bc05b04fa14b41d68ae101b2144c2e485c7042e031c0818af2842f016c13e852d075a2b8428985bb0b9202f45798301042d0ba61a5835e84fb016c55b8b49075a009c06c840300f608e4260897b10122bc418081030de204cc1f0820f04320ba413e4af192ce270a55bc3bf1c29016e02d8347052237fc73a47fb8a261bc62f482071da1175e28a83af0a5d120e093817e837f0ddc2018515078905d62c2828d0b41016e1468b4900b6183c2d2405b8ba2016c26c828d0b4a181449e8d3102ea0ddc297832b0b9216ec07081be82eb016c49e83af10a60a3402d83af16b2174426c85a50c0a24f404184a10906121c77d817f0272049c3fd82290a5a05d42eb85f50de124f61e08e1483b3145c0ec81ff0556070a0bacef9004e34c46b6405b80b60a342e88aef1c2a0ddc29781750b8216ec2e48301037e040c10bc20305dd05d60e28175042d14462888130842f2e4410b48ed829e2cfc096405b80b620b630f8dd88de32334416454d894a2652159c54d0b99085e4e18d2f1bcd016e159805b1c062bc4180897b09822adc3da405b8566380c130805b03d614b410c820b042e0f1457f8385098225ec6778cdf18d230dc6728caf088214f404b865c80b705542e884030b8217242dd86f10086016a159cd5f15de2d642e888ed127a0d645d7852d03b22bfc15980350b9a175c4bd8b8c975f174420185c10b9216ec3788043044609c42d0493d8c421692476cd5f16b21744701893d038a07ac29681d90432085c5c883c515fe0acc2b483850d0217ac29b84c118d2339466f8c3719d20274476493d981225ec49e4b998bd2156202dc4c1060225ec634805b1982090464b4b91931219f444e4b8d8bea270a5acc5d1168f213403d4af390d6270a0a9c46f02a527564ea896a95e309846ff4ae785422d1a4b4c297058d07e64b481f8909b180c19d884c959b0ebc236832a957f183c0bf4ab79982335411f8c688d8b00dc3624a6d837a08e2530c2a3058d294e1168244946b08b44b24a09870e009a47ac8fb095223d2502c0ad01fd233646687f093ab24cc1a588e882930524063811302f122764488895095222724e6c5e910be17324b3cd33113d24f64dc8e89138524de1c28870926b25ec2fa48e785de03042e648e3845a2412466caa9045a24ca454c4030b920b1206fc0df004d223e3d684a90f5121c615282a7004d21ae52585f490bf0aac42f42e984e60ba4013485f855a009a42dcceb09de3242174c10305d1214e26c8d31004e03841e8484d89aa2bca41bc15302f920b6499896510f120ae03e8b9080b730dc02d8c68903f039c16648018b960baa05dc93d126a12a449b40b9817202ec2e647fb89b235441e847cd9c5617ca338cadb1401132626a86231ad101de338807b099201dc2fb80770aca1f342fa47f98bea1f5e2ee88e68fa32cfc0bc47bb8ac2159443544c9834e01ec30f84d50a0901de3c38aa900ee1e1c264867100f6135443c8e3b171a13243c388791c76371a34ac1a70a0919c603d84b300ed168e1c283e08a23086c09744c980ee14442d1807b05460cec07a82cb09aa13ec264817f008e020a2d1c2a3067603d4165807b0b4628246d64511867601ec2e984d50c06185a264c2a3067603d416585a300f6135434a81d71002255217fc4631409093603d862303520cec17f40e5860e2b4a03bc0e500ee180c03d84d50b6e0cec579407781ca0aa41518077049a39946998e570f31093672b867081cb1f5c03b80e50ff21f42072c7d700ee1fec07287d30a221eec03d84c90fa613544478c1c81cb01dc3eb87fb0992207c2888c1d07320934415807b09aa039240fc0770fae1fec2648e6510a9132603d861f067617545fe84c90bea176c4e947fb8fae1fe43e380771cca20f23fcc07b0c3e0cec26a86030baa185a3f7c50b15991f5e03b816d0fae395c03b45a78b4e17c23ebc8771cca1fba3e8c8731cca1faa3e7c95505891f362ed8a588f83027c2714797873a25d23c9c4bb15e101de03b879305520a8c42f479380f616fc30d84bd1ad51e263f681cd10e90d8e5298b9913d90bfe1a98bf880ef01dc3c38a2b05fe14444fa40778f0e0d8c03b44b580ca12ec1fb436380f6188c0d484d506a2270a03bcaa900f6180c52d8a2b08c20d8c30f8bf700ee01ec26a8e4702d6)) (q (ReplayFast.packedGroup 6 0x4043438017189a098c6248261189606d471d823380460f92080c0bd1886005c626826518a20984625831d04c631240da80231bb608cc2b58e9c802f040462a80171892008c10283e48203005c62481011846014405e8c4304de31440508ea300d211245f2869f050a0d746a6428581420a1462f4101817a310c00b8c4904de31441348c4b063a31440928c4506ba0284080820f188d005e6cb805501423a8c05e8c4300d22f9434f8eaf18a2005c6118125188a37542c68c5e802f3a8c02a80bd188601a46fa802317e6005c62a4bf387ca14dc5f94eaf814219bc62f4ea3817a310c0c68c5c9d3f062c01183d50883110474ec41918ad3a4e1f28c548aa314ec62f45498a9215442e645479cd63162159c547056535366a68c449cf7061c6a1445d8d72314c22e8c5508761b6c24a8c5c88bb13c47358c5f0b221a6422e4e739cd6315c63d843908a9045608a8c409cd7028c0538e6a814302940508e6b988a04946114e678146399621e8b009cc7084462742858b1a0a12340c0a3160111c62a783e485cb0b942e68681018234c42384e57842a313a6a1c43d1a85365e21f8c589a9b04446274b4b887a317258acb1503f51bf63408b4a8a7b14f462f46dd8146138a092c125189d0876626821d189d150e054859108b5001e0038c5e850708f414143d580d6353200bc543089237ac31b83d5002e365a337c53b0cde01ac36e466f8cde06d436ec26b18951ade10d8c4e8003000400786fc8d33106c6ad46339c3a308a003c5390b1e10ec00383d50d6e181c2c040078b1e14e421d80070dba1602003c017000e163c0548633050614e41b4863709c60b5c6118c49041e311c11e8269189518ce29c858f08761a6431985809ca710ec62c4e3b9b2e315208ac115189d258e148875a9257258c495834b11bd249e46d895f0696249a4acc94b12b212a44b549498fe21ef63de87da8e77252439d80d1101d388e26d842c98f7388c63d842118b1388e211841d18ad30060518c0119c92d061be8b409b4b10ec6d24e21809a03e2672c41d19c91a5e0518c0108b5115e34b84569c3700541e9414b8186052a6fdc8b9121e0d2c4a54917922e23141a589509b7f18646df42e985d224126fcc9550591377e14a82288f2713540d387929b8f39ec6044d63840e089a5c3c065170d356617c8aec98670d2c5b44c29840e08925c3c4b7076a0fda583c3b5160e2e1a57ac4d1095e2bd2612c4af1b592db62878579045a15c25a8c60f063d08fe11f8c25047a30a211fc23f048230ca432c60f1be50f7e1ef843290c7078440f484989ae0eec6b18aea8f770f047104761810209723aec51703ba2baa3adc34303c2095a14ec29d01960aea3a0c59116d916be2d7883a8e07182c2d247018f76218c2b188648d4b17442ea88190ac2206a2d7c39d105106de05180a1178506c60d881b7057114fe2d782b8825f017c29f8bf881a7034c09785cf0ba617544bd8979102a069c0688740825f1284308860b0b9e174c282897a81a7034c097450d8d5e1a92097c0650192128409b8301025e1d6c5b6850d02ae2cfc5a8450d8eb6019456c802d00be190c2fe875b16da2b6406484a1026e0c0409785d31ab22cfc3b0874f16a212a40c08ddc81a7173c3ae80650eb617442ea8a3f109211e42548de50e021c0c52380cd01a614ac29281c90a1a130c31f805f15b121263ad85cf0ba627fc5f08301170622aa3aec06509421d741fb48458146386a3aec1a709d201943ad8ad9005a017c32185ff09560e643ae47618b9e1754424475d8eb61744422875d17e21d82422c5d10baa03444218bf1108937160d5856c9b830c045f048499092173c2e989ff01a21d926d1c76f01a228425ebc97d0ac225fa2d6c1a50b5928f60e289608eb71d6c2e78a5a84070a3410182268eb71284308860b0b9e174c2ea8bd70eb625ec40a80d10d2a1d023adc0c917ae12a425086110c26182c4fb8065147a04dc0978301167e05e41a8875a947b17445eb84a90baa28f42b28b731086069c068875c947b28f442381a701a21d8a6accd59026e04bc1808b3e97af174c50044fd8c22182c27e49f78c163762420c03b17ad1d6e2e985d50eb6210406889f6964f09dc5934be9839a2fa26c0c4d707760cba617c051185d30c605080a5015230c2617c05300ae30ba6b8c4b306d91c8e05681830e4531fe26c8c7e9adb00fc0414d6b809a0cba6b4c4d90655357e17b86e69ab3184c3088178900316f44004ce78a7a339a479c22d11e6100447c4d5185f633e61038220996f135c1b6468580561a12059c0b301fd32662ee85db1125325600d8c94820306cc11e8100992b008c1e346278c4e194a546ca8d0a7a32642918cf8951b32542918cb68d77029c35d4a1594ea28542548a8c99e30e341f24ce792320f54008c011002e19ba16ec05300aa0b72359cd7119cd063e16e818f00a61aca676c0ef05991a76050869d09c533a60d283410ad9339621c84568dd30c340f48ce5058a183c374840299cb172420142d986160b6266fc871004e036c1634cd59a62325a660c337059532f6268861f1b89169e2b285a6992f03bc25b833285b307a45a48d3f08060b241c5804d01b6009a0c7c2d905ba063c07f4ae78baa2b9a63fcd31065d30de19e8c3698d339ac3a842f585ea362261bc2f50dcd2c9e2858b270a4d) (ReplayFast.packedGroup 6 0x33525f9c2a516192fae26c836c97cb3474686856b19992f0613882630b411c3e38787e296cb13044bd8cee96b730241e4406b80d601a4642401789de005a0accc8f18d605646434b4f86720b425a5c06b00ce01b46334b43895e2cae268836c961734c41954b0187b63b7a578ca3706652a1618480948097012c710836e94af27f45428a570946289a000c4e30d7a00b40004aeb86862f02573c26904d60baa346c4970165005e21c80a7002e1a32193c3270295026e139809a95bf13744ca483d9096129441e458d9a3e163466b47ed95462aac2af8a988fcb1f943f6855f0fbd2b760358df4957f172c236846f12aa07b255dc5bf0b921552219c4331c8610b23b8c4b31be236b23abc4af15ad197625b81fa84b30d246bb41658192096403781648467185411940f98ee212a43ab40a5814a197200fc023003e03e23b4c7690be50c8619183210166370c70840bf817e0412537c5e311d128de06e80ed004d28b60188546936f029c6d244b189a212c2375c4b70dd51b6e21d86da82570d0c09547b789ae1eda431c30b10c526b624a8bfe82d305a422e49418b7217042c3855913d209cc01a48e7855a239a43dc4b310f524a626983508e7b0aac39e44e189c228120c4c275086502ce0c480b2923312946b047d18ac226ca3d0c463183a2cac265478387ee1a841fa4711897e36fa375c0ed076e0cca36bc209038512c625883d08afb15f436b83d08dcb0e9c19746dd89662aca266c0c909991b4e13a842c8d6f144c575469b897a0c5c24546938ba2185a348c271044d0dd62e983748cdf2a8c5558579155119b61d9852e8cd7135c197465d80d624a231bc2c50b7e0bca313c44f0b3114fe01b83a10c4e01d2293c53f0a4d18ce08085548c0f270c2c1c583134d166e2b289c28a8310ec2a04581830606822a8c59b0c2d153e2e482ad05563aa2222c3b306ed0046222801088430134369409388461084684408f89561b2432586af0cf60f4c049808f0341152e1a5893e8a8f2fac31487c08a8b1aec37586a28a7b0c2c26880ef07a214ee2e5846d08de37e2272c26d04e60b42248c2a115ce28da22ec0b70299112602280808883378c163440b804a08e21eccac906dd0f5630f8d3686eb187c585435d94de2d245648bd31c290be61de8d9485eb0cf44a042d58a2628b2165c2a105f203ac1644285868e05e2141c34303c2357a119ce45086d08763f687d9089e1ee210dc4dd14b1085630a837283f70ec465b41f786162bc20f6c345157506ee3e8812c825707b407b82ca824b183421641018b9216ec17540fd887a064c31a40c386820dd2050c60d157d024605386e480530cf417a401186fe2d3a007c9ad16b626dc4df400785463302002c4ef09c90006000800506ba3102002cc59088200a462a80071892003c6118011020a0b3c048863d1bae12440fb81fb1896001429b8cf10d42315c629826d02023182048c00f1846112407e40018186312c22080fd000e31240078c23014201440488df504da31840928537000104960038c490aa21c42061c44101fa003c61180a100a201ac6fa8091801e308c06180fc8053316407e80071892003c61180a1087614f432e400784e2318407e8c590b1e10fc1348c4b00d609bc62880a1001e308c0928c470376001c62a8c5d001e308c02880110326399431a80290d7e0242092c06b00a200bc11e81b309c618f432286910d3e2d0c60c828305020d342bd8634822b00c460040fd989a03f462f410198f630041bf86dd0af218f4318840a81fb040407e853b04ce318207ec10104c2312c2a38e111bae18f400786328123009c1c2838d18a6339462b400f843a316422e81150142317c0928c450306003c62a843b19cd003e07e800f024a31140c1805518be16440508d4318b9003e62f806d0122003c62b838d0a861b0431b869b05ad03f635b8125188a13c462d81f504ee04ac11040c588761a4a061c0a10d11005e0c38b648023030c62a8e5318ba00446248017188206447318c4d189e028410a820d1846311c01782848023151c00b8c410322030c62a849d0a7a246400883d88187005c620805315be2b741198537088203f4624854f18c2317c0618c4300d206242a38be50c0e398c626858d0b01030e06180c50a9103f610d8c23046614dc07e801718820b541ea8c51011a09ac6258e111bae30521eac017188203f416a8c51046614dc220826504d6313462580a107a9086e07e8017188219ac22e82330882005c6208125188a060c62c8e6b0a6e2b7c56e8c4f0436311c62f8c210cde01a46308c430a9615146b7466b98a20b5422ece57189111065a58c58850b09a4625806b160103f601183dd01fa3554321844118460a14626844981423872220c0fd0cda18ac09283e907d6311462c8c5318b613c4739845d050a313207ec017188203f41aec19118b903f600b8c41015603f2142c017188202ac133826304ca09846308c4918a2312c62f853b1b6636e433587a08203398c624401780460404749801718c209c4624826d189606d4142853d05ad0a1600b8c6104e2312402a80bd1886099c62680a11d4601a40118637088237d2080c01718c209c4624826d1896099c62680a104e6314405e8c43018202fc56f8add0a6e1e0c74f8c54802f005c626826104c6312c62481010d0e0a1429b8e10850b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c031835d02060c040328ecb00ba06b409a81458942211a02ec00b00c60d7400d8b49028a153c2e88bdf0bd23024103820f0822301c1f3805d0c65127e1da8eec88e330746b0883f1cee1d6202ec60500ba1692107c3e9041e301a1b3c8ad142502e605c8132828b0d7433685150b76111403283011c3209f410584710b41002e0318b490bda016c1808ecb028a175c49e8a37004e040c1b384a100150d9e0d681308017002c42341458bda0512165c99f0e8e25fc718881a83e307c416542e58bae14bc2e3851715e10b7e1d6852e828b002c4bd8846803b175c1dd8d5d0a5e145c51b400b8bda018c02d8bdf18121bc402785130bd2002c2eb8ed110be082424f80271a6228dc1b381448017013c28985e90ba200741e28aef098225ec1c28c07041e002c5a2865f05ca0b7c09946f180c62f7c28983ad0de1018e62a89cd00c62a2c4d84c5580c627342b08a8b13712aee5e68d6d07ed2a2e25d86a19ae61a8456b41b98bb23a242d982bb0942117c0dc4a5f99e23b924eec9dd15151d7e717875e939b297c53e8a5f139a17646c68a4895430e9c4294a5f8ac227360318a4f1c6e2a02423ce2b0be9166e25b8d728287050c4d041db8eee1f8403889e2825704ac0ed449f8ba634c44e643cf876e0fdc020836c86af0f3c24f40f786ae0baa071c0f701c516161c283dc86ab135c2368d31146e0ef41b642ad8a36171c28c8a3707a1080e6b583d080c70ab42c2835504060ab42c28063127d161610385e9176a161455d40638602081c2f4827d0692166c0318b950b0a1552101c2030559166e6c78d6284070c040328202855b166c2b282ad0ac22a8239ac85d1c6e211a37ec46514bd18ce032830104fa089437e80270e6a0fca071c0e3004d166e54b8563151e0ab62f682ad0b3512462f48207060209f42ea8c4509210ab6103830100ca358c2f4826504ce18ca13ec2ad04f908d611a8a7c98a7019407484b70b590bf617e8c5180ca0a2c6b14c4f894e291249ac2a1005224d405a82ee989707fc0eb8224988b079c165493592aa30da482c399089e2cea3f7c31117451a561518307156d14f64e18323913e311419189b10a7a026c41082931d421ed229ec5dd126a26c44c3899508c206ac07288210fde26f2191c6950a96312c44f89050e9624fc1918d77134d0c8e49f874b1a6612841b083230a7a055c5c08820989b3b1439f498b931625f2625c54d12cd1a5634a8ce918892e6e26a81a71c711a56622889f17361a543038d32989325ec6994b9b913e24144d88987173624fa623c34700fa136c0bd4b9b97360b6a34ac61f0d292afe55f83d09747188c5d14c45938630662cd8c188a9b15344c3459b9362166c4e0488989aa069c0bc8da70261152e622854b111123ae4fd85f48a9731142a588ea988b24141a5889e9887206c75087b09883205c71b88149847267c71b898c984312cc29e4c1b873203246ab409b81de026a60ccc990be530060cd8d4f0b220d925ffc0ef1ab120de26c83d108de20da5f9c39917d52f0626e84f683b7076c6984bbf9c6e264247ec8fd133d2e7e1008c0284bb0d1c12e4b7784ce1a4234ac4d909661a52593c99d1b522dda586c2a306162ada565c67d17020714064856d18362cca212c401084a2fc24c7ce37131d1eb63d68e370f5525b671b896c920703446c548f591ea240a553ce07133926d609c822b12c926be0e6852684bb01f412e4595964e1652190cacb0be50b6e14f834b0bba2d64717832105b5262e252898a884b36dc2c58424930b128460e4937872626523cbc9850f2e26ba47ec9b50ca225c247dc0db0f9d19ae1d5866a91f317a41f240df81e2037a47bc37d074121f63118b9e8f5f188c1a08e0c83db03d40f685cb07a11c2e2e58dac8dd710ec1e945a781ea2faa2b6c34700fa097a046c08d09c515660738a608aa7061c0d044f581ea0d146b485cb058d1236026870a8137026c25c84b706220cf427a848d0ab2154c4e085651361156604d8311067a0a545698127040a089a27ac4f50aa7026c25c8eb289eb0c4404d84b7067a362464c8e6d013512360078bc1052a15b4093822682ef19bc68e409b81de0bd458685cb0666013c49b83d10c1a0c241538809091a16fc5df833d17e61bac01383af09ea17e404d8aeb073207142e485bf02ee0dc41058559133a003c2954177852e0d244d08b690f59026e184833d05ea16fc306804f126e17e42e4829715d6026c2d383490aa605da2d3c28b06e105de0078cef094e050c2d387ab131a05dc4c845a793562da43d7409b84ce026a27ac33d061213d4553827315f113d618485bf05ea0714153804f126e0e642e4833d1b1213d40078559041e041409944f58a5626ba246c87b161a16fc5df85cb061212342d38c97120603bc17a81e906122c342e585a70666128464b88fb091a0cf447c887d11fa23dc2b284dd120213d40ca856c90fb12342e58c9701de172c19984a11b9223da2d3c0ef05ea013c58682a717e6169c0138309091a0e9c1d788fc8b4f23ec184848d067a2c342df8bbf0b962fcc2d386eb1205169e07782f5009e0c242468b0d054e2fcc01383a70b4e129c47b45a786121234077833d05ea3624586804f126e07141d3887d0bba169c2f889010ac22a9c47f82731dbd23ee5f98309091a2c342e5833d11f61bae3758cdf074e) (q (ReplayFast.packedGroup 6 0x1c5458018800f00640038b870032001c23a81ad02ea153c23a8019000e0ac40058a4b05ba15840ed8a930fc2257c53e877710d2143c0cd829906ca058c33e8a67047a08bc6e542dd82ea153c00c800705622a3c4f5877b05ba21ba2a7c00b11b6158446f42b189ae0ec452f8736800f05d400c800b0a9e11c407c834b0d260d7400383670952389c43040078562001a349c6070ac2187e5b98a1a8c0f287c2548a80800f0cdc0f48657016e001a2f7c8591069175e46584a91161153e00585ed08ea11c407c834b129225641918d77150634a4491447580320194188846a88e3002c0ba886a88d70a5411382711b410c9e1938b09058d119e07a8abe882f2fac701883687c303d41a284f5058e03c61db83a710e1037e07881e703ae037a1a5c8d3095222e2078c3450e260b34078887081bf0d1406f8871058d0c8e1a58dfb0952248a0d6c30b00ca03bc25b81ad026d0c562ee82e5907a17d216ecea10532177469982bb0942032406580cf0572072429085b308be36b457d87db0fd61f4c71b818f8802119c0c786b312590b664648e371179085e1888bbc837327a41f841498762153c39b4019803201dc18a40bb8bea176c2ee88be80ef07a420185c905b100761a381488033181c00c83e100ee002c2f68c19003a07941bb83bb073238142e382170372158c5df80bb134506e64d989711c5a134447e84011331007603b80190372181c1f084d9042e002c2f6801d183106e603b81b909a2181c00c83e1042e0b942b182cb137506e63038019042e308c2b18c588033006403b86071036158440c893d169234c42eb81031882006603b86070bda006426c805b05ba0c8c14c89b90a1e06e2191c00b112e158444c42cb85322ec422f8e2c803301dc00c82cb062b181c18a89b885bb181c3e889aa80330c8c03b801909a211c400ece2d0b8e228a00cc019131e268200cc01d08e20a6403b83230bae0b942ec84731a660aec5d884a1019202c422f82dd0cfa0f441998039082e18341cc8bcd0e3a2d2c23a87ad038e00645018dca803310041ff8997003238dc235447592da25ba238c0770646175c49e8b491a62040c0058892803b0074191c2e5062b15844d842e580ee181c00589b30f621d1c2f7831512e20c8c250899905ca10041cc8e8e8647181c0058d3311310c560058607003a17ba165c2cb0522219470481e5081e097a165c3bb1c1102ee2688e2c803b007403bc0770176158c4e040bb8c0e26e203bc0770c0e17b405d8315059625fc2b0805b12f90c5600585ed00b60c8c42682910e050b2e2f6805b0c0e002c2f68a4b0596158444b8aa71a650b2e57b899e817701dc00585ed017622446f9861f189102ee03b8e8500ee181c2f682cb0ac22c9c704839912f611c203bc607017611d403d80770d4a21341f0407780ee181c18a8895094a26342b18990862b02ec23a807b09aa0cec30186070c3e1a4c5eb80bb0c0611d403d84d50676187c349831500ed17be44c8c43135111d603b872500ee17bc005898708ea1e3c38b8e270e8901de30380771d12206a03bc60700ee34cc10b40778176180c3a4807b0676135403b861f0d2626c23a4c60700163a2444c897f1c4e1d1a319cd3311b902ee05d89670c661c9640984a5102918ce25086070e4a085c3198299112a383c3a484c9111e158c3d989bb130624ea447c9b30f62260c49c47498e8e158c3a447258bde002c2f6832300b6261c23ac725038a0ddc20183990a0e37b423a82b70b6518ce480856311fd085e00588990ac6226a05dc607001617b44b3888f1312227447a82170c66260c05d8ce9112a39842548563133d260e14c8c328c6708b42f689890016227414c8c4d05962da470785630a1e0d2c4c185710c6602ea44ac97f0ac6260a319c57715f1181e3198ae10c0d224e44a8e371125181e00589cb0c66227c2ee85ed18320c8c19c860306ea181c2fa4acd89b203d456681ed07a211bc69e4c59934634cc25389908c67316460481e91396316460481c518ba18cc62d4c5d8016227a62dc67d1881316662c89cb184226c40058c5b113d316600585ed0646272c4b38c59136235d462dc7b51d42208262cc00b1a49315e71b88c098ab002c3fc4bb583d233b2578ce7d14cd18ce5ef83c10bae2d2431945a99a5e07142d44aef9d1a3022392ce0b0cfa1c924b3c00b12cd2a6e0688ed91c4916a62d48dfc939b11ec240846101a21fda2d4c3990b51272e2a687f3801623aa18ac9b1137a0c543da47a99a66235a38bc78f1d421ea471387168f1f1fcc392889711223af43c748ad823e048c1b947b38ac61eca40ec8651ce91fee133822687c320742b1881a80c70ddc456832e80170f840318b870016158c1f0806313960ebc3fd89b89397018c00585631395002e1f08063170e002a456c46d08de197a41fc065096e0fda005c00b13810f8641f88ad0ac6287c03183e1130d20fe4568563107e38ac54d8a4e907f018c7758267107d0f8677585e9040e09cc1f08bb4908f135442348ad801628a40058e2f14b1211e3118d668ab7156c1f8483f8bd2081c6038513060209f411087598cbe0e1429746f19812197e5a481eb004d18ce69881028a9f27a41f741459b1218545854103946e2022005c82d0015017630f85f88017153c031800b00ba0d740328301020603640a281328a9f) (ReplayFast.packedGroup 6 0x84400c84bb00161f5c043806503c6063a0fac30b066e23ec53041e3861606ac43f418f80320194185814f031e14cc12481e31442251c0fa87c31a5208bc48541f5861607845868225121607d45ac4249803201941858537029e002c25288c114a2253c16d8913045f29840e080db038a25545ab83db0491063e0a78019001608bc0c780fb95c63584064839902660fcc07d8356845f34cc4604211810e14b41b341d5829e27f419141c783ce03ac17a4087803202c40e38087160e002c25a8399062a1fd448c87f6838f021c0e3856510d1071e043814f10ed021e0ea81c70aca158c04380b1003213440a7800b0bda2c1c3ab8db10ee623541cc83b1170238b44ef845f14c6277476d8d3483ab02c400c8087095e071c2b28b0709a20f3c00588db003212bc26882ad1c5a16f4698867d040207142aa826d1805071e0ea80b1010e053c00c8b07038e15820eac087003202c4583814f095e13441e78757074e0e64005859b0206071e14c800b029e006458387d709a238b422f867d0b66148454b4103895e134415687d70ba6238446b850b16ae07140e68799038e0aec15882970c0607540818549046e070a0eac22f1a61071e06482b717923092043c087038e158c50f85630162006425a875f03970e6474041c78016053c3eb8087038e072c713877d0ef20a642d585f48397053c51441c7803202c425a83990016053c45a8e810e5d021e16b82d503aa2b8400c8e5f0422021c058800b038e2bbc39241c7803212d41cc80651cbe2b8429b8e8115de002c37686ef116622843c880711d1e2cec1ff858b0b22114c1258247053a072c0e386b3169a309c1388c2c85af0064058800b096a0e6416b8d3305b90b5e0ea800b0a6e1c7216ac1d515c2006472f851f0a6e02c40a7800b0ace1b6425a839905aa1d4c717876285ab0a7474088b50df2288437d89c90f862e0433e8e8f019e071c1ff84c2842307ac16a418f9a66078a058c019031e2e1c108818f0162159400c8857107e210c1d884a7104e2ea426e884e8423063c00c8b87001600640c780b10aca0b64058856504221dac10884a100160064058856505ae0eca1e5c4a709422b5c39b8905139d0ece46489d914ee2e0452e8ad7080228e41cc8465084e056c26742d78422128425380b10aca006456b8a43139e0e6411fc651080228ba108c00b0032063c05885651c5211c4108828f010a34cc4648795114a01c422784b718e908462b28019001634cc46488a5089e12dc03283110d2216320c7c0b10ac6002c0c782110ffe17742f785f4842302c40c785650032002c11f8e5f042108fe0c783670e56063c058801907961a92108ce591065063e05885650ac600642f68211047e063c2ee85f5094228541d98ad6847f084400c8e5f08e908460588563001611d4108823f0bba0a642fa89f90952383c3b6423f91621cb42eb86e4842311d4058856300322b840c782991a66128455d83cb0b82283437a87510dee271c3df80710cfa2e040e28039038e032c6fe839900ca3a3c59d83ff0b22114c29a8247169a36e4615823f05ae084461345c19c1e31a21e5cae1094e12a425087bd0e9e27144828ad685bb1c9c6b08728831f02c423a85630e0505d60ba8d328163006405883cb076a0b740a7818f00310b7616e801901620f2c1da866d0c650b7605883cb00320ed46fe81c5029e002c30f8d2e831f34ac56b40b1829e1cd4058814f0ac20b7469940b18032170405883b1031d19b62508ad6831f20fc00c40b18cda1a4c0a78d33053217745c0867d039e072429085b30dfa02c414c85dd0a6e053c0c746fd894e1bf20c7ca5113a21bfc0c78a328d27053c00588cf029e002c62b466d829e002c34946338016053c744863285b319b416c47379af21f5230fc3b51d8e187a395c00b1bcd1c9639384a50e511c7669986e5158a22aa352cedd10610f2e0a7800b07961a9440143cb829e002c1e589fd1a65158600588d70ac2237238bc1491a651c0e00588b90e6603443728ae3095222ea372c9cd01a22a6c1cc8ae3038a37f445f46a590722dbc42e43cb919e0f2c45a466d9a66128433646938ab61ea2336cd4b03f50cfe19f828f0fdd187e46784a7118111d60a781750b8215940058d3308e917060a7817506450b7616e85610ab511c62b2800b08e1156e6278a788a9f3a9c4574533942e12945224475919222bc3fe8e310e5511c62fa85dd1192222c600872a879738c43974367829e002c0ba83230aca24ba191c14f18a90b7652684a714fd0b2e2de85331a610ac615d8bd50532220a117c237173d07560a787f303aa28a42b28a1a83c7002c45a8565115d075600584a5107a2314713876682eb27f42b2861e829f053c0038019052221942d281750c1a078c0ea8d3103b712dc1e884b70dca28da0bace7902c709a412b414f800e1fcc742814986ce12a474c40bd87ea0fdc1ed83ca800f006400387930032001c0a4849f02c617445a38175001617b41ae8ce900360364041886b09420d2c4ac832306c206546fb80bd029d058e00c81490ba205d41d9866d0b8217242dd80650ab5052600380190f2600640ba854f000e076c26c807b08e212840a4822f02c6158454982cb10d1058e0b187e6845f0d1407a841683b7001c0ba801908e21e4c34941b9874a06e47114163951e3a84437400782ea))) (q (q (ReplayFast.packedGroup 6 0xc561ed83f4826304c40ac430f800e0194183846a861329cc52d8a890f0a2e3c49942f9823e0a2c54242f5870e0fc2175caa913ea28ac6d78a9885cb027c3378d20858315e454742738abe159455141318262078c2af8af083c729ac26e8a4e82632a042af8a7c813f2a2453984dd14b500a65548db71531001e04f82e5060e027c00380290f5e086440f4029800e09cc0738307000e0cf401482c7054e06940828130813f001c0f1861d013d03ce07984f483c7078c00382730c46027a139c09b098107ce05f84670785078e003813381ce16b2072c9bf12ea113c4d240bf89b2136c1e1409f834a039c05f40078136027c19e8309000e0bac1848621067a08641b882730b41001e184809f1bbe027c0998309067a0b0455b8dc501ca047c0f9897b03c6001c4e141338612188419e82c70b7e367c05f81ab098204ca05fc309067a02fc1b942eb859a046c56941339b1204ca173cc9318ca090465042e586120cf42038ba7024216fc58d409f813e26f2099c9810265078e1838cee813f027c19e830903c60b94166811b05162a14137822085cb0c2400c85ed067a08645d18b6485630eb457e41e3813e0c2419e82e50dce0b9c0f184a105610b9e184833d0dce00642f6897b1b990b960f4809f038a0c2400c82e519de2de44c542e5813e0cf418485ed098209ae1458ba2813f0d6c04f421b93362b7c4d340bf858e02fc09641c19b562702079c487075603ca0dacceb19c615ac65f415982b22a1a0cfc5c9072d027e04f819f1385068e568847c833f0cf41848ba30c460c1425e86370432078a04fc9c30612101c3a58dbb013d056610d8a70813f161c0ac819f0c3a0c2419e8ba70b7e279c163811f024204341bc8c9118723204129809f030631b434281a282b3161c30e8309067a056424781c1023e0484456837904a6082c13589c11b5633dc65a8cc5187231b40da802b0e0e0f8c67041598c3a0c2419e89c105ca161c30e8309067a0c9c5d385bf13ce0b1c08f837904a605646d5885a85cb22b422042e38bca0c3a023c8490776135c21b804716161d7403f42df97de17c216ec0811cb505ce16282c90c1e03ac6a4817312510b6e1cc842885b321241dd875d03de2c2a16bc06503710ade23482b685ab286c2528a4885970a9c152836f075a0efc01342b792a614c449641f78eba0d546c040fb80ca07da079c0fb058d02ee2ed80ba81c303cc0708ac8856306b443542ad846e300a14eca4b0be103ee2e580fa83eb0a8c0fa427d85ee312a12fc5db14dd001621e8004845f029c117424b813e150204dc33d013507b626c81ec8493145416f40bf85c602fa11fc46d0f6d02460c38090800b061c002422f88761b7a0a3c0e7010d026e1838bb5013502561858aeb03c20a3c0a3826904d6087c08d80948423019425d83db074a0fca100c205050e087a0eac28704bd06ee143856c835b036415085e905ee053e10382eb05de053c6ac82650212087a0a7c2f7054217a410382eb166a09f4622849112aa2e541c782730ab904ee2f68c18826f079c02682cc8207172c3db80fa81c7038c4aa82cc81f70a9407182f910e1008618588710041036600c89fb0be502ee00c85f2816307941478228810f053c26d80b080c71a5403d40198016040c2b18063035a00644588e2f117d006600c80bb010e06b407d800b026e03641ae40bb835a040c2b18063001604ec2eb80ba8277002c0d68063010e06ec1a5813a837700640c78086835b021c5c380188277002c2fa8ac5100e16a4455408780c6040c005856511b5018e2ee85f5035a006409d80871dda0edc5c68d310b8e16f41cc806312b606ec08185630aca084453a82010aaa15dc0ea4211894e290c11f89ce83ab215c53b89d914ba19f42b981c50456300a09dc5dd0bea06b400c80ef0cba018c0dd81030aca0c2c1f08aeb0ed60f2c53b8a3913b229746ba84651a6a04ec48f41bb835a006400584af09a2308404380e9034e0a720d6c0630206159450d8d3300c6040c25285651491053e1a08311034a06ea031c14f00322c44031414f829e1c5a058c1a5010623b2031c019029e08bc05881ad076a13643cd8062835b040c2b1814f0c0e34ca0a7c019045e021c583800b026e03240a74175944a243c4a58d290f8d053e2ee8b8105c9040e0a7800b020608440ba81d5035a1774081814f0032092c5c6845f0e6a0a64699855b0b66148415c417583aa06b4081814f00320c2c1f0817483ab00640d6849f049506b60818019010e09240ea809b0359008666f80210f9d092600c818f010d040e0a7800b055a040c45a8e2f1181040e005814f0492006404382ad0562158440180e9168620241cc83b7074e040c16542b18492021c005814f055a0064460800b056238bc45a42b181d22bd2156c0190976002c1248087034e135412580e9053b15f46fb424b829e28a40a78d33094a296209bc06509aa069c25d8df7026e2cfc4f7860f0a09092600c84bb0016092407381a709aa0d140bc8b3f17a1092600c84bb1842019407d8782845f00640c7c1e9031e0c2c16480db06b9084662b88ce831f172415282a717a60c4a07dc0870a5a021c108818f003212ec2b2800b00ca078c29b8a1b0aca0064032830b001603ec2a784a5129a0b6c488833705462c3432b87c9167e36440ca813481f703ec173418f829e) (ReplayFast.packedGroup 6 0x71a031c0350042028407140358042031c010802906b2018c01a819f0712175405f83c30c2e155c312419f80c6008458985cb033d078e1ac81c103c6344c6808ccf130e26c44b9841d11e61e9a031c3871ba2018a108cd010a463272100cd1d1a0e326c3398cb883eb157c2ca406381420e540318e4b0dd200841c384f500520fe40f1c54b06b207044c389b11b6e25cc680406380420e1c1ca802901b202841ac89d500c60c4c071866f00d634720e3c9d505ca071a0c2c4a101f703ec18d40e396022c4a031c4f50626130403140a18042038c07980a101be0e1471140a18042037c13880a1030a0bc46c385bf058e04843fd418584da258c01480d906b209aa050c271004206142c3826d05c6103413382270eb6039c6b681270141061601080e3070a13d4014835901b2161c4ea83db030903ce1c680de81c700a41ac802101c6136c0f1803501e62c0c71180df074a092429e4137890211dc23d40f383c6038c01081f50dd2161c2f2840d01e6388c09b8201007a0f22100c02101c6078c0fa85870bca388c1c58eee83eb00a41ac81e3006a0084071862517ed078e071802103c607d416985b91b0d07d601080df01c6031c16b853c83c7008406f858704e2078c2f2830683c700a4312894117ed05d66c380fb8b7e2c5a071c0fb0dd2038c01083091626172c2df85c90aae00f41e1839715e504ce064809a81f7038c0108b13018e172c2e481331ae607cc07d41338052008443180e3026603640638359103e0714250817500ca12dc14e83f1073208420bacb130b92218c2e580e7018e00d42ea80fb017e15440ba869080c707cc0314133826601945bb41338052189401080c716260d6407180350baa04cc05f861682eb35b424141338b92172c07dc39701bd038e0108b130b7e038c6c38bfb0b0e16fc77740e38042031c06f838700c6008406f838709ea130403282f4817b05d445c409b9bf6362c48b406387de14f202fc1e31501008604d8063156e17247028063156e0784010805f005216fc01e83590a96086c66c405f897a04ca01ec4bf085d0086031802101f614f2010c30900c602f40108ab703c208ec0148359056a14f403283a501b2038c4ea8b010cde32746808c3d007a017a0bbc00f02ed0616260897b013e3452071c26d050e095a05ec06303c208ec014835906120ad406c82dd13aa14f403280bd0cde161c64e8c3d005e017e02f863f0b8a07445b181b3197609a466740bd80c6078429e80650401018e0718b2903ea02f4071802906b2175403183d5006a036447889d51c020612031c0e300c62a2c29e429d81b227540e3414b8296331a108cb57053d052e06c88cc817b0c2405e814b03d20ac4010414b81c6052c594802901b219bc3f8806b155629944b5414b81c62ca405e80e3061214f41088020817b00a41ac80bd0dd207a416282a501b208e44ea8c09053902f60718b29059a052c54c806b1706236a031c0e300c60c2429e8065097602f2166c0e300c60b340a5848b05cb03645548a2b00d609e44fa414b859a0c240718063081a052c29e42cd81c612ec25e853c80c712cc031414b80ca02f2031c0ef00c5038e014814b054e038c6c385bf058a29b41ac854b043626f466588e30f69038e0a582a70dd226c40a582a701c60b3420681c105ca07144de8b571b6e0e641fc81251a8d0c260f38b6085830b0454942cd829600a415380e3059a161c1ac854b0436070468d42cd8bca0b8c30682cd03ae079c66f8433060f14644f48eee859b0b3417cc12104c50a9e0328e4f097e1e0a071c14b0dd226c415381c501c626f44bb8daf130d0a9e0a582c50b7e0a9c18d42638452098c11242a78296128416285bf1b0e0a9a179cb1f13710b9616285bf06350a9e4e089a704362ea44bb414b80520d640a581d701b208e4135c9d504d50a7e1b18a22851b2a2452d89f5072628aa135c09f119a332a0e3c92511b22a4414f81c6829709ac032814b051a08a20a5c14b04d600a41ac80d913aa0b14152823900ca0b34075829d062a337a14ec66f0b0e09ce4668cce84d70b142e484030a79052e16282cd0192038c250829711d600a44ea81a30295071e4928b690fbd052e0e387c481c700a41ac80ef19da0b1c0eb85cb0b7e0a9c06c826b13aa038c11f8ea5029609be04f8c8918f231cc0ad878484d712e41e8860d05e507d60f488a8828f03642c38146838f288c5b4890c8317161c06c814d93aa051e3378cda8267186c31b40638e160b1a014c33d060e09ac0148063067a026e0fa80230546053432b40299d9600a4609809b013e0c1c09985870cde33d2099c007060e17a410389451269026e014809b035a002c7158132812b2de429589e5163e0e7450e4029861e001c0a38b190136063c03281c7067a008401481c5012a062c10fcaab15522a641398b78831700644fd8133829217c204ac3db035a0fcc5548eb9153100a60a3800700ca0c1c014826f043e0dac43f4029812a001c032830f038e0cf40108147062a2c6404d818f026600a4035c0190fd900a601282390b0e008c0a8829d14ae052404f866f00d6327c01485931a36322c61f8439031600bc340429d8b0e0a741724147800e12fc25082f903c2051c4758308828f071c0038065060e051a191c8cd19a10be60038065060e0be4137822485f30c1c19e82f90599)) (q (ReplayFast.packedGroup 6 0x3ac05e8239001e04540b98a090865045604f8322801f19bc2c3800f119a334a081c02905ee026c5768101838a07a410f40fb8eaa1d94592876e81cf27fc5038b8f1421038e4868915164a2482031c0630249024e049801186162cf40084093812600d61518337061600d453040938616004407185e7007a0c2c00880e30bce0c6c07381d7061600440718ebb01260c1406d8c450542179c57385870baa048408682ef05da082c0fc80270c5e086c66189bc81cf0c2c00880e301f6357a071c09b01ce038c0e281e905d5038e04d80e701c62a644e18a8b0519038e0c780e70126038c69f40e781de024e18580111b12183c758830b00220a0c57681e9038a026c08080e715160a3404940e7838a1e5c073410186160044576809b03d2079c0eb81c5028a0e64073c0e7153103ee3078eb081e7291c50c8b2514f5024e4f087750fbe3a440498a9081cf14a45ab85091539038e02681be81bf03bc6c4860f1bb1031e25086a112f5026e0d6809a817f29542528a24817b07fc110826104ca04040e1409b8052002c3e640958bb61764520403588ba195a014c30b0021009603882468043257413d87de80230044010802906860a9c04a402180ee004419b8021165214f2010c0210022183c0128d870b7e02fc16480bd002200943748345006a183c0108d870b7e02fc16481c505e2128430a809b04a6031c21b8399136204dc4c340c7934e261c4d8893712ed02fe008802500420bc416182f8804b01dc01240a181b2275201ac021006a017e25c82f0806b00d400880ef0042183c02f8103017a0b2202fc01101de028401a823f0c12175402f85eb0a76040c16485cd03ae147202fc01101de00d401083450c12183c2ea853b02060b242ce82b3044e094c119403581de0284008861506860d1419b8029006a14ec61083d1097232545e6835901b2275402f403581de00d205ec2190b4902860f484030b920b2204dc6910b3d008601082a7005200441a18095866e03643f880d9155224cc4b58d2911d1018e3178026804734c440440218042008c008860f097a351a011c0230052004419b83590315008e0108011066e008c296853c806b14ec19540218052004419b860f006a07140f4802105c6152c03183590b0e02fa010c011006a07a40104093924a08b43ef40639382374c4dc4035806a024c16485c90596004404982c900c6161c2df8337005203641ac860f0a960c7c0bb40938052004419b8359012603bc06c8587012a1ba44bd84c10cde275468b40958126004419b80ef019200a41a18095073202f423f846308c20bfc5188e51145d02560088093006a241c1fc81c1137a36dc4d840938022018e19b860f05c6018a01ac0110c1e00d404980110c1e00d4171858706861ba4014833706b203bc1e1854b138226f43da89b10382084438640939bc60b22031cc090a79017e0a8826e806b00a4008833706b203644ea80351812009201ac0d90b0e19bc0728d12804b0044010c3370a7900460108011173600941518b130041009601280110042039c25e8888804b00942c3802901b20d640a640258042156400880230042135406380e7034e05e459f812d00ca14f2011c61b05c5004601085590042037c008802303c20a444b182690441008e0088023006a009425f82f0806b0ea469f4025804200a41ac80a10046009411c803501c6036454c805f07320e1c1c283a51c06018c55185090a4a14a429c8d03199231bc2b582410fd1018e1ac827280bf008401480a10022008c06c83e115320d6401a80250472038c1bd805f03721684711821904260e341008a8d1545017e1ac8a99126628ac02f839d0295017e4a188a70f7234a44f6403580420044011802901b20f844ea82f11b0e12842df8133058d008e010801102ea016c29e4011814200a4011803500220e942a581c1012900460508023049200d40148093022a00441608a96802300a405080230042018c12483590816024c01a809b022a0364337801101e6067c0e280fb17ca2c7c54f40118836017c6828d1919fa332c5a085390d620f5c5358a4f15020044693405f82b2017c2bc8510822b09241ac8d1d0262346a05fca970582336a04dc1c1005202561ac8cda8127008427a8023049200d401480d913aa24ac4938dfb0a12245c2ef818508c2362c05f85b280c707840dd40358142008407180a1004614b4010853d0a32136c72580f3070a10b2011c02906b2008c1c28391062600d4031809b012607840cf814681270094011838507220c4c01a80630052008405080f301360d6411c8095152e29f44f1844f038e04541fb8d6d19f6024c63841c797ca1f742cc409580520d640118391070a0c4c01a806300420284079809b09ea036404a81c701f703ec08ac3eb0262342c6878d1b187633f42c58114833f067c16240958052036427a80f306b233fc6868d1d0cde078c21785bf0e26071404a41e387d6098c68881c5083a279204dc021005203644ea81850135067e2df826307d610ba04dc92b122e177c27a8dfb08c2249c04d8b23017f03244b44063806a008c1c883850626008427a8029004a028403188630472078a031c0290a9500d60118391070a0c4c05083db0a7a0e442f282050aa9008e01a8021033e018c01180fb006a067c0108063097e008e011802517a60f8401480d910c6) (ReplayFast.packedGroup 6 0xc4646810718fa02d4025824a816b199434681688097028c60a4031823e01340188195174100c60028ca7006202d40254273814e04c2002c11f195e32b465884eb087a09f4646800518fa042461a8845145a191c0aa862b016e196a002c43d09d6125c00280a70c0218b4361867f08aa09cc2c0427d84fa05a60b48c8284fb32c408f8caf195a041c63e868d1aaa190c422824b823630d208fccad009a047c090810d191a30d463e824b19520f9c6538cb1108a191c31586430bfa029c277843d0b02196c139c155016d092e08f8c8d021a31f40908c35195a092c0edc49d1961057e3448c34826b029c27781ad0cee160205bc41b0846112463240b3884632b2026c21b1961012e0078e208083013434180b715920e141e2804109b605bc37883de80830134341800f009500c60648473006232bc0ed827d18fa010461a827301d204d43a18195050612ac36485ff0cca190c05986bd02bd0a0e24b8cb084e732b40188259195d037642286470c5606e413540418062076c08d804101ba09cc6578cad191a13c465982870432328c2c88282850f32cc6538c9307b2148c4ce427383b609cc2c28ca8850727041788019134909f60188caf195a076c1398ca9196213ac0748275195632c44cb8e5d098d09ce0188caf195a076c4ca849918fa041c64684f1134d09be1378271892a32c2137c6bd0c8617fc12c84aa83b700c46b9803115ae03a40188cad0762121424483a7081e0fa463283e5186a1af432185ff03b632bc2398b8917161cf465884eb01b212b2136c4f1191909662758cb0806312dc018841b04b100c66568487194e11cc0908c350062211431f85fb11ee0e84654837f04d709d46554259890e329c656847304d632a40908275186a32ac0188845083a0dfc12c426b890e329c656847306fa03a40908449186a3194018884508460966607863e8493027422b8074848f044c63e4245887a32c2120c4230a7d08e60288187087a190456e4235887232aa119c4990443042463e42179956107c10b8454843f115420d8410842f1b041b486bc842b106c20f8d5b1955084e08b8c7c82eb0bec0ba42118ba234ea0bec9b502f901e603c83bf0869079670b887483ab01f41a381e503a9082e1b0835f032a09dc5998ee30ad904961b081950249016e24f805a841337c40bc42018e62034445b415182a2219a0fcc0d911c907d62f985db132907be02e81e9838a079e69685f283c72d5459c824483c3179474b4147862e051a07cc1ef03ba009a014c0f90051075e301873d04120ab2073c32101ce17da0e3ce5510e5070e1888b1c837f15e40fa415982b215ba0ddc54d138506e621c841d0cb506b633286af093a111c70d8d9281c726c407189768357161c0e0821b19e902f611b80bc83470cbc1d78a36833f171c3dd8d30831f08ac779418b89aa03a41dd8d70830b2aa446683cd154505de2ed884282eb0a2c10385130bd21744775894111ce2e643ac8cf882e7179c18f8bdf1812181428985cf040e301c47383850cbd05b622f80c9101105661fc842c82a321d42af886c829f1ed40e68820829b27d41ce8a2a8297183410a4147897210320a2c4b91b0504ee5508c7e826713540d38350826338cc70e40df86820c4406f412597aa13345724103876220fa02ec0e100ba03640058adb149104061db836c80bb003c02e810113b638dc4e9410180ba040426880d90016040c2fb832118363952081c00b15b62092080c00f00ba036400583210202040c72a80d10be6176c4e24103904638bc41241018e361d347348e5480bb003c08080d900ba002c1908e550732032408185f30bee176c250836d066613442e58a3f1c561d9c12c8eac8207002c190839d0ce1040606c800b1c6a17ca02ec05d01b2002c73f85f2810b1424574405d80ba038411a8019020601740998085051e085c09d40858262049402e800f062204ec10b8ab104ee0214103814517061e740808732828b21dc3138860827701742c181028267276c25389d28263040c09884a71b3a293a098c05d1b3a2a02092c29300ba040c09882950266129c1888bbd0f562e0c0e6889f024a0bca099cbe90fb504c614a800f042e2082081c5f70016159476587f881370c441478bbc80bb017461b80e1020621ec04d410380ba0cfc61b887b0016040c41e85f6812b02542f94125852a354202ec05d01c204ec08ac1ab0622019425d887e82072fa472a87c701a21c62080c1cd00e2318a05ec51b0179017e18b805e81f711b433540878622021a075c0a71cf5039e2508bf281371ddc434800b14360b5404d40e3873a261a070cc0900321f3206fc1a506f1036e2e380e11ad1031e0328c28817b0aac36b401d9afa13644298d31004e121c00e409b81a20b7a049cef7102d01de00c85f680c70644270403d8f8a1f2c25187d8806b22dc46184a311a100a63b7875509461d92008c4dd0995003e007830b00520a842f4814e801f003c18686e90126175401482a10bce00440778c45007a036c758831b0c0a0484210827d00c5004600780290bce0c345a88d88801f003c151816d006a003e0088077001e026c05e80c9105a031c07180fb0346039a05ec09300520a0c17b8d8915da079c03f823280ef00a400782f701bd003e04d810100ee00a46af86150206026c337858705060a8417b809301b6)))) (q (q (ReplayFast.packedGroup 6 0x1944e0404380de324c02182e704860984651404399660894649800318ee01040568c7d002600dc656809d006601cc326863b0c9607440e980cd00ca045c65789c10aca043c13684ac808300540018c770066010402b8387008630d402686bd083618fc33080d708e6019c112804f07ea0f12033c00318ee00cc02b804301fe30d2021c01500ae042402b8015070e010c20d8412808732b4654843b008232bc04e800318ee00cc03a86530c56010a02bc041000631dc0198cad195e32ac20f809d00ea194c31584390087096422a4041995a02740018c770066010c61a804119561a2c5a94041808630d400a8cad013a000c03780e91952000431e8665008232346588d93048d010665680411961010e2508015073232b404e800318ee010c1f68127191a045c63e80571952019c6558387018a060c01986d50e46106c6c240c5995a13bc6584067813a00cc20f80750d9e19346f08655093611ea02bc015024e323408b8c7d030632b40018c77196203a42778cab083e1b5200accad194e1b1432486310c9a18e43718c350846000c63b803300de047c657801508e604d406a805719520fac0188275132a32ac218840912de137465840578d8a19343548deb0c92108c0338057020e0df406283a3092607246e94135800631dc0568212802b1b143268639013a00cc120801501ad047e362864d0c72027423c86a3002a090201bc589195a000c63b8033006e32ac20f8439049100de01b8589195a000c63b8033196210f434c824882130fa413a40ff8d32013201bc0ff195e1624656809d000631dc0198ca9006e32346568ca9087632bc2c48cb109d61a5c22d8c350d7e06b40878c7c806f027427889b7006e1b0a083c43b021103fe07f8589195a02740018c770066041c65483eb04ea32ac20f843900ea194c3158459195a32c4277811b824e3232083c589195a000c63b80330876041c653810988460922083ccad087616240018c770066041c655841f0491041e07f83ed00860e1c656843b0b12000c63b80330492106c38f83c681ff1624656800318ee00cc61a86e3194e1af4026863d0c8e107c3158cab01d232a46588659035a091c64640e987ce09d2020c00318ee0574277804081bb019c0018c77015a06442bf40b7935a1dfc3514099892a12741098cae806300c41c2809907d20f7204cccad186a028c0018c77005a13a42718cb30c8e18ac025843f0ff632d2025c45b0a86162c6518267196900c60188ca709d232b40258cb1087a02640938c34813321140228647195618ac34c865a809700c465384e9195a323402583eb04ea084c6538cad1956107421c806d014e13a40018c7700a6060c36a8c650e1e0554353404b986a011409a8caa808b211471981b8806312d40188c7d194e32bc0018c7708f20a0c4bc403189fe043c6538cad09d230d400fc3f701b9000e00f8ca71962000c08d8c35195a10f405b4003808a13fc001402b835a32c200fccad01fe32a40228caf005610ec00f86c10d7e0da40188cab0132319435e8c350212046c63e8c8d0932060c02540998856112200fc0ff1952026400f80450876000c27480e9186a028c22a841b07ea282a074c0ff1952026400f8045195e046c646822f08360194505401f8056003c00f4031808a32bc015800309d237ac1b48bf9093208cc63e8c35020e1af4646803118c902662398ca9013230d4051811f008a32bc074826f18c902662398ca9008a32bc00184e90466265425583b10d921abc5fc809881ff011465780ff186a0fa4084813198fa0a0c4ca40ff995a03fc63282150d7a191c3158097000613a4122845481ff32b407f8c35014604c407440ff808a000c08d84fe81d300ac6568449000613a405180b2800b0fa461a80a30009011600180ff008a03a40b48ca7090e0e1450584d3031105a665680e901fe048461a80b7087209aa022c0030056112426980ff008a12bc24386d2808b000c015844909a603fc022842d026b12ec13a4045826a011407f838507ce2d6c2d14135800600ac22484d31b36048461a8b891716094c12882551946328465884fb186232b411c8c8c81ff000c0908c3509d232a40748cad0876028c05b8ca7090e03fc20d8455023f057c36040ff816e329c051802b000613a42078a0b18ca0e1c10b40e98976000a05bc02b000613a405b88451c66196a05ac9e9195100ae0158c6502e2000c05a8c35024213fa05ac02b18ca05c4646816f1906060400184e902aa32b40538e1e8167106c215823508a9010604b86bd0c8600de65885fd0aa500ae0208037194e055461a8cad0056013420d841f01331044655404182d232b40018037194e02640908caf00de13540aa84e9032a1414307817b008232a421d82210306160424c804b0ced01061f480e9008100de00180370133026405a403781fe31f40aa80b3006e01340848c3481ff000c01b815509d202cc03a864f0bfa160405ac1a71919013635e80970dc1012e357866507a6005407f4003800632c2018c0a70892001620d842b195610e43664003823e32bc656803102aa000c63e8109186a012c0028c8c8097000c0838c7c800b061c363400380620554656811f195e064424b8005186a012c33280b501fe32340018546800b00c40aa8cad000a329c02683e9195204d40b4c11b191900c6656811f195e) (q (ReplayFast.packedGroup 6 0x2c444c94033804e003c00c886103de128400c81fb196e011c0a1839900dd009e180800f0032009c070849f038a079c04940278942009c1a38beb003200cc05d80e7148500ce2508ab30b7a172c573839900322fc401984a713621f244888a2f076208b42088b9d139d00ce05d8a38804f1284559815300662fac1cc84d902f20654013834900e63be403a846f08da03e40704075803201d403c84a70642290a03cc01915b628ea03ac01917e202ec1b0894c80e712845f58399003207ec1dd814300df2fc44d8402789422acc236846f02a62fac26c848d004e07fc400403389b20d04019406783d20382031ccb700b9015e007887680a70714024404f89b213dc2798195094205fc5f5806f05b50136572815717a9012e26d807880930c040634045867639ba021c9b1113e002e0058ebb060605cc18281aa8017270c00581f4808320741488dfe807f37b41cc8e3d057d00ee6db8593083a149201bc1cd16f500ce0d2815302f100c626b82d880572bfc0b340298402201200fc6170b6e0b4200bc96b1512066c3c2401591ca157c46c400d833a2e4427c400980fe10da002c4db068e01f40be825c80071c040a84001996232b40028c35014600cc006800318ee001461a802d00120004655806d07ce32b46538845008a18f431884091962137c733400d995a0004655800d194e001461a8845008a18f4318840915be32c2006c585001100160048005191a0034657801507d2043c0984015801a32bc65680011956000c63b8ca700760dfc20e847907421aac2ff8cb300320964256400d800a046a004c005191a00240878c35000631dc016800d000232ac0978ca8801b00146468009022632a41388cae801332a40028c8d18fa00240068499024e32ba006cc7d000232ac6548bf9000631dc05686b51aaa007a004cc7d19520004655800318ee30d4016800d00122fe2006cc7d03b632a2004c6b50d723554323808d140900166588187195a010c05384ef18ca002465380150836103c0aa81a10cf600340218c650012329c00a841b0092020c0028385078e2b842d14015800a32c465684ef032a0054029805118fa30d408b84ff0de500566588cad0002005c655400d99520004655838106d237ac65680a7000631dc37580151a8a30d2004c005008631946588cad09de00046558443030e000c63b837f083a011461a800f00760e6405384550d821b0c35485fd0742068406881550e1e205a002ccb1195a13bc05380011956110c0018c77001232a40028ca700760dfc20e804508aa30d436083eb0d522ebc6574005801232a40218c65196232b42778187000631dc1f48c35001a00142734009808631946588cad09de029c0c3800119560e040158ca7005232bc24a86eb0d6a37ac2fe86c100121aea015c00119560e046588cad09de029c221841d008a115461a86c1002a37ac3754029808631946588cad09de029c0c383ed02be19ec36080090341005604c8cb0801b00b43e086291bb900260aa80b3081d000620a8cad001a323465884ef087a000465480a70836002413a845507d609cc61a4001882a32b40008ca70876003464680a7083632c427784550d8209cc6f58c3501321b6a006ccad016a00241238009002a0004653800d186a211431e8665003f364c6584015800631dc0568246801b049c00440018012000c63b801f18ca03a46548cad002a02740ae8c8d024e30d4000863d022600ac63e4009806e31940208009194e10ac6ad4009801a05540048c83196206340018c77015e32bc1cc847917d632b42758545191a069c509400d808200dc632800d007e32c40048c83195e000c63b8081085632dc6568ca709d611e402584ab095a125c2f6803118fa00a408781571919012e0018c77015e1b2c36486610cca1a8c605815718fa043c6464041806e3194006803f196232bc0018c77195212540208081083610ac6568ca70db614344204041996232bc654800318ee002464180af006e31940aa80b7194e007e2158410801b32c41fc801f195900266588cad006e3194657804b009a05ac64680410012329c21584128013029c2758187034219ec31c8677000631dc3518009001a0242026c04b006e31941fc8cad003e32bc0018c770fc610ac6538cb708f2019439f404b806e31941fc8cad003e00fc65784eb087a000c63b81550fc6106c2158ca7007611e402584550d8237ac6f086a90c9626b460583a1095a32a463e837b01b2140c47c885f01ed012e6568caf006e31940aa83f9003e1f8c2158ca7000631dc01d841b1c0213ac21e81390116022405380a9191a328c087824f04a631f46508c93092e06cc0318663099d007e61a80a3003d0106276800318ee0dec1c3838d194e32a423c8495011d00de0018c77006e0104646403787f2012c01b8cb0809732bc656810f18fa32c404e843d092e0372021c00318ee01060ae8014806f30d404b801f995e32ac0018c77186a00b465684eb09c618f43578037194e26b400f8ca8806f32bc65684eb186a10f40018c77005a138c323862b043d00ce61a8caf195a000c63b802d09c6191c31584eb087a012c6594015806e089c01b8c35002a010c027800318ee010400480ab195a0274019804d0d7a107c1b48cab141206f46588ca1087a0994652819315b900de0218037195a32cc10c8ca30b22) (ReplayFast.packedGroup 6 0x21da017c00d0006089a00cc019006600ba00cc01907ee001a019c129158d00be0178acf00062af402a8ab501062b52017c015159e164456c4019805207141cc8acf002a17442e78ad90b2200645528b57152900a6001805e802b00540068ac300062e140068bc3036e2ee4091810b023a2f1c5908b5d1afe060c1af8060802b00345828bc31586000c5c281b71c3a190c2ff863d0b9e174c2ea8015005e01640f2802900da1d545dc83110e7601fc2268d77069e00ca03fc007001a174c50984ad00fd01b60068ac300062e1403685d3002a17542e78029001a06dc70e86430bfa18443058bb906221cec1af8d7f069e2c841b281190222068428280d110c101fe25d8bc680db173c2ea85d3001a2b0c0018b85036e01dc5e38bb902320c44590873b1afe0d7a02cc02f002a00345e18ac300062e140db80070c1604cc06f85cf02aa387432185fd00b2255c468835f069e06841b24059801a2ee40aa802d1c3a18fc330806d164235fc05680d700ee2f1c0948b5d06be016203bc4a301a501b6006811902222f1c2788b5c805f036400ac00d06022ee2005c4a501a5000e0068003178601b4005823d04d22eaa005c00d040a000c608807f041a184c0b1808480070814005807f005e09a42e885cf0baa01dc001801915460234180867d0029023600c85d50ba2173c001800d039a2a542c8858b0b0e2f3a03bc00d17962dfc11e8bb2805f09a400682050c26002c12b8085179601dc5bf802f0d3a163c2c38c1e810b17442e780190fc901fe005800d0451002e102820d17c2173c00c800a80ef01dc1068ac680ef2b6400c85cf0ba200345618acf0b222a542ea86131572058c3c4406d96fa08345ec405f801a088a00ac5d10b9e0052027cb15110d00360068006808f2ccc390401f81b200646e0400d801a12ec27e400d801a007c2e7809e8087203c021888c803f01dc2e98148801b007c00680d8803f0a2c00f40439d421e9200fc5cf0c22184c2da860b001a09945f689d504c2007a006c30117b9002e2c3866f17c5001e04c869b008e001c0a28098800f011c007800b1362010c00686f310c2265c50982cf000e02641818207081a000425081b1183a2dac0fe839f0736033403f8686801b010c0238099001a199c4e0400d808e003c410804f127e01a402182cf01320c0c103840d000212844ca821b19e606c4279800d1a821644226879f06bd013e04e80428017002c023c099008636ec49f800f0132011c4e081e10085011e410889f05320ae40218821008e1d2c027805f1362227c565814e809f208402189a7008e1d2c02f89b1113e0a6404c8977089e0ae45c0814f0192013c07183c3062e3372027c3470436013a02fc89f0532371c0214047913e0a6404c8e0f028e261a021c0071371009e268806c800f009c44f85e1000e26f4287800f104202646cc845f0aae261c2308994800f1d2c013889f008626c400389c10132003c4108e2700be261a003c9bd000e14dc2af8e511b5606fc5ed803b073218541fc842d12ed010e04689bd013202444e085370382161c013889f0bc21d2c2878299170215c42d98e0f019208ac22f898717b6011c25883f912ee269c18b844f0369009e1678043137a143c003853701323aec4e08027038239440df803b073218540ac8976800f026404280911382001c3da827b0016227c053874b0f0e0ba2042c9b1013202343da80851d76028a046c00f1041001e49f808d000e2082046c93f0f6a02a404c80851362010c0468bac810b009c04240a9813218742fc40a7813238fc34d89a681473a8444f403b8a1600ea04ecdbb0133008c4e14097846e07743b0409592c207145b68c091545024e49281cd1019024675d8711001e18646de85bb08060714410867d113d023e70283390b921394720408d8b76228a045c19f03ba02f2033c29705c100ce03380328113019c07e408380ce03aa040c0671b9d01fe03384c280f3019c6f4407580ce18d2039c0670cd101be289852f0a263a1c2f48c09041e15a41d483b910be2d1428985d107ce197c06080b880db067c0d183d080d301b4539899b001e215403788c70cfa0714034406f80da0abc539406d80321da2034c31700ca098a002c0c90009008e00c80230bed019e384806900da133c232870480c7219c41d85af026d017612f8a5a8067015431a40278abe2702011c0d90066009c00c80bb00ba03840e281e7109603bc0f881df004500260fb818b0011017601980270942006452a8a4917e22de41cc81c516562ffc0648e55109500ce05d800f0066006405f883d05aa28045f884791ca900ce00780671079009e01381488013135c02383bb01da0022013c0d9001e006401380c9038e00cc01380c9001e006402e8b79038a17cc72a80491325017602e80270192003c00c85f31caa05da02ec0270192003c00c80e1038a01740f3884a80bb129c15f88608067009c064800f003239540494027894200640378033038a009c0a189b117e20e6407380628067003c02e803310c101be007805d10c2019e00c806680bb003c253899500ba03840e2806e80bb129c4ca800f0032009c0e28072804f197401384a10ba6006402e807b17d60edc09d81d701ce0252019c01903cd009e0078019004e00cc25389950cba01740e2806f00e7079c4398b79108501be00c85f303ce))) (q (q (ReplayFast.packedGroup 6 0x2c0418069003a00bc19d86030006084400c824d0c4a24741fc804b1aa6388c3478399130a13fa001c139001e0074019860300f6000c02f80690016020c231807d067634d405a80b7008e02ca005c02f003e071420185c90015007e007860300b6000c00f405b805e016c03e833b00b2028c04e867d010a0aa404b40e3839a038206ac09d16aa028a060c059039a039a017c01f00fa037401780851d420382017c2a9001e00ba04bc27b03c500be0178603000601f406e8059014602744d78ea116aa01ac5348084811f0cb4168813900d208ac405407d803a00fa023c2a904f62d541a482d104562edc06e804701b63bcc02f40479d36348a00fc07b003b017c0078059003e011c051809700d2022423281391a6a023400e83490415007600f80c1003a117c36e401d8182023c06e833b003a0b4414b82a900ba1e3402f401d803e01a404780dd0456017c28580e3046e01f400e8d48818303545a7822b011e037404b80690182017c09c8d350a1615d41fc882b0119035603480c10546016404b8329052e01a409c805f057234d40e2825d0119025e00f80970dba007c07a801f034e007c26a82850192023c06e800f00b203546f68082812f172c723402d81120174738401f812e023401680f70c4a007c04cc1030131023e034808f00be075457080db019a143c5ba808c81fb0274227808681f3302406d40f7805a186406f40f5834e311a058c2fb000e019405880db0a1e15c41158b3701b103ce04e80a301422d52075c059007e073407540ef977603bc076800f01e30164068806281df21ec04140ed8c4613540d4850081d7017c01f8a530115024604384dd01110116566804480b7024402d40e98206001a072ce2701090386007805880ef0a6c14c807681bf0384742800f01bd038607083391d16071400780e501c2017c074813900d2020c724808c81d30cc414b80e785720162072c00f00be023c06e850b01ca071414885a50c1a14a4440882e81cb0ce474580e185220382071cb7101190386115805f011e03742858ed50ae1037e013804100be037426b8881085a0ce41cc8b57038a0a4428585a10cf2095a002c00500b1025e044805f00d2027c144402780be0224034809f08ca34e40464009867212cc00480270406025a015c19b0055008e0118da281bb008c54c401f8046007a010c0230041024e0118092812b008c04a405d8046017200bc023002d036e0118aa281b3008c0c240d580460532069c0231c2d027e011809e819b008c33740c780460872062c0230e750306011844a817f008c38a40bd8046245205dc02311dd02e60118956816f008c41440b58046250a059c02313e102be011876e815b008c3c040ab8046203a054c0230fb1029e01187a48147008c4b5409d80462aaa046c02313e9022e01189328113008c52d408780462a22042c02311d1020e0118a2a8103008c484407f80461e8a03bc023110901d6011890c80db008c39c406380461e12030c023144d017e0118aa8807b178c0cd82990cfa35dc15d81c9039e0d3c065836504fe01a42328bc11a4e16cc2268383010100d6011800f00b20a3c01f803d1532073401a8a2b00be1324705878480bf00d425d8006807f008c3f8403d80460a54515803d0cde144c007803f00b100d601182951456003c02c866f006a144c01f803d80460a5433785771dd6003c02c828f019203443c28c0903d6086404340358046003c147829500b228ac3378035019203443c28311000e314400d403580462a641478def000e00f40e6831118a20af414c803480b3008c43c405580460394675405185f6014200dc065034a0c4409680870036041200ec3ab003901461a9833510f9013e08a8006808f188c0d481c2808b0d1407a85a703da050420b81f301e204aa00ec3bd0039010e11b81d880530aa4301808b1689007e00f8a2b005203240688c050f0900a6301802914562a245928a5a8053134c014400592c22f540e280048007000c423403380062d1a017c003109900b60018bfc8053000c5fa402190f20a6c499401f801e21e200cc00303aa2d1a00acb8102da1312006c1cb1c11002e06d85150a2e0f040224003800e01944fb800d0006006402881b7005e387431e86650da2007c0ca811d025204440058021002a2cb402c8b30802b00340db8015181600a45874015802a2e5a014c191092e2d7a010cc0d165e305c21e819100e900566bf8360801700bc00f8129023a0c44003860b0b9e174c2ea894b002a2c3c606807700161cec0998956802b00bc188800d006600540018591174a17442e785d500422574293880e804317540f38810803f00340018223003e0054019802f00be001c180831100aa173c01081c5005217442e980f304f6174c2e885cf0baa0afc3c5883b10c237940cd8063026e0c9439040298b9e175406c880f1c9a2232010c02f0622001c02a83010066006400a80030052007c02f81c5005a173c00681b70ba2008411d8043008e013c33e88d8808f03242e985d10b9e175441d886100ee066c0238062809f374c2938591172619f4027405f8e822d9a021ce1d0c8a1a7c14040218b9e17540108043038a173c2ea827b13ae1e2a010c5d10b9e008202ac6110c160d42019c00d0006089c180803300a90166044836080ab173c0fc4033801a000c5d285d50cfa) (ReplayFast.packedGroup 6 0xb448d4011800a08ec00d400580d200bc0008007002a0044043800f0042016404580dd011a0aec4b080c9000a30945a183470b860e641ba805f084a0272008c025005e000c00c80a10116007c1a68015011a000404480bf000e2e3459e8069002201640098bc107f6114403c4025805e000c00c80a10116007c1a68015011a000404480bf000e06745c68b3d00d2004402c801307f601e200cc02f003e03740458015011a13a400084d9011202fc00384b7171a01140348011003201640108091051235ec1fd81af06be0d8435680c1027a029200dc01b003d008e0268360803f000c051401d8ee2000200dc00f00c60374012809c801b018c01f808d00e2001400180a30692000456080871d2208ac4988139063a003c045806701cd001601f80e301b9000e000887b000e022400080690006022c0438b8f18a6018a001c0010006009c26b8005001a07146b2842d01ba0e64019400580020014001802709ae040c007805904760c641fc827508320dec23680fb047e01a40648121021a0244617801b1c261ada00dc05f01ba006c26581cf056d006e02f800101ba142c2d884ca8007000407480031d960004043809d011a00fc0318905107e001a00cc4b708da34c451b8100800b3b2c02f80cd002a001406e809d011a01ac01d4005802a0014066858700020c445c38054802b0264000400590f60006070801900c60224041800101a22c94043400180020cfc000801b00a20ad400080ef00360afc00a80050b1201fc049817500be0334058401b809e000200ac29b002a0aec00c800101de008a00ac019056a005200cc019003a022c51e801900020a3c1a0825704561ab44b28349027206941a080c30c1a082200cc00101da020c043801b0006006400f85131d7e14bc1cc8d610111007e0028589003d006600d8019038a017c22280050b12000c000834106220694032822904ee00d42cb80c700560a6c51a8b6902720d240a58be68057248c22780808033006c00180050b120004188801900de007e06680d880370104003800501ba374c06d802f00020bf400cc077178a006a002c09d1d96000600c800500020184056805701a63a046f7839909422b5c003400181460014041800101c2018c428808a801709fc0cc836480030014031800b011a003c00c8001003e0374012c059006e00fa00fc00f0106009422281c5003d009604480590376240a00fce0b00b1002e0418019000a018c005808b10a20382005c0a3000200fc13d8071004a08ac00580851c4e2d540b0805880170aa45aa83491b6a0b845578058800b006400f802b000a028c041808d001600fc02f8b55069200c4045833b0552023a018c0a3001600fc02f827b0632003c02c80eb012a0372005c009068e022c007805912c20714005827700be00e406e8ae10062095a005c0090116003c02c8bd50192028c1a3800b06ca06540bc813900be392403440398a3e09e40358049000d00160078039000a017c0078039005600fc1168059007a028c0258d22807b017c5b680da8073000c045402b8032027200fc0030032007c079803e803f028c050808b01c20d1c0058124803320b400c80830112358425180868033003c00f80ab0032029c00480bb005603145ea402b801e007c00c80a7001202ac4a58325008602d200cc01f001e02ac1cc802b003202ec01e89608057003c00f894b018a254459280390171007e04180e1003e00640158325011a010e1cc839d01ba0ddc51e808a8057003c015801e808303740e6803e805700fc0018399005600f60e281cd06ee0372015c0210571007e00f808300720e6401f800f007a01640158062807b003c43080af01523af47058e8301b900e61cc84b5000d007e0418009001e016401c803d003e2c9405e403d801e01645ea800f008d00e6004800f00b200e40238bd480733a14491402b81a200aa009c6611bb62f544b08039096e0a6c23981551566127c06b845f01ba004c09f8d351d5608c44b2402d869a0c740164031831e036a016c3fd099d00a65e08068802b0224041804716490036004809b000d002606f800180020174004400185520002004c00d013a017c042800f0112007405f80a300c6002406e8059002a00f404340018012007406e80a300c6003404e805f059e003c02c8029045627cc77980cd0af6081c33a834906be0d8413f819700e60002014c00901ba0074051806306622d3c507813906920d7c1b08277002e13442028809038a0592006c00d001e00a2000c3010001003604e800900be037419c800d037e036a006c01d00c6003c02c80831c16014c003400981c2003423980410011003600e8063001a020a014c06d01050026041800f00b2027402f801d00c6028c15a802d0552010c014819f01b63bcc115825b010e1344004402d80da007402c80630106021414c808900be016c33e80c9038a00c40468069005a119420085071a6a0dbc0ad8aac80db007402c80e500c5016e5c08084809707140e68c0901b9011e078808280672d5c02f401188be0044034401f80da034403a400b80d21354005801f0066021c3d084a3011100ce26c8082803f136c046400b89aa027a001c019000601a4005808308c600bc02f8085001e016433e8299038a2ec407c4019803a00ca001c2a90676000c196834900fa3a5406a40038272)) (q (ReplayFast.packedGroup 2 0x540018089011a00140058087002e002407e802880130014031800b010e000c006803f0012022c0448b8f00d1003611d80050006002c00b8015003e00341b0400b800e000465e800500c6000c06e8015011a02fc00f809d002200fc004800f0116016401082bb12c2007401180cf0196072422f80690016) (ReplayFast.packedGroup 0 0x10006001a000c3170001000e15380018002000c5c380068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26287 : (runProg 6 (evenMask 217) (s26287,get4 s26287 0) p26287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h84 h87 h104 h107 h109 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5323 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,(R Z6648 u116 116),Z1879,Z1879⟩,(R Z3123 u116 116)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5427 u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5846 u63 63) u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7256 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z519,(R Z5529 u36 36),Z519,Z519⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6120,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2504 u104 104) u111 111),Z7775,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R Z4613 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5668 u36 36) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6400,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2850 u23 23) u63 63),Z5054⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5783 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R Z6712 u116 116),Z1931,Z1931⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z340 7),Z5454,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R (R Z5867 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R Z7568 u28 28),Z2242,Z2242⟩,Z3610⟩,⟨⟨(R u76 Z587 76),Z5570,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6190,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2564,(R Z7850 u111 111),Z2564,Z2564⟩,Z4950⟩,⟨⟨(R Z780 u12 12),(R (R Z5689 u36 36) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u36 36),(R Z6456 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5383 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z5802 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6884,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z5478 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5984,Z1322,Z1322⟩,⟨(R Z2289 u107 107),(R Z7648 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3691⟩,⟨⟨Z620,Z5601,Z620,Z620⟩,⟨(R u126 Z1542 126),Z6252,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2631,(R (R Z4993 u36 36) u107 107)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5706 u36 36) u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6512,Z1758,Z1758⟩,(R u121 Z2958 121),(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z5402 u63 63) u127 127),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨Z473,(R Z5503 u117 117),Z473,Z473⟩,⟨Z1373,Z6036,Z1373,Z1373⟩,⟨Z2423,(R Z7753 u28 28),Z2423,Z2423⟩,Z3824⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5643 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6312 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2668,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u84 Z901 84),Z5741,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z6562 u28 28) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3033 57),(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5334,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R (R (R Z5767 u63 63) u109 109) u127 127),Z958,Z958⟩,⟨Z1893,(R Z6668 u116 116),Z1893,Z1893⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z302 7),(R Z5431 u36 36),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u87 Z1212 87),(R (R Z5852 u63 63) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2180,(R Z7367 u111 111),Z2180,Z2180⟩,Z3501⟩,⟨⟨(R u76 Z574 76),Z5540,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1432 76),(R Z6132 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2509 57),(R Z7782 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5673 u36 36) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z6410 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2878,(R Z5199 u107 107)⟩⟩,⟨⟨⟨Z35,Z5371,Z35,Z35⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5787 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6720,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u7 Z344 7),(R (R Z5463 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z7590 u28 28),Z2254,Z2254⟩,Z3635⟩,⟨⟨(R u76 Z591 76),Z5578,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1490,Z6208,Z1490,Z1490⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4957 u107 107)⟩,⟨⟨Z800,(R Z5693 u36 36),Z800,Z800⟩,⟨Z1741,Z6472,Z1741,Z1741⟩,(R u57 Z2940 57),(R Z5248 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5388 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6888,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372⟩,⟨⟨Z440,Z5488,Z440,Z440⟩,⟨Z1338,(R Z5992 u28 28),Z1338,Z1338⟩,⟨Z2313,Z7653,Z2313,Z2313⟩,Z3725⟩,⟨⟨Z631,Z5615,Z631,Z631⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,Z2655,(R Z4999 u36 36)⟩,⟨⟨Z873,Z5714,Z873,Z873⟩,⟨Z1762,(R Z6524 u111 111),Z1762,Z1762⟩,(R u121 Z2962 121),(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5407 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5828 u109 109) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u57 Z2102 57),(R Z6997 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3427⟩,⟨⟨(R u76 Z479 76),(R (R Z5508 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1388,Z6056,Z1388,Z1388⟩,⟨Z2454,(R (R Z7759 u28 28) u104 104),Z2454,Z2454⟩,Z3868⟩,⟨⟨Z679,(R (R Z5651 u63 63) u127 127),Z679,Z679⟩,⟨Z1638,(R Z6332 u104 104),Z1638,Z1638⟩,Z2732,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u84 Z905 84),Z5745,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,(R u121 Z3059 121),(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5351 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),Z5772,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z6682 u104 104) u116 116),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z310 7),(R Z5444 u36 36),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1221 84),(R Z5858 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2187,(R Z7452 u28 28),Z2187,Z2187⟩,Z3517⟩,⟨⟨(R u76 Z578 76),(R Z5553 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6152 u104 104),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u57 Z2524 57),(R (R Z7789 u104 104) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z5677 u36 36) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z6428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2897,Z5212⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5375,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u23 23),(R (R Z5791 u107 107) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6788 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3322⟩,⟨⟨(R u1 Z396 1),Z5468,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5964,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2280,(R (R Z7594 u28 28) u111 111),Z2280,Z2280⟩,Z3644⟩,⟨⟨(R u76 Z595 76),(R (R Z5585 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1498,(R Z6222 u111 111),Z1498,Z1498⟩,(R (R Z2608 u116 116) u118 118),Z4964⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,(R Z6484 u111 111),Z1749,Z1749⟩,(R u57 Z2947 57),(R Z5253 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5393 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5811 u107 107) u117 117),Z1108,Z1108⟩,⟨Z2045,Z6892,Z2045,Z2045⟩,Z3378⟩,⟨⟨Z459,Z5492,Z459,Z459⟩,⟨Z1352,(R Z6012 u104 104),Z1352,Z1352⟩,⟨(R u126 Z2386 126),(R Z7686 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3750⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z6286 u116 116),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,Z2659,Z5014⟩,⟨⟨(R Z885 u20 20),(R Z5722 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,Z6532,Z1779,Z1779⟩,(R u126 (R u121 Z2996 121) 126),(R Z5290 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5413 u117 117),Z267,Z267⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7004 u104 104),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3445⟩,⟨⟨Z483,(R (R Z5520 u63 63) u127 127),Z483,Z483⟩,⟨Z1392,Z6080,Z1392,Z1392⟩,⟨Z2472,(R Z7765 u28 28),Z2472,Z2472⟩,(R Z4453 u117 117)⟩,⟨⟨Z689,(R Z5658 u36 36),Z689,Z689⟩,⟨Z1654,Z6348,Z1654,Z1654⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z910,Z5750,Z910,Z910⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6596 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5357 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),Z5777,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6700,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z336 7),(R Z5449 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5862 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7532,Z2198,Z2198⟩,Z3545⟩,⟨⟨(R u76 Z582 76),(R Z5559 u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1447,Z6176,Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R (R Z7794 u111 111) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z772,(R (R Z5682 u36 36) u109 109),Z772,Z772⟩,⟨Z1712,(R Z6440 u111 111),Z1712,Z1712⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5219⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5379,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5796 u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3327⟩,⟨⟨(R u65 Z421 65),(R (R Z5472 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5974,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),(R Z7603 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651⟩,⟨⟨Z599,(R Z5593 u36 36),Z599,Z599⟩,⟨(R u126 Z1535 126),Z6236,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2619,Z4977⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5701 u36 36) u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,(R Z6494 u28 28),Z1754,Z1754⟩,(R u121 Z2954 121),Z5266⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5398,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1125 u118 118),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2054,(R Z6896 u104 104),Z2054,Z2054⟩,Z3385⟩,⟨⟨(R u76 Z467 76),Z5497,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6022 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2393 126),(R (R Z7738 u28 28) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3794⟩,⟨⟨Z654,(R (R Z5637 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1602 u79 79) u127 127),Z6300,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R Z2663 u116 116),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u84 Z894 84),Z5732,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,(R (R Z6550 u28 28) u104 104),Z1791,Z1791⟩,(R u57 Z3020 57),Z5296⟩⟩,⟨⟨⟨Z291,(R (R Z5417 u63 63) u127 127),Z291,Z291⟩,⟨Z1196,Z5840,Z1196,Z1196⟩,⟨Z2151,(R Z7142 u111 111),Z2151,Z2151⟩,Z3470⟩,⟨⟨Z491,(R (R Z5524 u36 36) u109 109),Z491,Z491⟩,⟨(R u76 Z1423 76),Z6100,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7769,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4577⟩,⟨⟨Z701,(R (R Z5663 u36 36) u107 107),Z701,Z701⟩,⟨Z1658,Z6368,Z1658,Z1658⟩,Z2826,Z5048⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5756 u107 107),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1871,Z6628,Z1871,Z1871⟩,(R Z3118 u116 116),(R Z5319 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u84 Z948 84) 87),(R Z5761 u109 109),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1883,Z6652,Z1883,Z1883⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5428,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2164,(R Z7322 u28 28),Z2164,Z2164⟩,Z3491⟩,⟨⟨(R u76 Z522 76),(R Z5530 u36 36),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1429 84),Z6124,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2505 u104 104) u111 111),Z7776,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,(R Z4615 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z5669 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z6404,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2851 u23 23) u63 63),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5363,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5784 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z341 7),Z5457,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,(R Z7578 u28 28),Z2243,Z2243⟩,Z3613⟩,⟨⟨(R u76 Z588 76),(R (R Z5571 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6192,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2576,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),(R Z5690 u36 36),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1735 u36 36),Z6460,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2928 u104 104) u118 118),Z5233⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5384 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5803 u107 107) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6885,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z5479 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,Z5986,Z1331,Z1331⟩,⟨Z2306,(R (R Z7649 u28 28) u111 111),Z2306,Z2306⟩,Z3692⟩,⟨⟨Z621,Z5606,Z621,Z621⟩,⟨(R u126 Z1544 126),(R Z6256 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2632,(R Z4995 u36 36)⟩,⟨⟨Z859,(R (R (R Z5707 u36 36) u63 63) u127 127),Z859,Z859⟩,⟨Z1759,(R Z6514 u104 104),Z1759,Z1759⟩,(R u121 Z2959 121),Z5274⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5403,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5823 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u57 Z2089 57),(R Z6957 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415⟩,⟨⟨Z476,(R (R (R Z5505 u63 63) u117 117) u127 127),Z476,Z476⟩,⟨Z1379,Z6044,Z1379,Z1379⟩,⟨(R Z2425 u63 63),(R (R Z7754 u28 28) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3825⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5646 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6316,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2671,(R Z5026 u107 107)⟩,⟨⟨(R u84 Z902 84),(R (R Z5742 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z6566 u28 28),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u57 Z3034 57),Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5336 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z997 84),Z5769,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,Z6672,Z1894,Z1894⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z303 7),Z5437,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u84 Z1213 84) 87),(R Z5853 u117 117),(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,⟨Z2183,(R Z7396 u111 111),Z2183,Z2183⟩,Z3503⟩,⟨⟨(R u76 Z575 76),Z5548,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6136,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2512 57),(R Z7784 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z5674 u36 36) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z6412 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2884,Z5206⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5372 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5788 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1957,(R Z6721 u28 28),Z1957,Z1957⟩,Z3319⟩,⟨⟨Z387,(R Z5464 u107 107),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5872 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7591 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3637⟩,⟨⟨(R u76 Z592 76),(R (R Z5580 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1495,Z6212,Z1495,Z1495⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4960⟩,⟨⟨(R u76 Z803 76),(R (R Z5694 u36 36) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1743,(R Z6474 u104 104),Z1743,Z1743⟩,(R u57 Z2941 57),(R (R Z5249 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5807 u107 107) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373⟩,⟨⟨Z446,Z5489,Z446,Z446⟩,⟨Z1339,Z5996,Z1339,Z1339⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7657 u111 111),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3726⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5616 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,Z2656,(R (R (R Z5001 u36 36) u63 63) u127 127)⟩,⟨⟨Z881,(R (R Z5716 u63 63) u127 127),Z881,Z881⟩,⟨Z1763,(R Z6526 u116 116),Z1763,Z1763⟩,(R u121 Z2963 121),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5409,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2105,(R (R Z6998 u28 28) u111 111),Z2105,Z2105⟩,Z3428⟩,⟨⟨(R u76 Z480 76),(R Z5509 u36 36),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1389,Z6060,Z1389,Z1389⟩,⟨Z2459,(R (R Z7762 u28 28) u104 104),Z2459,Z2459⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z680,(R (R Z5652 u63 63) u127 127),Z680,Z680⟩,⟨Z1640,(R Z6340 u111 111),Z1640,Z1640⟩,Z2735,Z5036⟩,⟨⟨(R u84 Z906 84),(R (R Z5746 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1853,(R Z6584 u104 104),Z1853,Z1853⟩,(R (R Z3069 u107 107) u127 127),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5353 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z6684 u104 104) u116 116),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5445 u36 36) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1223,Z1223⟩,⟨Z2188,(R Z7491 u28 28),Z2188,Z2188⟩,Z3519⟩,⟨⟨(R u76 Z579 76),(R Z5556 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 Z1438 84),(R Z6160 u111 111),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z7790 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4709 u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5678 u36 36) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z6430 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z5215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1049 u23 23),(R (R Z5793 u107 107) u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6795,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),(R Z5469 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5968,Z1282,Z1282⟩,⟨(R u76 Z2281 76),(R (R Z7595 u28 28) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨(R u76 Z596 76),(R (R Z5586 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1499,(R Z6224 u111 111),Z1499,Z1499⟩,(R Z2611 u118 118),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5698 u36 36) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,(R Z6486 u116 116),Z1750,Z1750⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5255 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5395 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5812 u107 107) u117 117),Z1114,Z1114⟩,⟨Z2046,Z6893,Z2046,Z2046⟩,Z3380⟩,⟨⟨Z460,(R (R Z5493 u63 63) u127 127),Z460,Z460⟩,⟨Z1355,Z6016,Z1355,Z1355⟩,⟨(R u126 Z2388 126),(R Z7687 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3754⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5625 u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1580,(R Z6288 u116 116),Z1580,Z1580⟩,(R Z2660 u116 116),Z5018⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1787 u36 36),(R Z6536 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z5291 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5414 u63 63) u117 117) u127 127),Z268,Z268⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2136,(R Z7006 u111 111),Z2136,Z2136⟩,Z3446⟩,⟨⟨Z484,(R Z5521 u36 36),Z484,Z484⟩,⟨Z1393,(R Z6084 u104 104),Z1393,Z1393⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4485 u36 36)⟩,⟨⟨Z692,(R (R Z5659 u36 36) u117 117),Z692,Z692⟩,⟨Z1655,Z6356,Z1655,Z1655⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z5042⟩,⟨⟨Z915,(R (R Z5751 u63 63) u127 127),Z915,Z915⟩,⟨(R Z1868 u116 116),Z6600,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5315 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5358 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R Z6704 u111 111) u116 116),Z1924,Z1924⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z337 7),(R Z5451 u36 36),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5863 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,(R Z7537 u116 116),Z2204,Z2204⟩,Z3546⟩,⟨⟨(R u76 Z583 76),(R (R Z5562 u109 109) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1459,Z6180,Z1459,Z1459⟩,⟨(R u121 Z2548 121),(R Z7795 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4941⟩,⟨⟨Z774,(R (R (R (R Z5686 u36 36) u63 63) u109 109) u127 127),Z774,Z774⟩,⟨Z1720,(R Z6444 u116 116),Z1720,Z1720⟩,Z2913,Z5220⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5380,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5798 u107 107) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6853 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3328⟩,⟨⟨(R u65 Z422 65),(R Z5474 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5976,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2286 76),Z7604,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3661⟩,⟨⟨Z609,(R Z5595 u36 36),Z609,Z609⟩,⟨(R u126 Z1536 126),Z6240,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2620,Z4989⟩,⟨⟨(R u65 Z840 65),(R (R Z5702 u36 36) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z6496 u28 28),Z1755,Z1755⟩,(R u121 Z2955 121),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5399 u117 117),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1126 u118 118),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2055 u36 36),Z6897,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3386⟩,⟨⟨(R u76 Z469 76),(R (R Z5498 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6028,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2394 126),(R Z7740 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3818⟩,⟨⟨Z657,(R Z5639 u117 117),Z657,Z657⟩,⟨Z1606,Z6304,Z1606,Z1606⟩,(R Z2664 u116 116),(R Z5022 u107 107)⟩,⟨⟨Z895,(R (R Z5737 u63 63) u127 127),Z895,Z895⟩,⟨Z1794,(R (R Z6552 u28 28) u104 104),Z1794,Z1794⟩,(R u57 Z3021 57),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5418,Z292,Z292⟩,⟨Z1197,Z5841,Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7158 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z493,(R Z5525 u36 36),Z493,Z493⟩,⟨(R u84 Z1425 84),Z6104,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2499,(R Z7771 u104 104),Z2499,Z2499⟩,Z4579⟩,⟨⟨Z702,(R Z5665 u36 36),Z702,Z702⟩,⟨Z1659,Z6380,Z1659,Z1659⟩,Z2828,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z5757 u107 107) u117 117),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1873,Z6632,Z1873,Z1873⟩,(R Z3119 u116 116),Z5320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u84 Z950 84) 87),(R (R Z5764 u109 109) u117 117),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1885,(R Z6656 u104 104),Z1885,Z1885⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5429,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5850,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2171,(R Z7340 u111 111),Z2171,Z2171⟩,Z3498⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z5531 u36 36) u63 63) u127 127),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u76 Z1430 76),Z6126,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2506 u104 104),(R Z7779 u111 111),(R Z2506 u104 104),(R Z2506 u104 104)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5670 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z6406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u87 Z2858 87),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5364 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6717,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z342 7),Z5458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R Z5869 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z7588 u28 28),Z2245,Z2245⟩,Z3632⟩,⟨⟨(R u76 Z589 76),Z5575,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6196 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4954 u36 36)⟩,⟨⟨(R u76 Z796 76),(R Z5691 u36 36),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1739,Z6464,Z1739,Z1739⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z5245⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5386 u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5804 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6886,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5988,Z1336,Z1336⟩,⟨Z2308,(R Z7651 u28 28),Z2308,Z2308⟩,Z3696⟩,⟨⟨Z623,(R (R Z5607 u63 63) u127 127),Z623,Z623⟩,⟨(R u126 Z1545 126),Z6260,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2651,(R Z4996 u36 36)⟩,⟨⟨Z864,(R Z5708 u107 107),Z864,Z864⟩,⟨Z1760,(R Z6516 u104 104),Z1760,Z1760⟩,(R u121 Z2960 121),Z5275⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5405,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5826 u109 109),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2095 57),(R Z6961 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u76 Z477 76),Z5506,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1381,Z6048,Z1381,Z1381⟩,⟨(R Z2426 u63 63),(R Z7755 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3854⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5647 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6328,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2677,(R Z5027 u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z5743 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6568 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z3046 121),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5338,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z998 84),(R Z5770 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,(R Z6674 u104 104),Z1895,Z1895⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z304 7),Z5441,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u84 Z1215 84) 87),Z5855,(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,⟨Z2185,(R Z7413 u28 28),Z2185,Z2185⟩,Z3505⟩,⟨⟨(R u76 Z576 76),Z5549,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1435 84),Z6148,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),(R Z7785 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z5675 u36 36) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6416,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2885,(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5373 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R Z5789 u107 107) u109 109),Z1032,Z1032⟩,⟨(R (R Z1971 u104 104) u118 118),Z6730,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3320⟩,⟨⟨(R u1 Z389 1),Z5466,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z7592 u28 28) u104 104),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3641⟩,⟨⟨(R u76 Z593 76),(R Z5581 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1496,(R Z6214 u104 104),Z1496,Z1496⟩,Z2596,Z4961⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5695 u36 36),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1744,(R Z6476 u104 104),Z1744,Z1744⟩,(R u57 Z2945 57),(R Z5251 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5390 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5808 u107 107),Z1103,Z1103⟩,⟨Z2038,Z6890,Z2038,Z2038⟩,Z3375⟩,⟨⟨Z450,(R Z5490 u117 117),Z450,Z450⟩,⟨Z1340,Z6008,Z1340,Z1340⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7658 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3727⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5619 u107 107),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1556,(R Z6276 u104 104),Z1556,Z1556⟩,Z2657,Z5002⟩,⟨⟨Z882,(R Z5718 u107 107),Z882,Z882⟩,⟨Z1764,(R Z6528 u116 116),Z1764,Z1764⟩,(R u121 Z2964 121),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5410,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5832 u109 109) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u121 Z2117 121),(R Z7000 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R u76 Z481 76),(R Z5513 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1390,(R Z6064 u28 28),Z1390,Z1390⟩,⟨Z2461,(R (R Z7763 u28 28) u111 111),Z2461,Z2461⟩,Z4329⟩,⟨⟨Z682,(R (R Z5654 u36 36) u107 107),Z682,Z682⟩,⟨Z1649,(R Z6342 u116 116),Z1649,Z1649⟩,Z2738,Z5037⟩,⟨⟨Z907,(R Z5748 u117 117),Z907,Z907⟩,⟨Z1859,(R Z6590 u111 111),Z1859,Z1859⟩,Z3071,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5354 u36 36) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),Z5774,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6688 u104 104),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5447 u36 36),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u84 Z1226 84),Z5860,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2194,Z7492,Z2194,Z2194⟩,Z3521⟩,⟨⟨(R u76 Z580 76),(R Z5557 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),Z6168,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2541 121),(R Z7791 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z758,(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z6432 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5216⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5377,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1051 87),(R (R Z5794 u107 107) u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z1975 u118 118),(R Z6808 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3325⟩,⟨⟨(R u65 Z415 65),Z5470,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5970,Z1288,Z1288⟩,⟨Z2282,(R Z7596 u28 28),Z2282,Z2282⟩,Z3647⟩,⟨⟨(R u76 Z597 76),(R Z5588 u36 36),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1530 126),(R Z6228 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2612 u116 116) u118 118),Z4968⟩,⟨⟨(R u1 Z823 1),(R Z5699 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R Z6488 u116 116),Z1752,Z1752⟩,(R u121 Z2950 121),(R (R (R Z5257 u36 36) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1119,Z1119⟩,⟨(R Z2052 u36 36),Z6894,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3382⟩,⟨⟨(R Z461 u12 12),Z5494,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z6018 u111 111),Z1358,Z1358⟩,⟨(R u126 Z2390 126),(R Z7693 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3756⟩,⟨⟨Z652,(R (R (R Z5631 u63 63) u109 109) u127 127),Z652,Z652⟩,⟨(R u87 Z1584 87),Z6292,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R Z2661 u116 116),Z5019⟩,⟨⟨(R u84 Z891 84),(R Z5730 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1788 u36 36),(R Z6544 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 (R u121 Z2998 121) 126),Z5292⟩⟩,⟨⟨⟨Z269,Z5415,Z269,Z269⟩,⟨(R u87 Z1177 87),Z5838,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2140,(R Z7027 u104 104),Z2140,Z2140⟩,Z3447⟩,⟨⟨Z485,(R Z5522 u36 36),Z485,Z485⟩,⟨Z1421,(R Z6092 u111 111),Z1421,Z1421⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7767 u28 28) u111 111),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4561⟩,⟨⟨Z699,(R Z5661 u36 36),Z699,Z699⟩,⟨Z1656,Z6360,Z1656,Z1656⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z5045⟩,⟨⟨Z917,(R (R Z5752 u63 63) u127 127),Z917,Z917⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6612 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5360 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R Z5779 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,(R Z6708 u111 111),Z1925,Z1925⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z338 7),(R Z5452 u36 36),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R Z5864 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z7538,Z2207,Z2207⟩,Z3547⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1461,Z6184,Z1461,Z1461⟩,⟨(R Z2556 u117 117),(R Z7796 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4946⟩,⟨⟨Z778,(R Z5687 u36 36),Z778,Z778⟩,⟨Z1729,Z6448,Z1729,Z1729⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5381 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R Z5799 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z5475 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5978,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u76 Z2287 76),(R Z7646 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3663⟩,⟨⟨Z615,(R Z5596 u36 36),Z615,Z615⟩,⟨(R u126 Z1539 126),Z6244,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2623,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6500,Z1756,Z1756⟩,(R u121 Z2956 121),(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5400,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1127 u118 118),(R Z5817 u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2056 u36 36),(R Z6898 u111 111),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3388⟩,⟨⟨(R u76 Z470 76),Z5500,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6030,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2402,(R (R Z7743 u28 28) u104 104),Z2402,Z2402⟩,Z3821⟩,⟨⟨Z663,Z5641,Z663,Z663⟩,⟨Z1614,Z6306,Z1614,Z1614⟩,Z2665,(R Z5023 u107 107)⟩,⟨⟨Z897,Z5738,Z897,Z897⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z6558 u28 28) u111 111),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u57 Z3022 57),(R Z5299 u117 117)⟩⟩,⟨⟨⟨Z293,(R Z5419 u36 36),Z293,Z293⟩,⟨Z1198,(R (R Z5842 u63 63) u127 127),Z1198,Z1198⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7217 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨(R Z514 u12 12),(R Z5526 u36 36),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),Z6108,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z7773 u111 111),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,(R Z4603 u107 107)⟩,⟨⟨Z703,(R Z5666 u36 36),Z703,Z703⟩,⟨(R u1 Z1663 1),(R Z6382 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2848 u23 23),(R Z5051 u117 117)⟩,⟨⟨(R Z943 u23 23),(R Z5758 u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1876,(R Z6636 u104 104),Z1876,Z1876⟩,Z3120,Z5321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5326 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z5766 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,(R Z6664 u111 111),Z1888,Z1888⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z5430 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u87 (R u84 Z1209 84) 87),(R (R Z5851 u63 63) u127 127),(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,⟨Z2177,(R (R Z7359 u28 28) u111 111),Z2177,Z2177⟩,Z3500⟩,⟨⟨(R u76 Z573 76),(R Z5534 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1431 84),Z6128,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,(R Z7780 u116 116),Z2507,Z2507⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6408,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z5193⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5367,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5786,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6718,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨(R u7 Z343 7),Z5462,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z7589 u28 28),Z2248,Z2248⟩,Z3633⟩,⟨⟨(R u76 Z590 76),(R (R Z5576 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1485,Z6200,Z1485,Z1485⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4956⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1740,Z6468,Z1740,Z1740⟩,(R u57 Z2939 57),(R Z5247 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5387 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5805 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6887,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359⟩,⟨⟨Z436,(R (R (R Z5487 u63 63) u109 109) u127 127),Z436,Z436⟩,⟨Z1337,(R Z5990 u28 28),Z1337,Z1337⟩,⟨Z2310,Z7652,Z2310,Z2310⟩,Z3706⟩,⟨⟨Z625,Z5614,Z625,Z625⟩,⟨(R u126 Z1546 126),Z6264,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2652,(R Z4997 u36 36)⟩,⟨⟨Z869,Z5710,Z869,Z869⟩,⟨Z1761,Z6518,Z1761,Z1761⟩,(R u121 Z2961 121),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5406,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2100 57),Z6976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3425⟩,⟨⟨(R u76 Z478 76),(R (R Z5507 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1384,Z6052,Z1384,Z1384⟩,⟨(R Z2427 u63 63),(R (R Z7756 u28 28) u111 111),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3866⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z6330 u104 104),Z1637,Z1637⟩,(R (R Z2689 u20 20) u36 36),(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 Z904 84),Z5744,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1846,Z6576,Z1846,Z1846⟩,(R u121 Z3048 121),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5350,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),Z5771,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R (R Z6680 u104 104) u111 111),Z1897,Z1897⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5442 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1219 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2186,(R (R Z7450 u28 28) u111 111),Z2186,Z2186⟩,Z3506⟩,⟨⟨(R u76 Z577 76),(R (R Z5550 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1436 76),(R Z6150 u104 104),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2518 57),(R (R Z7788 u104 104) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4695 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z6424,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2888,(R Z5210 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5374 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u23 23),(R (R Z5790 u107 107) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1972 u104 104),Z6757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3321⟩,⟨⟨(R u1 Z392 1),Z5467,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5960,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2279,(R Z7593 u28 28),Z2279,Z2279⟩,Z3642⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1497,Z6218,Z1497,Z1497⟩,(R (R Z2607 u116 116) u118 118),Z4963⟩,⟨⟨Z811,(R Z5696 u36 36),Z811,Z811⟩,⟨Z1746,Z6480,Z1746,Z1746⟩,(R u57 Z2946 57),(R Z5252 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5391 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨Z2044,(R Z6891 u28 28),Z2044,Z2044⟩,Z3376⟩,⟨⟨Z457,Z5491,Z457,Z457⟩,⟨Z1341,(R Z6010 u104 104),Z1341,Z1341⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7659,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3729⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5622 u107 107),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1559,(R Z6284 u111 111),Z1559,Z1559⟩,Z2658,(R Z5012 u107 107)⟩,⟨⟨Z884,(R Z5719 u107 107),Z884,Z884⟩,⟨Z1765,Z6530,Z1765,Z1765⟩,(R u126 (R u121 Z2992 121) 126),(R Z5285 u109 109)⟩⟩,⟨⟨⟨Z247,(R (R Z5411 u63 63) u127 127),Z247,Z247⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2119 121),Z7002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R u76 Z482 76),Z5519,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1391,Z6068,Z1391,Z1391⟩,⟨Z2463,(R (R Z7764 u28 28) u116 116),Z2463,Z2463⟩,Z4331⟩,⟨⟨Z683,(R Z5656 u36 36),Z683,Z683⟩,⟨Z1653,(R Z6344 u116 116),Z1653,Z1653⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5040⟩,⟨⟨Z909,(R (R (R Z5749 u63 63) u117 117) u127 127),Z909,Z909⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6592 u111 111),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3079,(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5356 u36 36),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5776,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z6690 u111 111),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5448 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5861 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2196,(R Z7527 u28 28),Z2196,Z2196⟩,Z3524⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6172,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2542 121),Z7793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4925 u36 36)⟩,⟨⟨Z761,(R (R Z5680 u36 36) u109 109),Z761,Z761⟩,⟨Z1706,(R Z6438 u111 111),Z1706,Z1706⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5378 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1054,Z1054⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6844 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3326⟩,⟨⟨(R u65 Z418 65),Z5471,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z5972,Z1296,Z1296⟩,⟨(R u76 Z2283 76),Z7597,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3649⟩,⟨⟨(R u76 Z598 76),(R Z5591 u36 36),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1533 126),Z6232,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2613,(R Z4971 u109 109)⟩,⟨⟨(R u1 Z825 1),(R Z5700 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1753,Z6492,Z1753,Z1753⟩,(R u121 Z2953 121),(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5397,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5814 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2053 u36 36),Z6895,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3384⟩,⟨⟨(R Z462 u12 12),Z5496,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1359,(R Z6020 u111 111),Z1359,Z1359⟩,⟨(R u126 Z2391 126),(R Z7723 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3757⟩,⟨⟨Z653,Z5636,Z653,Z653⟩,⟨(R u87 Z1590 87),Z6296,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R Z2662 u116 116),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1790 u36 36),(R Z6548 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z3018,(R Z5294 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5416 u63 63) u127 127),Z270,Z270⟩,⟨Z1182,(R Z5839 u117 117),Z1182,Z1182⟩,⟨Z2145,(R Z7097 u28 28),Z2145,Z2145⟩,Z3469⟩,⟨⟨Z486,(R (R Z5523 u36 36) u107 107),Z486,Z486⟩,⟨(R u84 Z1422 84),(R Z6096 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z7768 u28 28) u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4563⟩,⟨⟨Z700,(R (R (R Z5662 u36 36) u63 63) u127 127),Z700,Z700⟩,⟨Z1657,(R Z6364 u28 28),Z1657,Z1657⟩,Z2825,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5754 u107 107),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6620 u111 111),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5318 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5361 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6710 u116 116),Z1928,Z1928⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u171 171),(R Z7565 u111 111),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3550⟩,⟨⟨(R u76 Z585 76),Z5566,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1464,Z6188,Z1464,Z1464⟩,⟨Z2560,(R Z7845 u104 104),Z2560,Z2560⟩,(R Z4948 u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z5688 u36 36),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1732,Z6452,Z1732,Z1732⟩,(R (R Z2926 u116 116) u118 118),Z5224⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5382 u107 107) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6882 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z5476 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5980,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2288 76),(R (R Z7647 u28 28) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3689⟩,⟨⟨Z618,(R (R (R Z5597 u36 36) u63 63) u127 127),Z618,Z618⟩,⟨(R u126 Z1541 126),Z6248,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2626,(R Z4992 u36 36)⟩,⟨⟨(R u65 Z845 65),(R Z5705 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6508,Z1757,Z1757⟩,(R u121 Z2957 121),Z5270⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5401,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1128 u118 118),(R Z5820 u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,Z3390⟩,⟨⟨Z472,(R (R Z5502 u63 63) u127 127),Z472,Z472⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨Z2405,(R Z7750 u28 28),Z2405,Z2405⟩,Z3823⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z5642 u63 63) u127 127),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6308,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2667,(R Z5024 u107 107)⟩,⟨⟨Z899,Z5740,Z899,Z899⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z6560 u28 28) u111 111),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3032 57),Z5301⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5423 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1202,Z5844,Z1202,Z1202⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7253 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3475⟩,⟨⟨(R Z515 u12 12),(R Z5527 u36 36),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,Z6112,Z1427,Z1427⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z7774 u116 116),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,(R Z4611 u107 107)⟩,⟨⟨Z704,(R Z5667 u36 36),Z704,Z704⟩,⟨(R u1 Z1666 1),(R Z6394 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2849 u23 23) u63 63),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z5759 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1877,(R Z6644 u111 111),Z1877,Z1877⟩,(R Z3121 u116 116),Z5322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26287 ok26287)
