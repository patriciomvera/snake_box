import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21823 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130507971080994852) (lf 155653) (lf 155653)) (lf 8707709974640019669132) (lf 6510321693) (lf 3244369)) (node (node (lf 14027071633) (lf 1130534362313244752) (lf 14027071633) (lf 14027071633)) (lf 35738356244527) (lf 135805726941383) (lf 102265050841116)) (node (node (lf 18143888236557) (lf 999903580947726358) (lf 18143888236557) (lf 18143888236557)) (lf 48933166964805) (lf 1666395640378834994) (lf 8486403096093294919738)) (node (node (lf 6778298403) (lf 1044957171152650288) (lf 6778298403) (lf 6778298403)) (lf 1513254010252492816) (lf 3219847) (lf 138004279394312))) (node (node (node (lf 2483101701) (lf 1130534359494672422) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 123710025179297) (lf 3490145)) (node (node (lf 10182981046450943836164) (lf 972868784883023880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 35738356162593) (lf 128108608659657) (lf 105564659515436)) (node (node (lf 2214846487) (lf 7969741127546529169444) (lf 2214846487) (lf 2214846487)) (lf 128107132035271) (lf 991349) (lf 8634058121173113978952)) (node (node (lf 126455515504802) (lf 972891881070067792) (lf 126455515504802) (lf 126455515504802)) (lf 1744981) (lf 3260685) (lf 1130485979774369812))) (node (node (node (lf 1206988890464952324) (lf 138003608895536) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 105564995944592) (lf 7181492323) (lf 3391859)) (node (node (lf 12416458901) (lf 127550328700936) (lf 12416458901) (lf 12416458901)) (lf 9445602264933595545776) (lf 13355929156955920744490) (lf 128656283091016)) (node (node (lf 1318945) (lf 999910178957115428) (lf 1318945) (lf 1318945)) (lf 15772278987) (lf 141303956185273) (lf 123159932829786)) (node (node (lf 10994736881380318601250) (lf 999910181238816838) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 8120901717) (lf 3211553) (lf 1130507970141470742))) (node (node (node (lf 113261375897744) (lf 138001997414468) (lf 113261375897744) (lf 113261375897744)) (lf 105015911276715) (lf 9003074085041039229092) (lf 3473789)) (node (node (lf 10404369013426501156891) (lf 1044936278015803404) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1017928978064261315) (lf 15906676909) (lf 128657893703776)) (node (node (lf 123708011454621) (lf 7969849215037097885734) (lf 123708011454621) (lf 123708011454621)) (lf 7449747535) (lf 2105533) (lf 137998775795720)) (node (lf 26941055131661) (lf 1117015867454554312) (lf 3506491) (lf 1130534358689366042)))) (node (node (node (node (lf 548883) (lf 138003608797220) (lf 548883) (lf 548883)) (lf 3288719399) (lf 123160269373646) (lf 3424597)) (node (node (lf 1812111379) (lf 1130534363923857512) (lf 1812111379) (lf 1812111379)) (lf 516155) (lf 9076843046387410583718) (lf 8265096193911231774748)) (node (node (lf 88521223397517) (lf 999903581216161818) (lf 88521223397517) (lf 88521223397517)) (lf 57729796874311) (lf 2007219) (lf 119859250413626)) (node (node (lf 94569074278532) (lf 122058542874686) (lf 94569074278532) (lf 94569074278532)) (lf 15101206729) (lf 3318163) (lf 1130491476795719692))) (node (node (node (lf 4630618117) (lf 138000118349866) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 123709622460577) (lf 3424613)) (node (node (lf 10537312389) (lf 972874282441244680) (lf 10537312389) (lf 10537312389)) (lf 106115691421873) (lf 128108541542600) (lf 125355869110316)) (node (node (lf 4228112407) (lf 7969786163542802956324) (lf 4228112407) (lf 4228112407)) (lf 118761216090310) (lf 2007269) (lf 125357748158536)) (node (node (lf 3288653833) (lf 122060287705176) (lf 3288653833) (lf 3288653833)) (lf 102762974726248130400632852) (lf 3244303) (lf 1130507970007253012))) (node (node (node (lf 10537246853) (lf 138002266783818) (lf 10537246853) (lf 10537246853)) (lf 12550824083) (lf 15369789603) (lf 3375481)) (node (node (lf 101165808402580) (lf 1044949469739221000) (lf 101165808402580) (lf 101165808402580)) (lf 9445602263833815416992) (lf 9224444023324234498218) (lf 123159530176596)) (node (node (lf 10625756950164884652048) (lf 7969786164642314584102) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1053962173398212802) (lf 9445854497302812229816) (lf 128657491050586)) (node (lf 102815948431523) (lf 53332287332425) (lf 3162411) (lf 1130534358420930582))) (node (node (node (lf 3288473613) (lf 1130514570432561222) (lf 3288473613) (lf 3288473613)) (lf 9224227824150620029082) (lf 61029942616135) (lf 3408255)) (node (node (lf 102814874558611) (lf 828753600833699860) (lf 102814874558611) (lf 102814874558611)) (lf 11953940559313576148996) (lf 7449960527) (lf 128658162139236)) (node (node (lf 2885984291) (lf 936849888971980842) (lf 2885984291) (lf 2885984291)) (lf 14027448523) (lf 3129454) (lf 137999849668616)) (node (lf 97318390292645) (lf 12765561280206010400794) (lf 3522881) (lf 1130500274231050272)))) (node (node (node (node (lf 1335429) (lf 101166210785318) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 123160269275294) (lf 3424599)) (node (node (lf 12013707411) (lf 122056528363528) (lf 12013707411) (lf 12013707411)) (lf 106115691405487) (lf 7047274597) (lf 116559775957036)) (node (node (lf 103914386137229) (lf 999895885037305888) (lf 103914386137229) (lf 103914386137229)) (lf 48933703852101) (lf 2023603) (lf 128655343566906)) (node (node (lf 125355869642884) (lf 114361557975108) (lf 125355869642884) (lf 125355869642884)) (lf 1728595) (lf 3178761) (lf 1130500272888872972))) (node (node (node (lf 11074117765) (lf 138003608846378) (lf 11074117765) (lf 11074117765)) (lf 4362477613) (lf 1153045214564909216) (lf 3457383)) (node (node (lf 954848892909928580) (lf 12348588040) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115691323553) (lf 61030211084363) (lf 116560715481146)) (node (node (lf 14966595743) (lf 891813892295540772) (lf 14966595743) (lf 14966595743)) (lf 1663051) (lf 2039929) (lf 8265123246295321624660)) (node (node (lf 7046832165) (lf 999907981678657598) (lf 7046832165) (lf 7046832165)) (lf 134154714497172) (lf 3195157) (lf 138003608666132))) (node (node (node (lf 647215) (lf 138001460527166) (lf 647215) (lf 647215)) (lf 170428463464486) (lf 1876069) (lf 3506553)) (node (node (lf 118759605141652) (lf 127558247841800) (lf 118759605141652) (lf 118759605141652)) (lf 5570601027) (lf 1941613) (lf 1736788)) (node (node (lf 106113677910173) (lf 101166210383910) (lf 106113677910173) (lf 106113677910173)) (lf 15839396042) (lf 2056411) (lf 136354475212896)) (node (lf 129205167022243) (lf 15101272277) (lf 3522861) (lf 1130496975293464602))) (node (node (node (lf 5435957257) (lf 1130531063107223622) (lf 5435957257) (lf 5435957257)) (lf 12685107373) (lf 13208364209916567371814) (lf 3539327)) (node (node (lf 120409073868947) (lf 999883789738131478) (lf 120409073868947) (lf 120409073868947)) (lf 12027736546106405347394) (lf 131407344877742) (lf 1917034)) (node (node (lf 12013838499) (lf 936849889374634032) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 25636487230) (lf 138001460477960)) (node (lf 97318390243469) (lf 1126021967331868874) (lf 3162439) (lf 1130512368859136032)))) (node (node (node (node (lf 1597603) (lf 1130512369261789222) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 53332287299617) (lf 3490139)) (node (node (lf 14161207443) (lf 972867685371379720) (lf 14161207443) (lf 14161207443)) (lf 864796144299262110) (lf 8121032805) (lf 128654404042796)) (node (node (lf 846763051944411276) (lf 122056528658464) (lf 846763051944411276) (lf 846763051944411276)) (lf 57729259970569) (lf 1859795) (lf 128655746220096)) (node (node (lf 11678310562) (lf 122059079745606) (lf 11678310562) (lf 11678310562)) (lf 14698586323) (lf 3326217) (lf 1130517865075179532))) (node (node (node (lf 1188989885118226436) (lf 138000521003056) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 864788446912544912) (lf 6913040483) (lf 3457387)) (node (node (lf 12416376981) (lf 127555697704968) (lf 12416376981) (lf 12416376981)) (lf 106115288670369) (lf 61030076604459) (lf 128655343566906)) (node (node (lf 12819095703) (lf 1044936279626416164) (lf 12819095703) (lf 12819095703)) (lf 1486246156383641666) (lf 141303956300009) (lf 125358553464916)) (node (node (lf 58827831877675) (lf 122059347279940) (lf 58827831877675) (lf 58827831877675)) (lf 188022394601494) (lf 3244315) (lf 1130493676490096662))) (node (node (node (lf 1695889) (lf 1130522266477199422) (lf 1695889) (lf 1695889)) (lf 34638576050203) (lf 107598678076773038304280612) (lf 3375485)) (node (node (lf 50031738724379) (lf 999895883695128588) (lf 50031738724379) (lf 50031738724379)) (lf 14161600707) (lf 15906726117) (lf 1785946)) (node (node (lf 12953329821) (lf 972878685722574886) (lf 12953329821) (lf 12953329821)) (lf 15839395980) (lf 2105595) (lf 136355146301546)) (node (lf 1053944578930204834) (lf 136904298930377) (lf 3424567) (lf 1130512368456482842))) (node (node (node (lf 10805715085) (lf 138003609108554) (lf 10805715085) (lf 10805715085)) (lf 12684992669) (lf 131407277777063) (lf 123155772080156)) (node (node (lf 981886983818403986) (lf 855785094336987158) (lf 981886983818403986) (lf 981886983818403986)) (lf 126457663258823) (lf 1076488969238724782) (lf 8486367067296275890234)) (node (node (lf 12013887651) (lf 1071957878195994672) (lf 12013887651) (lf 12013887651)) (lf 16040714439) (lf 141303889002688) (lf 138002668584968)) (node (lf 6936768500368374268044) (lf 6510321755) (lf 3162443) (lf 1130534359092019232))))) (node (node (node (node (node (lf 286725) (lf 1130512369127571492) (lf 286725) (lf 286725)) (lf 8707709976289488437388) (lf 6241820701) (lf 3342673)) (node (node (lf 14027202705) (lf 1103509466550960216) (lf 14027202705) (lf 14027202705)) (lf 4362592315) (lf 131407143297191) (lf 8633941003393546321948)) (node (node (lf 15944730714125) (lf 828753601236353050) (lf 15944730714125) (lf 15944730714125)) (lf 57729259987013) (lf 2023669) (lf 109963645616186)) (node (node (lf 6778363941) (lf 891817192172601406) (lf 6778363941) (lf 6778363941)) (lf 12396644407632502259728) (lf 3227907) (lf 138004682096648))) (node (node (node (lf 4630585349) (lf 1130500274902138922) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 123710025113761) (lf 3514795)) (node (node (lf 10537312403) (lf 122056931065864) (lf 10537312403) (lf 10537312403)) (lf 175926223028272) (lf 136904835915977) (lf 116559775957036)) (node (node (lf 4228128799) (lf 8560036937906308562980) (lf 4228128799) (lf 4228128799)) (lf 128107668906183) (lf 958565) (lf 119860189937736)) (node (node (lf 3288653861) (lf 122059750834256) (lf 3288653861) (lf 3288653861)) (lf 51133264076869) (lf 3293453) (lf 1130494775867523092))) (node (node (node (lf 95118293082253) (lf 1130531061630828592) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 15504023779) (lf 3424627)) (node (node (lf 14563942549) (lf 936857579513495560) (lf 14563942549) (lf 14563942549)) (lf 9445602264933595545760) (lf 131407411765419) (lf 1638472)) (node (node (lf 53328528777233) (lf 999917875538624548) (lf 53328528777233) (lf 53328528777233)) (lf 14698504387) (lf 136904835801273) (lf 125358956118106)) (node (node (lf 96218878664867) (lf 8560226107782356140102) (lf 96218878664867) (lf 96218878664867)) (lf 6510288969) (lf 3244321) (lf 1130512368188047382))) (node (node (node (lf 1187857) (lf 138003205521476) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 1099008066820260004) (lf 3506557)) (node (node (lf 10404369013426501148690) (lf 1071957875780075532) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 55531042054213) (lf 1941677) (lf 1835104)) (node (node (lf 15101075617) (lf 999917875672842278) (lf 15101075617) (lf 15101075617)) (lf 5302214727) (lf 2007229) (lf 137999044263944)) (node (lf 24741897609229) (lf 1794139) (lf 3522875) (lf 1130493677161185312)))) (node (node (node (node (lf 548899) (lf 1130534359360454692) (lf 548899) (lf 548899)) (lf 4228259887) (lf 1008928926708908190) (lf 3490133)) (node (node (lf 1812127763) (lf 122055186022408) (lf 1812127763) (lf 1812127763)) (lf 4228341791) (lf 9076870067985174806694) (lf 8265123215508996046876)) (node (node (lf 86322065875085) (lf 999889287967440928) (lf 86322065875085) (lf 86322065875085)) (lf 44535120453641) (lf 2056439) (lf 123157785346106)) (node (node (lf 125355869642914) (lf 1044939579503476798) (lf 125355869642914) (lf 125355869642914)) (lf 14027399313) (lf 3350935) (lf 1130493675819008012))) (node (node (node (lf 4630683653) (lf 1130512369530224682) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 141302345375905) (lf 3506533)) (node (node (lf 14295474325) (lf 122057602236424) (lf 14295474325) (lf 14295474325)) (lf 106115691389105) (lf 136355080093896) (lf 126455380754476)) (node (node (lf 10805829787) (lf 8560081973902582349860) (lf 10805829787) (lf 10805829787)) (lf 127557309112518) (lf 2007253) (lf 126457259802696)) (node (node (lf 7046832167) (lf 1071975470918910040) (lf 7046832167) (lf 7046832167)) (lf 102762974708232082422267924) (lf 3260687) (lf 1130512368053829652))) (node (node (node (lf 11611119757) (lf 138002669437008) (lf 11611119757) (lf 11611119757)) (lf 102266595197074) (lf 15772475619) (lf 3408249)) (node (node (lf 972878685320429716) (lf 122060286918664) (lf 972878685320429716) (lf 972878685320429716)) (lf 1597507) (lf 9224444023324234301610) (lf 125358553464916)) (node (node (lf 87046201075363972919820304) (lf 999895885439959078) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14027415693) (lf 9187586568371679461560) (lf 136354072559706)) (node (lf 129204227498147) (lf 66526963769429) (lf 3195179) (lf 1130491477735243802))) (node (node (node (lf 5435957261) (lf 1130517868967493702) (lf 5435957261) (lf 5435957261)) (lf 9224227824150619963546) (lf 61029942616103) (lf 3441023)) (node (node (lf 120407060603027) (lf 936849887495585812) (lf 120407060603027) (lf 120407060603027)) (lf 1630279) (lf 131407411994831) (lf 1867876)) (node (node (lf 2886000675) (lf 1071978768514269226) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 25636487230) (lf 138000118136840)) (node (lf 97318390292621) (lf 122610245066955) (lf 3547567) (lf 138001058627616)))) (node (node (node (node (lf 1597573) (lf 134702523793446) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 122610177917086) (lf 3490135)) (node (node (lf 14161191059) (lf 747687700647411720) (lf 14161191059) (lf 14161191059)) (lf 106115691405471) (lf 8121032807) (lf 119858310889516)) (node (node (lf 720662262378037388) (lf 936849888300892192) (lf 720662262378037388) (lf 720662262378037388)) (lf 57729796874309) (lf 2056419) (lf 116561118134336)) (node (node (lf 319523) (lf 118759604551748) (lf 319523) (lf 319523)) (lf 696403) (lf 3211529) (lf 1130507969470382092))) (node (node (node (lf 11074183301) (lf 1130531061228175402) (lf 11074183301) (lf 11074183301)) (lf 11215908654132681342992) (lf 1153045214564843680) (lf 3539303)) (node (node (lf 1237015) (lf 108863999754248) (lf 1237015) (lf 1237015)) (lf 141300197744817) (lf 61030211084331) (lf 119859250413626)) (node (node (lf 10671579287) (lf 936849888569327652) (lf 10671579287) (lf 10671579287)) (lf 58829979639883) (lf 1693419988130267224) (lf 119860995244116)) (node (node (lf 7046733833) (lf 8560262132181328658494) (lf 7046733833) (lf 7046733833)) (lf 134154915848340) (lf 3227925) (lf 1130534358286712852))) (node (node (node (lf 1216014783430770704) (lf 1130512370872401982) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16711688377) (lf 59930162520133) (lf 3539321)) (node (node (lf 1269787) (lf 828750301761896460) (lf 1269787) (lf 1269787)) (lf 6644342851) (lf 7315742821) (lf 123159932829786)) (node (node (lf 123705863954589) (lf 891813892429758502) (lf 123705863954589) (lf 123705863954589)) (lf 13960298636) (lf 2056379) (lf 128658162139236)) (node (lf 837765199746654370) (lf 136903762026697) (lf 3178801) (lf 1130500273828397082))) (node (node (node (lf 3288604689) (lf 1130534361642156102) (lf 3288604689) (lf 3288604689)) (lf 12685107357) (lf 131407277777123) (lf 94568469331996)) (node (node (lf 837756402579759250) (lf 828752501456273430) (lf 837756402579759250) (lf 837756402579759250)) (lf 113263121064130) (lf 1076488969238724782) (lf 2031736)) (node (node (lf 15235063971) (lf 972878686393663536) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 17249018081) (lf 16844881928)) (node (lf 130304007577765) (lf 1126021967331868826) (lf 3211591) (lf 1130514567882424352)))) (node (node (node (node (lf 106663500726404) (lf 1130514568285077542) (lf 106663500726404) (lf 106663500726404)) (lf 11879702699) (lf 1585320401323098192) (lf 3539291)) (node (node (lf 12013756563) (lf 1044925280483049480) (lf 12013756563) (lf 12013756563)) (lf 105565935485086) (lf 7047258185) (lf 1409068)) (node (node (lf 846764701413179532) (lf 8560262115688654241824) (lf 846764701413179532) (lf 846764701413179532)) (lf 48933703852041) (lf 1859763) (lf 8265096218100487585864)) (node (node (lf 126455515504802) (lf 1044943977549987910) (lf 126455515504802) (lf 126455515504802)) (lf 14295916739) (lf 3178765) (lf 1103500665357533196))) (node (node (node (lf 1155085) (lf 1130512369932877872) (lf 1155085) (lf 1155085)) (lf 105564995961004) (lf 7181475939) (lf 3285391)) (node (node (lf 14563860629) (lf 130854232637448) (lf 14563860629) (lf 14563860629)) (lf 141300197695665) (lf 58830516477995) (lf 1523770)) (node (node (lf 14966579351) (lf 1071957877390688292) (lf 14966579351) (lf 14966579351)) (lf 1486246157188972619) (lf 141303956299993) (lf 126458065109076)) (node (node (lf 10994520702001000833058) (lf 122059749982276) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1777753) (lf 3277083) (lf 1130494776001740822))) (node (node (node (lf 1433759) (lf 138003609010238) (lf 1433759) (lf 1433759)) (lf 1414164371814629418) (lf 107598678076771388835266596) (lf 3391869)) (node (node (lf 50031738740763) (lf 101164465553420) (lf 50031738740763) (lf 50031738740763)) (lf 15235342531) (lf 1941739) (lf 136354072559706)) (node (node (lf 15100813469) (lf 122058140074022) (lf 15100813469) (lf 15100813469)) (lf 1695823) (lf 2056429) (lf 138002266234954)) (node (lf 1053944579064422562) (lf 15101272265) (lf 3522871) (lf 1130514567479771162))) (node (node (node (lf 11879456909) (lf 1130534361910591562) (lf 11879456909) (lf 11879456909)) (lf 864795044787617948) (lf 135805324288199) (lf 125354795368476)) (node (node (lf 981886983952621714) (lf 936849887629803542) (lf 981886983952621714) (lf 981886983952621714)) (lf 126457663250626) (lf 811091) (lf 8633941019886220738618)) (node (node (lf 15235113123) (lf 7969849220534656024624) (lf 15235113123) (lf 15235113123)) (lf 16040845519) (lf 3162371) (lf 134704670638088)) (node (lf 8707709976289488486564) (lf 6241869909) (lf 3195211) (lf 1130494776941264932))))) (node (node (node (node (node (lf 548869) (lf 1130514568150859812) (lf 548869) (lf 548869)) (lf 1433647) (lf 123710025195727) (lf 3375445)) (node (node (lf 1204243) (lf 138004280361064) (lf 1204243) (lf 1204243)) (lf 4362592303) (lf 9076870068535266394310) (lf 8043681221830785957916)) (node (node (lf 18143888187405) (lf 936849887898239002) (lf 18143888187405) (lf 18143888187405)) (lf 40136939708425) (lf 2007267) (lf 8486484160886587736122)) (node (node (lf 125905692565667) (lf 936853188446388286) (lf 125905692565667) (lf 125905692565667)) (lf 14027448521) (lf 3260675) (lf 1130485979237498892))) (node (node (node (lf 1409392645) (lf 138001058709546) (lf 1409392645) (lf 1409392645)) (lf 12819226795) (lf 141302345490593) (lf 3375461)) (node (node (lf 14295408787) (lf 1044926379994693640) (lf 14295408787) (lf 14295408787)) (lf 175926223028256) (lf 136904835899593) (lf 8486484153190006341676)) (node (node (lf 2080595991) (lf 828759099465662500) (lf 2080595991) (lf 2080595991)) (lf 128107668971721) (lf 958549) (lf 123158724870216)) (node (node (lf 2617548809) (lf 1044949475108126800) (lf 2617548809) (lf 2617548809)) (lf 48933972254741) (lf 3162383) (lf 1130496974890811412))) (node (node (node (lf 10537279629) (lf 1130534360165761072) (lf 10537279629) (lf 10537279629)) (lf 483379) (lf 15772459235) (lf 3506547)) (node (node (lf 14564139157) (lf 122059078811656) (lf 14564139157) (lf 14564139157)) (lf 9445602264933595480224) (lf 129207851638955) (lf 136352864600136)) (node (node (lf 53330676293661) (lf 828755801064947750) (lf 53330676293661) (lf 53330676293661)) (lf 15772246211) (lf 9445854497302812360920) (lf 8634112174264247173210)) (node (node (lf 102816082665643) (lf 999917877820325958) (lf 102816082665643) (lf 102816082665643)) (lf 8120967257) (lf 3277089) (lf 1130514567211335702))) (node (node (node (lf 1140957193) (lf 16846143556) (lf 1140957193) (lf 1140957193)) (lf 102816351084699) (lf 1099008067021611172) (lf 3359103)) (node (node (lf 102815008792731) (lf 8560262104693537964044) (lf 102815008792731) (lf 102815008792731)) (lf 55531042021381) (lf 1957999) (lf 136354475212896)) (node (node (lf 8265006124671624773776) (lf 8781623047872106397734) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449731147) (lf 1941693) (lf 137999446966280)) (node (lf 26941055082509) (lf 1558296054712647754) (lf 3350935) (lf 1130494776672829472)))) (node (node (node (node (lf 1161964990027153412) (lf 1130496976098770982) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7449485359) (lf 123160269373598) (lf 3359063)) (node (node (lf 10134659219) (lf 101165136265224) (lf 10134659219) (lf 10134659219)) (lf 516143) (lf 1908841) (lf 128653330300956)) (node (node (lf 88521223348365) (lf 828753601639006240) (lf 88521223348365) (lf 88521223348365)) (lf 48933166964745) (lf 2023651) (lf 8634112156672061128762)) (node (node (lf 125355399856260) (lf 1071961177267748926) (lf 125355399856260) (lf 125355399856260)) (lf 15101206673) (lf 3547567) (lf 1130494775330652172))) (node (node (node (lf 4630814725) (lf 1130514568553513002) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 1153045214564909264) (lf 3539301)) (node (node (lf 14295408773) (lf 1044931877552914440) (lf 14295408773) (lf 14295408773)) (lf 106115691389089) (lf 136355080077512) (lf 128654404042796)) (node (node (lf 10805829783) (lf 855785095276511268) (lf 10805829783) (lf 10805829783)) (lf 127557845983430) (lf 16712130791) (lf 128656283091016)) (node (node (lf 7046750217) (lf 127558248497256) (lf 7046750217) (lf 7046750217)) (lf 134154915848402) (lf 3293455) (lf 1130514567077117972))) (node (node (node (lf 774704907479523460) (lf 16846143672) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228276247) (lf 15772442819) (lf 3424633)) (node (node (lf 118759605059732) (lf 1044953867785797640) (lf 118759605059732) (lf 118759605059732)) (lf 4765294659) (lf 9224435015574619766954) (lf 126458065109076)) (node (node (lf 10625756967207516225552) (lf 8560081975002093977638) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15906463885) (lf 9445854496202495295672) (lf 125359358771296)) (node (lf 129205167038635) (lf 66526426865737) (lf 3244331) (lf 1130493676758532122))) (node (node (node (lf 2214731785) (lf 1130522267014070342) (lf 2214731785) (lf 2214731785)) (lf 9224218816401005428890) (lf 57731273252903) (lf 3473791)) (node (node (lf 120409073885339) (lf 122058139926548) (lf 120409073885339) (lf 120409073885339)) (lf 5302198343) (lf 131407411994799) (lf 136354743648356)) (node (node (lf 11208532131) (lf 855785096081817648) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 3129406) (lf 138000520839176)) (node (lf 95119232770189) (lf 122610245001371) (lf 3178821) (lf 1130507970812559392)))) (node (node (node (node (lf 1335443) (lf 138001058676774) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 1843297) (lf 3391835)) (node (node (lf 10403111059) (lf 792723697592205320) (lf 10403111059) (lf 10403111059)) (lf 105565935583406) (lf 7047274569) (lf 123156845821996)) (node (node (lf 846764701413228692) (lf 972878685319921696) (lf 846764701413228692) (lf 846764701413228692)) (lf 44535120437257) (lf 2056403) (lf 125357211287616)) (node (node (lf 843815) (lf 936857586492899398) (lf 843815) (lf 843815)) (lf 6107603027) (lf 3227913) (lf 1130512367516958732))) (node (node (node (lf 4899020805) (lf 1130534359763107882) (lf 4899020805) (lf 4899020805)) (lf 106114751783085) (lf 1153045214162190496) (lf 3391851)) (node (node (lf 10604437650) (lf 114361557975048) (lf 10604437650) (lf 10604437650)) (lf 106115557171377) (lf 61030076801099) (lf 123157785346106)) (node (node (lf 12819095707) (lf 972878685588357156) (lf 12819095707) (lf 12819095707)) (lf 58829979607107) (lf 206716307144808) (lf 123159530176596)) (node (node (lf 7046832137) (lf 936857579513495620) (lf 7046832137) (lf 7046832137)) (lf 5973270551) (lf 3162395) (lf 1130488178931875862))) (node (node (node (lf 1302673) (lf 1130514569895690302) (lf 1302673) (lf 1302673)) (lf 16644571321) (lf 57731139018789) (lf 3187075)) (node (node (lf 32437539397651) (lf 828753600296828940) (lf 32437539397651) (lf 32437539397651)) (lf 5033746499) (lf 7315742765) (lf 125358956118106)) (node (node (lf 12953329823) (lf 909828290939273254) (lf 12953329823) (lf 12953329823)) (lf 129756332376204) (lf 893021) (lf 136354743648356)) (node (lf 1053937981860438178) (lf 14564368585) (lf 3309873) (lf 1130507970409906202))) (node (node (node (lf 5436088337) (lf 1130517869235929162) (lf 5436088337) (lf 5436088337)) (lf 12953559213) (lf 135805726957799) (lf 116558702215196)) (node (node (lf 981871590655615122) (lf 828753600967917590) (lf 981871590655615122) (lf 981871590655615122)) (lf 1035941177416278210) (lf 131407344681134) (lf 8043645209526441345082)) (node (node (lf 11476983971) (lf 122058140155952) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 17249018049) (lf 138001997414408)) (node (lf 103915460010125) (lf 1126021967331803290) (lf 3227975) (lf 1130517866417356832)))) (node (node (node (node (lf 872488965) (lf 1130517866820010022) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 1585320401323098144) (lf 3318163)) (node (node (lf 14161240211) (lf 792724797103849480) (lf 14161240211) (lf 14161240211)) (lf 105015844126878) (lf 8121032777) (lf 7822257251347178405932)) (node (node (lf 1302559) (lf 6494001601647080685604) (lf 1302559) (lf 1302559)) (lf 57729796874249) (lf 1728691) (lf 116561655005256)) (node (node (lf 15436406946) (lf 1071965575314260038) (lf 15436406946) (lf 15436406946)) (lf 14295916691) (lf 3195149) (lf 138003608600588))) (node (node (node (lf 9887652997286160605188) (lf 1130514568956166192) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 97318457409680) (lf 6778806339) (lf 3482023)) (node (node (lf 12416458903) (lf 108856349327368) (lf 12416458903) (lf 12416458903)) (lf 141300197630113) (lf 13355938164705535475786) (lf 125357211287616)) (node (node (lf 14966841503) (lf 122056797093924) (lf 14966841503) (lf 14966841503)) (lf 12175328519692063694914) (lf 141303956299961) (lf 128657088397396)) (node (node (lf 10994736874783114616866) (lf 1044949469739221060) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6510288981) (lf 3293467) (lf 1130496975025029142))) (node (node (node (lf 1695903) (lf 1130531062570352702) (lf 1695903) (lf 1695903)) (lf 1414164371814629402) (lf 128108474425509) (lf 3416479)) (node (node (lf 10404224882845128286226) (lf 936849886958714892) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14161633475) (lf 15906726061) (lf 125359358771296)) (node (node (lf 106113677893777) (lf 1044936279760633894) (lf 106113677893777) (lf 106113677893777)) (lf 5436465227) (lf 2056381) (lf 137998104625160)) (node (lf 1417261) (lf 16711950553) (lf 3359035) (lf 1130517866014703642))) (node (node (node (lf 14026940557) (lf 138003609157712) (lf 14026940557) (lf 14026940557)) (lf 1564735) (lf 128108608413863) (lf 1277980)) (node (node (lf 1286173) (lf 122058139942934) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 811059) (lf 105565599039546)) (node (node (lf 8338730055520019054755) (lf 999917876343930928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 3187075) (lf 138003205521416)) (node (lf 8707655931444491223180) (lf 6241869853) (lf 3178833) (lf 1130496975964553252))))) (node (node (node (node (node (lf 286739) (lf 1130517866685792292) (lf 286739) (lf 286739)) (lf 3288719403) (lf 123710025195679) (lf 3391829)) (node (node (lf 1543675923) (lf 138004683014254) (lf 1543675923) (lf 1543675923)) (lf 532543) (lf 9076870068535266394278) (lf 8043735265026314502172)) (node (node (lf 88521223397525) (lf 122058139975706) (lf 88521223397525) (lf 88521223397525)) (lf 48933703852103) (lf 2007251) (lf 8634058113476532584506)) (node (node (lf 125905692565637) (lf 972881985465417790) (lf 125905692565637) (lf 125905692565637)) (lf 15101206735) (lf 3293443) (lf 1130488178260787212))) (node (node (node (lf 2483134469) (lf 1130507971483648042) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 141302345441489) (lf 3391845)) (node (node (lf 117108525670547) (lf 101166881308680) (lf 117108525670547) (lf 117108525670547)) (lf 106115691421881) (lf 136355080093924) (lf 123156845821996)) (node (node (lf 4228112411) (lf 792723698934480932) (lf 4228112411) (lf 4228112411)) (lf 1044953874766045382) (lf 2040053) (lf 9150593976835685220424)) (node (node (lf 7046750245) (lf 1071971072872398928) (lf 7046750245) (lf 7046750245)) (lf 102762974726248130400632900) (lf 3211535) (lf 1130500273425743892))) (node (node (node (lf 11611021453) (lf 138001998348358) (lf 11611021453) (lf 11611021453)) (lf 12550824099) (lf 15369789635) (lf 3252619)) (node (node (lf 14564139169) (lf 1044943972181000200) (lf 14564139169) (lf 14564139169)) (lf 9445602264933327044768) (lf 9224444023324234498250) (lf 119860995244116)) (node (node (lf 10625612834976808796176) (lf 828759099599880230) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15772377291) (lf 9445854497302812360888) (lf 126458467762266)) (node (node (lf 129204361732267) (lf 1071978770393317446) (lf 129204361732267) (lf 129204361732267)) (lf 8120901705) (lf 3326241) (lf 138003608682518))) (node (node (node (lf 2214731789) (lf 138004682096708) (lf 2214731789) (lf 2214731789)) (lf 9224227824150620029098) (lf 1892455) (lf 3383707)) (node (node (lf 120407194837147) (lf 999887088138846228) (lf 120407194837147) (lf 120407194837147)) (lf 11953868501719538221060) (lf 7449960551) (lf 126459138850916)) (node (node (lf 1335331) (lf 1044957170481561638) (lf 1335331) (lf 1335331)) (lf 7449731143) (lf 1153058959936815292) (lf 137999715434504)) (node (lf 11068532859376786292772) (lf 1558296054712647706) (lf 3408193) (lf 1130496975696117792)))) (node (node (node (node (lf 1204357) (lf 1130500274633703462) (lf 1204357) (lf 1204357)) (lf 3154468903) (lf 1008928926708908190) (lf 3408215)) (node (node (lf 10403094675) (lf 122055857192968) (lf 10403094675) (lf 10403094675)) (lf 516127) (lf 57731273498697) (lf 105564659515436)) (node (node (lf 103914654638221) (lf 7674593220167616217120) (lf 103914654638221) (lf 103914654638221)) (lf 57729259986953) (lf 2023635) (lf 126456320278586)) (node (node (lf 1026915284114751620) (lf 108863999754308) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1008921229322158224) (lf 3383707) (lf 1130496974353940492))) (node (node (node (lf 10000375941) (lf 1130517867088445482) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 1013431976446263456) (lf 3424615)) (node (node (lf 117108525670533) (lf 104465953177608) (lf 117108525670533) (lf 117108525670533)) (lf 141300197744825) (lf 1925227) (lf 9150638997438796218412)) (node (node (lf 12819112095) (lf 101166076166180) (lf 12819112095) (lf 12819112095)) (lf 127557846040777) (lf 16645021926) (lf 136352864600136)) (node (node (lf 3288637449) (lf 1071984267011932264) (lf 3288637449) (lf 3288637449)) (lf 1098997070630109332) (lf 3326223) (lf 1130517865612050452))) (node (node (node (lf 385041) (lf 134705745166440) (lf 385041) (lf 385041)) (lf 4228177943) (lf 15772442787) (lf 3449251)) (node (node (lf 118759605141654) (lf 1071975465952673800) (lf 118759605141654) (lf 118759605141654)) (lf 5033730115) (lf 9224444022773874507946) (lf 128657088397396)) (node (node (lf 10805829789) (lf 855785095410728998) (lf 10805829789) (lf 10805829789)) (lf 15906513037) (lf 2056427) (lf 126458870415456)) (node (lf 129205167055019) (lf 136904298930389) (lf 3309867) (lf 1130494776270176282))) (node (node (node (lf 3288473609) (lf 138003609075782) (lf 3288473609) (lf 3288473609)) (lf 12953559227) (lf 61029808136231) (lf 3506559)) (node (node (lf 120409073901723) (lf 999913476418306068) (lf 120409073901723) (lf 120409073901723)) (lf 6912811079) (lf 131407344877774) (lf 1884262)) (node (node (lf 11476967587) (lf 891813893100847152) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 25636487230) (lf 16845832200)) (node (lf 103915728511141) (lf 120410684874907) (lf 3195205) (lf 137999447261216)))) (node (node (node (node (lf 1597587) (lf 1130507971215212582) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 53332555800609) (lf 3440987)) (node (node (lf 12013723795) (lf 101166075904008) (lf 12013723795) (lf 12013723795)) (lf 105565935583390) (lf 66527500738633) (lf 125355869110316)) (node (node (lf 846764701413228684) (lf 1044936279357980704) (lf 846764701413228684) (lf 846764701413228684)) (lf 48933166948361) (lf 2056371) (lf 126456722931776)) (node (node (lf 127005338427555) (lf 972886383511928902) (lf 127005338427555) (lf 127005338427555)) (lf 745555) (lf 3260681) (lf 1130514566540247052))) (node (node (node (lf 4899086345) (lf 1130507971886301232) (lf 4899086345) (lf 4899086345)) (lf 106114751766673) (lf 1859683) (lf 3441003)) (node (node (lf 10805764245) (lf 118759604551688) (lf 10805764245) (lf 10805764245)) (lf 106115557105825) (lf 61030076801067) (lf 126456320278586)) (node (node (lf 14966579355) (lf 122058140057636) (lf 14966579355) (lf 14966579355)) (lf 1486237360290619458) (lf 206716307144792) (lf 9150593983432754987092)) (node (node (lf 1400875) (lf 1044943972181000260) (lf 1400875) (lf 1400875)) (lf 188022394601542) (lf 3195163) (lf 1130491477466808342))) (node (node (node (lf 1433745) (lf 1130517868430622782) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 107598678076773038304280644) (lf 3219847)) (node (node (lf 50029725442067) (lf 999890386136907788) (lf 50029725442067) (lf 50029725442067)) (lf 13624729795) (lf 7315693613) (lf 128657491050586)) (node (node (lf 10805813393) (lf 936849888703545382) (lf 10805813393) (lf 10805813393)) (lf 15839346828) (lf 208914994790492) (lf 136354877866086)) (node (lf 1053944579064430763) (lf 16711885013) (lf 3408183) (lf 137999044608026))) (node (node (node (lf 5436219409) (lf 1130522267282505802) (lf 5436219409) (lf 5436219409)) (lf 12953559197) (lf 131407277777095) (lf 119857237147676)) (node (node (lf 981886983952629915) (lf 828759098526138390) (lf 981886983952629915) (lf 981886983952629915)) (lf 126457260597442) (lf 131407076245678) (lf 8412580091001303466042)) (node (node (lf 12013854883) (lf 1044936280431722544) (lf 12013854883) (lf 12013854883)) (lf 14966972615) (lf 17248821441) (lf 138002265882632)) (node (lf 130303739076749) (lf 1126020317460381850) (lf 3342663) (lf 138003608764448)))) (node (node (node (node (lf 1409359877) (lf 138003608813606) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 123710025179345) (lf 3440993)) (node (node (lf 1220629) (lf 101166210138120) (lf 1220629) (lf 1220629)) (lf 1581121) (lf 136904835916005) (lf 8043618180232095678508)) (node (node (lf 2214846491) (lf 828753601907441700) (lf 2214846491) (lf 2214846491)) (lf 119311039013063) (lf 9224480056518695862450) (lf 9150539933640156676168)) (node (node (lf 15436464295) (lf 936859785516154954) (lf 15436464295) (lf 15436464295)) (lf 981901281160872082) (lf 3244301) (lf 1130534357749841932))) (node (node (node (lf 1206980094371930116) (lf 1130517867491098672) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 105564995960976) (lf 6778806307) (lf 3359091)) (node (node (lf 14563942551) (lf 114354578554888) (lf 14563942551) (lf 14563942551)) (lf 7121298999747529801888) (lf 13355938164705535475754) (lf 1572928)) (node (node (lf 8191210140627843104918) (lf 999907979933827108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14698537163) (lf 141303956185305) (lf 136353669906516)) (node (node (lf 10994736881380318609451) (lf 122060286918724) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5973385289) (lf 3178785) (lf 1130500273559961622))) (node (node (node (lf 1695919) (lf 1130534361105285182) (lf 1695919) (lf 1695919)) (lf 1414164371814563866) (lf 1099008067021611234) (lf 3441021)) (node (node (lf 10404368998033204142098) (lf 972878683977744396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15235375299) (lf 1941733) (lf 126458870415456)) (node (node (lf 123705863938193) (lf 1071957877524906022) (lf 123705863938193) (lf 123705863938193)) (lf 5436465223) (lf 2105581) (lf 137998641561608)) (node (lf 26941055131685) (lf 16711885001) (lf 3391803) (lf 138003608715290))) (node (node (node (lf 11879587985) (lf 1130531063778312272) (lf 11879587985) (lf 11879587985)) (lf 4362592315) (lf 131407143526599) (lf 7084387479601361141788)) (node (node (lf 18143888236565) (lf 1071957876451164182) (lf 18143888236565) (lf 18143888236565)) (lf 44535120453701) (lf 679987) (lf 8043681238323460374586)) (node (node (lf 1351717) (lf 8781623053369664536624) (lf 1351717) (lf 1351717)) (lf 12396644407632502259728) (lf 3195139) (lf 16846143496)) (node (lf 8707709976289488486540) (lf 6510321749) (lf 3211601) (lf 1130500274499485732))))))
set_option maxRecDepth 524288 in
private def p21823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c411c4a9f80f607c454f4af982ea088c0ed4af7882a1022571cae305121ae22c3c5cf001a18742c34aed949a2bb257ac1f104792bce10e819895e314d4577c5570c96197432d4a5b8096046a521c053148600e20a5ca5b02952bb609b87c695d7087451b46b98a9e1ae2571c54f15c61ae62a986b88ccb19943244ae9826e216a573c57d101d2b9633486158cba1852571c56d0cd219742ef8ace8c9b193c32645ad8b5a014a570c6130c4619ba303c65d0c0d2b7e1a4885495bb076c4134adb8a9e154c14486fa95b321541b2885e95ab153c2a98ad495af04d414e4ad583b2075c00a805b0bb52b4e04780fa949b04cc5264ad18aa2154c047810b01f12b3e122828904b9199e2a7822d06de13d2332c6670cca15b22d8c5b10cae164a566c7d109721f6a0c9c22f159a16040c9881503521dba566c553045a0a740c9822f025e2a02565c36f00c1295e52b829c959306bc3fd4ac7845a297e2a784f4832708bc0c98a5f0af92b160b681889557015451f41938326297e1168553053a08b42a78a5780ba13d2525c35b09e9064e0c9811d1496295c52f85db002a003c0c48abe94bf2aac3da811f0f6d295e0c98a4b023a15442a98a4d053a017c52b811f08261fda119c11d0fce047c09087d1149a1ef20c9ca3b0aa60a54156829f149e06a40c98aad04661daa2e9c1bd00a6297c2e542338412162411984e90ba606f42e4c6550b912b0e2a8854f105a281c4154ac180de01a43ae4abf834606a43b34ab98b862976323859494af06a43b14a498aa2153c3bb8a070ee915f651d820d0b02154c55d8ab90afa04e45268a4b0f9e0a543f2829f023e02e43d180ff14b915f62c08ab9147615442a787bb0afa047409081250fca1f3c52b85db0212017c112801714ce1e34406834903c2206c25c86ac8afb160451d8abb041a154c02985a50afa16fc55f8a490fc92afe2a98551052a0a7c0a684150812207a55ec4b910352aee2a8854f06ca0d9c40d8a0710312ae60378768956f1544209881e956b01dc02945dd8cce1772559c06f00d229ec1a5875c9563017414e4aaf8aa2153c5038795069621aa556c07300de1d92555c121024a1f2a554c81b08de21a24f2c6570b3918fe280855713ca18fa553c521154b163c2b64aa390d62a7443e4aa180fa2a7e018804c953b0ddc5494a9b81b61c3a54cc11f0202014c01f85f78b4a19542cd45af86ca0d9c434458b8bee014c2c585ae952f16a40294a9580a60bc42d486470be92a062ae85590aa62a02549c55108252a4600a81da951f04243f44a8d8aa2153c1b28367151720f4503883a9513281c4374a878aa604bc14e4a8580ee0d842c445d58baa0d843bc4a8386d201822c0c229146e1602540c2c9052929fe2a7871909ce1c5a2eac20d14f6162602985ad046616242ea4a7d89721f1253dc07700de1de253cc031031129de0298a43948616422c0c58114e708a40cc4581845229cc51d85510a9e006453a805d023a04f409783491062059c4048581108116ee31d85ba8b0306bc0ef877704260d9425c81bd0b9616042d3805300e61fda53ac22914a929ce2a9854f02ea076a433c1690696219c43d802d059e0032538c55305560a52535c21f14a928ee51d8a6a94df0a7c14a4a6d84520a72084c10914b129ae52a805f0aa2291a534c6570b6d299e2ae855b0aa6153c0ff8203044a298a532c20314c705bc0ed4a6186e6104a2f8c6550be1297e32b85a6856304bc2a9821f05620a6252ec14714b7014c52185be94b3154c2a880f694af154c09782ad053129562a9829c94a704d42ed4a518b82195c2d84a4f8aa6153c0c846358cd2197431a4a4d8aa615445224191844a075a0c5c18b00220642525c55314930ab414a4a478826221a522c09501f5290e32a85a4948303f407f81010f661e7c51fc02f009928f64398a0710f528ee09e88869473202c51bc16d033115ae2b58a3593aa14ca519c013003206222c7c6650b1e196632c85568bb7154c2a880fa852f0ddc2094295852e016c14a43ad8a560eb22c6c58d0bb5287e13b8a1e946301141ac4a2f8afa17f41c04a2d80be1042515c173003528a60a08a2781560452321c6430a01182632786088bc3186431185e0944b058421a4a23876e1814306c6670c1909ae2a9826904d6091c0ea4a21808a057c08b4a1f82ba011408b4a1d8a2614144f34a1b8446075250cc4df06a1285e26d834706a128562998a1388361934327861e942314a41d64a0f850e0942506c269140a05bc505c22503a928261bb89fa940f0dc416b83488a9b15cc2a6426d8aa609c41364a058aa609b2501c05500b2102a500c13b0815197e13a85668c53155c314864f0cbd05ce0b881730a3d27fe1b882f293fb0dec03049fb8262102a4fcc52d0a9527de1ec854c93eb149c2a649f3884627c61b6838e93df08fc02d8164857301fc15c823e8857088427b440d8856159a204c40d00ba10224f6c131084627ae1b6840e8bcf155c151865b0cba179a4f4c2790acd141e28a850713cf09dc2b349e58cce19624f1c22703ad2786290853508b2277e32586278cba189a4eec4e30acd276e1fc83e693b314d44ebc56b13ab19244e9c6670cc927461158198939f0f141e087348a6f148429b49cd87360e7400d49cb84fe096a0d0c175044606824e4c3f9072e0f92299c5210a65) (ReplayFast.packedGroup 6 0x2caa594c5a90c8e17d41658019060a2ca41784b2b85da016c0cc4b1f967a0bac1768b01110a04741b3835f0b5e1f8441a8a3b110e22041a5885f026204ec3cf82590ff21f24080857a95bf2bdc1c147cb94ba18023d3c7cb0f4e20dc09e8840890712e419c43358a9e120a005c21104b2002400580e3066a07023d3c8850f961f4c1768b011046096408e855d0ab62b7c3f4884102761efc2bd80fd01fe04043d38791165a07ec5554adf826221023e5c05d00b6153c27a8b1f05da160456f8b4f05da2c042c08b45163e221408e855d0ab2153c2a98b5515da014c5ab85a90f961f9c162864704b21bec2fa84b916552bb61b28aec96af04c41768b2d035e20225aac7f90262221a5a7c2ed163e16041438ade96572bb402e85510a9e139c59581310fe6281c1a487f105960bc418287ee965701742a8854f10f2281c1a4886f05962caa576c5510a9e2d3c5764b53849a18fa5a8c13110612d3e1b3813115112d1e503887895bf2cdc42d41bd85da2c04413805d0aa2153c0108169001a06f416584b915bd2c7e2ac855d02820bb402e854f00b613d42c082c51602154c58f82310dfa1c640dc8289104d2c7e1768b0100ba153c02d84f50b022d142ac855d02820b14442811d168e153c2a985890dfa1c642748b1f10bd2d1e15082ed035e2d1a2d7c5af10e60d8c43d4b4d90b604ec3e04b4b8b4a014a5a3cb2d10012d16593820b104d0bb602e805b0a9e13d417647b5908611dc41d42ed85da04e43da87bb8f76085c10c88168f77208410a885e8f6b1ed444387bb05da04e43da88850aa2153c40f885b0fbe2d144188259168e2d261b2836715132a2443c4b47968a20c40b5811d00ba15442a780530b4e16a432b86470b9617d40e084b910f2281c1a4886f059611bc595cb2b10c92d1602d854f0aa6076c5a1c16f034a202258ac4b906751eee176812d0f6a01b43fb42ed8f6a0bb43e347b585da04ec3dd819505da04ec3dd81a90f7e2cf444287b5027a1f040d287b916221ef412c8b15042a04c43db806d023a2d0c3e485510a26142c2a7855303821c342e5848b0cae281c2d387c506ca014a5a1c13b05da1eec0d487bf167a22143da813d0f8206943dc8b110f7a09642a9870f0aa2144c285854f0f92122c25c8a070f892c5602d854f0aa6059c0b581db0f792bb62a8854f06ca0d9c5764a8180b62a02543c05b09e92a0659b8a8685db0bb45408b15166f04c409e87ec962b016c1768a81150d190632e86410a012a1e42d8a870fed2a061278a8095eb07740dd4add863e0e3a540c2ed0fca04c440f457d8aa2154c14486f485db0bb456e857d14e220522bec2ed15ba050402e805b0a9e203c54084f50af92b7656e813d16492b7609e885194e22132176c1410166221409f885100da016c17687cf102e2bd43c68b3701fa03fc3d18aab162a2b7440b880d0422077408e880f167a208455d8588967b017402d8a5e962b2c740f68b14966f2bd43c688850f9e01b408e805b0a9e154c2bd8259101a076c58e816f162b2b244074af5910a1f3c428806d023a016c2a785530202051c2bd85c504b218ec40685a103ae077400e803c95bb047402e805b0a9e2c7454f880d0ff6084412c81690af603fc3d18aab03ba06ec27a85cb1042195c55d8b148af7022c5a080dc85db0504442806d023a017402d855d0ab2093c3ea8add011615ec07e8117166e051c16285c30b8a2c74323863b104e160c2ca85ab041e014c57a8039001a0bf417682cb05e6214a57ac05500b6008457a88008af7093c56e80b310b215ea428c0b30aa60a7c14a8b3d049e2cdc42c8add0af715ec00e80210f26200454f81a914c515ee44287d5011601b402e85510a9e00e42c886550af60034165834910aa0b3c4284add80b6153c2a9816702d62b7242cc1410166221409f855110b12cde4428553052a093c0a080b3027e01b408e855101fa2d0c0a485c30c8e165459b885988122d1442b841f10b20c5c4284b45862a21425a1c141110a154c14a80b3027e154457b4b378aba050444281170aa60a54059806d007200840d48b3714c52d062a885b70cae170459fcaf702912cf614f8553052a0a1c40b4b3b88ce13e259cc8351622202a59bc05b15f6202409e824f10012c9e1088207106d2ba602e805b0a9e0d8c1b2886f110e120e24184f8910b04dc574881f165a2024580883101a62b8c02e805b0aa2153c0d98199110a00645938349166b221c599c4b910f12b4600e801f0f1a2b443d14b3180460c6401c4b2f843220d2596c05b146d28e602d8a3890e3120c5938803036621c2595c30505e12ca6233819a964f017402d854f08f213e2592c1a910812bb63f98a070fe12ba6576824f026a2ba2531c837049e1efa30ec2870df5173e30e85ce8fff153c2a987ff14c6208a58fcb1f0fc12c460b78b109647017c1c74b218bfa0e0a58fc25910692c762a7855303d6075a58dc22109e92c662fb8052962f00c40f6816f03112c562d380529627208c12c88369623153c2a981e903b12c3e12c80dc961b019401e80390b3f29742cf4b0b84b206ea584c3f9072e0f9a583c21f05312bfe02d8afe8a6b148429a4b058bb6023c08d4b038aba15442a9800f006600c407c80fb0256046a580c54f0aa62be22efc65d0bbd2bfe02a823e95fb01fc11f45a38b9e18742d14afb80f6)) (q (ReplayFast.packedGroup 6 0x6f40a68a0704fe160c2db86570b4e014c3dc8ad904b21c1c2bd84e90ff1160e06f80e1011609643e0427f80b6017417680d5027a1e84580811d0eb609fc02941bd967a06fc09d813d00a20354176811d0aa2153c2a980fd0ffa06f43d38a070f722b6404582590e0e038c27485b90ff20604323810106ba160c3cf888110ce28e23d3c8730fe216bc1b08101155d06f607e87fd167a016c02e82ed01aa06fc09e87a1027601443d3811d00aa15442a780530b4a169c32a86570b2216dc2e585fb037a1eac50388010116038c12c87ed10aa216419e8871800a00e2400c7c10f8a002c19e47ab90a609643d547fd967a016c02e82ed01aa06fc09e87a116021d6c3fe41bf85da2c040df8b3d00b6017406a87a11476084c3d387d794e220920dfcb3d05da1e9c06a87b100a22c0408e8053037e29c451d88010fae153c2a88a07023a014c2d386570bf6169432a859100a221c419e884890e30174165800505e620a617e80389003035442347d785da2c0441241bf8b4e195c2fd85cb0b6e04742a8854f037e038406f80090fae0964429885f140e0cf442a47d78b4e195c2fd8337158506fe08e80550aa2153c41881bd037e214c3d4ca070b2b2c5442a41bf8aa2153c2a982590f561f5c38341bd8ff2217c520825903ba038c00381ba80a303541768b01023a017402d85510a9e0144097813110b61e8441887b100a6169c32b85b70b9617ec59e886f140e221c241887880a30354176811d00ba016c2a8854f037a04f409d80510f4216543d4814d140e0cd456c82590f7215ec0df47b98f920d943e2414d827604f406a82ed160204743f88b4102991ea6580882b066a1d6a3d0c7a10422084c429833510bd1e86580882710560cd4596459580a206f409d813d01aa0bb4580811d00ba016c2a8854f00a6169c32b85b70b960534503833504fe165406e80070116070453e87c88b2b06f4028827f0b4a19542df813d023a154412c8b3f0fd909fe2d286550b7e04f41768b01104e09fc3f3414d8f8620ac429808b161d01460a68b3d00a206fe57687f880a30bb458080d50eb6014406b80d901fa1e9c02e805501fe04040df836106ca2abc3d6879710d22a7c555880503ba00840b481bb0b9a191c2c18595001a00e43c2c2cb05fa0bca0dfc10100a2035c06c818114821e7c1ae833303ba07c444081bf1016219c2e686470b051d6e5618365106905360de813d05da2c043d4814d096f2cb45ad414d837a04f43d480d901fa03543d3811d0aa2153c02985a50b4e195432b85910b7e16dc2e585fb0ffa1eac503814d0ff22cdc3f984838016120a0a6c3fd01b203f409d813d0f4e0bb4580811d0aa203fc0808785072e102420a814d0f421ee425984b7097221543ad8b528f730704143800310b200e23d0c28710bd1e163d08785153e1ee23d5c0fd0fe203fc08087ab0f2a2a7c555882910051ff61768b01023a014c2d286550b7e03543d3805b104e20ac5978a9f0ffa06cc0cf847d10651ea607e80d50f4e0bb402e805b0a9e13e419a87f102021e5454f8870837b035444282ed160204742a988310f621ea409f88011476084c02985a50caa16fc0de8a6f0fed06f644282ed160203543d8811d10621ea409f88011476084c02985a70cae172c2a8854f01fa03640de886e90031e9c1768885027e29c406a805d00b60cd442347a985da03543d88b01106204742a8854f0272216c12c821100a61ea42d386570b6e172c59e80dd000e070443788870faf281c59947b18aa2153c4378ae9168d1ea607e82ed16020354418813910b6084412c811d0aa2153c02985a70cae172c59e886f110e06f63fb8a0701fe040443c87b10f3a12e455581dd037d06062a8854f1479035644282ed1602047459e8b1f01aa1f843e887d70426014a06ac5510f5203542a987090f5203545408181023a06f4400813d166e15ec3e048018f522a0458f8b3d023a2d344008052969b06f43d48b4c837b1ea406b81bc8f5306043d440d581aa2a040c08b1f167a0bb4580811d16a2014c400813d16b7209c109885e90030bb45808885027e200451d4b51830204742a885a50caa16fc5a68b3f166d2d362d286550b7e2a043d38885023a154c09f8a710fd629be5378146950306040598139169903560c080d5037a1ea60a08a80837b06f409e87a89003084c41847a9837a21443d341bd81fa060458f8b3d0f4e0bb4580811d104e217c3f6821301fe040402987a90f26169c54f8aab0cae20040ee857f0b9606f2594cb2901c6022c3e34b2984b220c23ebcb1f167a0bb4442805d00b615442a78b5506922ca43eb4b2b8fce03fc3d24af5861600e23dcc7bd0f0a1ee4555882982d22bd22f6c08d016106061768b01163e047459e8b2d00a6169432a85bf16562d545ad882d16a21f9c597818104fe20c20c0c2d50b4e195c2fd857f0b4a19542f68b1f0f4e0bb458080fd153e1ff40108829060a0cdc17480d7030200325adcb3d16562d541768b01163e047459680530b4e195c2e5825916ba06ec0ee8b5a96bb0bb402d816703312d6e3d38b5980aa016c11e4b5788ce067a5aac2ed160222145a7cae3159a1f8219ec4b9067909fe44282ed16021f4408e827e965f0bb458087e7110a1f4408e878f020220c413fc13b0f7a15ec13f8146965b08445974b2b80ba15442a783490032) (q (ReplayFast.packedGroup 6 0x2dac58d8aed01aa122c1a587f5103a1084237886306521c025b5c21d00c12d863fb837316c12da62a8879913da1e22576c2eb0aa2144c285854f0aa62c6c2458aed13da1fcc3fc87e509721c32576c875110212e45764b678aa21fa44f6883e8fcf15445b289ed0fce2ba43c44b658f322ba44174b63906a2ba43cf4b61890601c4032806f0fee153c2a9836d15be21d441f879915d220bc5afc25916bb12e43884aed85d6144c285854f0aa62bb440e4b5b8aa20dcc027840f04b2154c58d878b083e0e243818863861a0c14431478b8f162072241c5510fee013c530848296af0c541bf4b4d8ab6087453e806100f60d62241c7f7009e1544241835b08250cd611583348df70a8437d4b1b8a9e2c6a58fc2eb06c60d7c2d788750f5608841158b4090a306a440d448390a2084409387f7009e154402985a70cae16dc2e585fb163e2d5c2418b4c96af2c7c3fb804f0aa22d4c2094b378a9e2cda5aac21d14bd1ed60d481ad0f692d4e1bb837b10e52c7e3fb804f0aa22c7c2094877861a0c2c43b841f10e92c7e4288211024e014c2d386570b6e172c2fd8b1f0906169432a85fd0fee0db4557887496a3016402f823c95532aa43874483824e120a59bc22b09e92c7e4288211024e014c2d286550bfa1fdc520804f0aa2104c56fc36d06f62202520c55115bd21463fb88510aa2013c53048518fee013c4268b1f1482086409387f7009e154402985a50caa17f44288b01166e2d0e580855116862a4e0278a9296870db44178adf86162b7a428ca410432049c3fb8b3901ae2d0c4284b4d852e21a2428c7f710a22d1e0278551052e2062428c04f0aa20a5c4284b438432049c59ecb3d1683206c0d4883c967b013c2a88805101e2cf459fc05f08252cf62a7855303b605bc564480580a616a432385f5009e1544237886708260db43c5c1a9107d035e02987f7009e153c2a9821b16222ba40eb81db03ba059c06b8a9d0b4a19542cd8a3d0f29035e02985a70cae15fc2d286550b361e2c01081a510361e3416a80d68f17169c32b857f0b4a19542cd88050f160b5400e80d781ae00f259cc219024e014c2d486470bea013c2a8882d101a2cbc59bc29710552cbe027855108de219c4178b2586da104a520c7f7109a290258fca9d0b5d290641a8b0110422904587c835160220840d28b3890cb082c10a880e90a306a441d484d8aa2013c400c37b08251fde40087f710a221340b4c169024e0964432416980ca01c40b44865910e084c587854f0aa2281c437836710ca2c762a7855309ce1c42432c0530b52191c2fa82f1059a219258acb5710b121464188b01103e21445924b0f8a9e1544503886f060a2192428c21b0b291fde400888710f22144036806f00ca1fdc420879d0562216c57488310972096435c4aed89161c36237870c95d3086c58e4851900221e4574884d90b6213440f88510b012136592804f0aa6087c426829895d320044438365024e086402985a70cae16dc2e585fb15d22c04241883095d320044438365024e086402985a70cae172c40f8ae9106212e412c816b03812ba640f8801110e0d94093821900a62c942d286550b36153c2a9821b163a075c3ce81dd1479035e06b800c95cf014c2d286550bfa2abe18583809557078451e4a8195ce2052423c85305320aac4234a7d86d229e6041806090bf28ec42f4a6f904229060d48844945f014c51785a4947b007402047ef80da01bc3f787f29473016411f4801900228e451e45cd94ba173251ec37514bd200651c87ab100228e6110822b108222160d4881e9003153c40084f490cf0d7416a885986160bc2400c87910fa2004404885a909b0aac4264809809e2952400c37910de0c2c16a835d00e2153c09385951062084402985a90c8e17d417887fd88ce13c22cac54f0aa62c042ca479180de01943c847ef856220f22c1c55d0ab6153c2a981d703b601840b785828f73000401c47b18ab60d523d5c36f14bd1e860ef81928eb708b414e459583b62d0c40f4587845a13d22c1c07d040515ee2a9854f044e076c00c855106ea0d220aac54f0aa620b4580822702a90bb61b7827f8a9e06fe11384f482ab076c40d816f00a30694402404f8a9e016c02e888500a20194038804f0f0e1f741a584f516a905365808830809f01440328071009e2abc0a6813110f20534098805b00ba0bb452f8887160220c4097885b04b2153c2a984b902aa18720dec429071d013e0a6813100a201c4032806f02d221e4027884082d31e741a5887c81ab1e7c1a58880809f0bb4580805100ca05340988831025e216c12c812d0f8e022c59e804f00b60b54443879d097203544048a9f02a22bea0a6c05100de01b43f4814d14e21faa0a6c05100da01943c480710fea0d2c3f9814d059e1fba0a6c05100da01943c480710fea0d2c3f982ed16021f9c59e87f9097201bc3f4804f0fda09643fb813b0f6e022c06a87e302da07c453c40d5804205a42c381c080a30bb4442805d00b615442a780d500a21f64503833516a9014606a82ed1602047402e805b00a20534096812f02621e843d880530b4e195c2db85cb0bf606fc19a854f0aa206fc5038831037a200404580e304b216520dec7c9037a217a0dfc7c31056214c0dec08b04b2038a0a6c05101aa0bb408e805d00b615442a78553037e04f409d87a1167a) (ReplayFast.packedGroup 6 0xcf443c45a996aa0012004c005043a013c2a9829d00110cf616a833c801300242d481270fd60ddc42945a9801200145808795096e03542a8854f00a6169c32b85fb0b52209c3d4c8530f52217a2d4c0051602002406a85510aa616a42fac2590e1116a6418837710550026002804f0012049c092881d0f8100260028b010f2a12dc06a80530b4e195c2fd800910b60dcc42a82d5066d00260028b010f2a12dc02985a90c8e17d42d386570b6e087406a885904b2038c0048b1490b32c0441885a50caa17f45a1481d95e6200e00a80b48f2b001458080d506f60dd41bc87eb0f2a214c41588690422002e02985a70cae16dc2e585fb00151fae093885a8f2b0dd41bd800516021e54029885b0f4f08444184795800a08742a785958ffa035e2d486470bea169c32b85b710ce216406b88548557013c10f855305320aac15887ea800b00140aac04f14d50016002815510ae013c2a88b2510b50556027855102aa0d6c20985948f0b15441ad804f081e0354069855d0b5e21ac1a589ed083e0e2408b88610f4e21b418b86848b2b15442a785951692221a2cac35b163505560aa8005152603542a885130a160db41bb837b15be1c0440e848b0b29055640f800502aa2c6c3dd80d50aa2153c2a9878505d6281c3ca880310e3096459987069007013c3fbc87d1062020c0284795824e014c2d386570bf6172c2db80d5161e002c0c0478581aa1544289850b091621bc443859588de1d1a0aac00502aa1654437836b10f91656289850b05d6122c40f80d50aa2154c443846f05121c12005c00b066d0556002808586de21f2002c085000a0d6c5494005800a205c042804f0aa2104c06a837706f60dcc429885f10aa11bc16a815510cd0cee32b85fa800b00141ad835f06c20d7458d8180800b02140278551000a104a028c21b00c10016093808506ee0dec3dd80530b4a19542fe800514822062002c12700a6169c32b85fb0b4a19542cd837306ee017c06a854f0aa601441858b5310d20cec19b84b9000a1e52028c12700a6169c32b85fb0b9616dc1bd837706e6035402888690b2a0cda028c12700a6169c32b85b70b4a19542c880d515da049c02985a90c8e17d45878b3908de2c444338050810b02143d1878510b51e8e2a8854f06ba2a223c2c7a3010a2c6c3dd886f0a9e1544503812700a6169c32b85fb01aa200c3c287f71586221a3fbc5a70cae17ec06a87f69007200c4384aed84b21ee63dc80e290e3153c2a88a070b4e195c2fd80d516551e8e42d835b010a03542a8854f024e1e8c3dd80530b4e195c2fd886f140e21c457687f715870cf443c47f786fa156c19b87f715852cae19b887895db021406a87a306b6049c3dd80530b4e195c2db80090512038a438c5a70cae172c2db812703022c3c00585a70cae17ec1ad80d5066e0602401c5a50caa164443847a3824e0d6c02f854f0aa60dd41bc88691032085402985a50b4e195432b859b0b6e172c2fd8337000a002c3cac82b15d2075c3ca85f383ba01022cac127001620ac0d28b111005021642d808516361eec1af812700a62c6c2d486470bea169432a8591110e0c2c1af887110b211bc40f4085810a216a0aac5f30cae17ec19b408586160d7c09381550f76014c2d285a70b52195432b86470b2216dc2fa8595010a02dc01c8005003e21643d9846f0f45021606a804f0109165609380530b4e195c2db805f01aa1654594415586ea049c1af837d0ab605540298211042a20343fbcae906a905561ba805f06be153c2d385a90cae191c2db85f501ae1ff442c4085816a049c02f854f0aa60054042808d03b6038c06f82591655035e09380d500120b54071825902a9035602787f701aa035c031806d00de01c43f68b67043e0ac43fa8aa986da018206bc7f70aa2013c06b84128fdb154442b89ed0fd9212e2a9811f053a1fb2424c07b16d5211e2a889ed0562215a06dc5510a9e0d2206bc0d50fee0ddc1bd80d710a6036c41d85810faf06a440c40db809e017c2a980d50fee0ddc42380d781aa1fdc1bd836d01ae215c06d883f0b021c460d4881c81b7013c02f855301aa1fdc1b680d710ae0a64155884a81af03543fb837b10be0dcc1ad854f0aa60c2c06b821310921f5c2c0885509721c4406d8a2e8faf1fdc1bd884901aa217c06b821306e60d6c2a78553168212e43eb805301b61c42424c0d50fee0dcc554885514e22122554caa901aa1fdc1bd885f01ae153c2a98b5c95530d6c06a87f706f6217c06b821301b6014c3ebc5a50caa17f452040d78fee0dec06a80d70fae2c042c088268faf1fdc1bd80d701aa217c1b9837706b6144c285848b0f121f5c06d8b1d0e1f154c38747d7967a1e3e1068217101d1e2641182338352203206bc0d501ae2c043eb882681af03543fb837b10be0dcc1bb836d06b6144c285848b0f1e2aa457680d715d2209c40682b1042e2cbc119858a81af03543c980d70562047c3c44aed8ab600ec1aa4aa98aa62aa23c7c0d50fee0d6c02f804f0aa6036c06c848301ae2ba441382990556209206bc0d50fee0dec42f837306b61e3c3c6821701ad120e00e803f0b3a195c2ff8a4081ab1fdc0278551090601b403880d5154627b43f8ca9d0fe11c061b6837710d503563fb848300da01940388b6900de2d9c3f3825900c6013c2a885130a16154c1758b61081e)))) (q (q (ReplayFast.packedGroup 6 0x2aea070c00901ae0d6c563400981ae001406a855d0aa215642a7855301c208cc07181690012096438384e9110e27b416287f905421bd2004c0d7046600242a8854f15b2217c42d8a0706ce1e12119c0d7046608ac2a78a4a8467035c1ad804f0aa208cc209885a846715ec19e823301c2001406a804f0aba15442ac855304b215f44f682c50dea0a843f8457d910a08ca2bdc33d0466038406b835b00120354069804f0aba15441b1857b10b6215420787ed13da0d2c20f8389022e1e4c43181010d0915ee06b83630012001406a82590af62d6c58f457b836e15742a8855b0aa621e41a581ff0f3a078434f433d81c2002402788571546035c1ad8b3700120d8c43a8b5b10f908ce06b835b166e001441b80e1009e08cc2bd883a84ff0a1c2be423381ae00240028363107a2d6c42040e181ae0024002804f01c2038c0ef836706ca1c04104c5510a9e2a220efc835160208220b4c0d7001215442a7888110fa0d9c1b28785140e21d2071ca8d1089038606b80e1109a20c2070c35b04fd035e00280d701c2038c2c0875a81c70384116880881c3035c004800501aa15442a782ed04662c045a280530b4e195c2fd80e101c6077c0b487a883bf038c070800905da035c002823316022d1402985a70cae17ec2d286550b3603540ef885710be0cf442a834b15561e4a0efc59501c505a612c816881c708cc580882504662c04004882f104e0bb406b8005168a014c2d386570b6e03542ae85510ab20a1c2be82c513da02f459440e180120bb406b800504662c045a280530b4e195c2e585b70a9e08ac35280e110ae0dbc27c8479036a2172070c22b0012035412c80e301c2001c04480fd037607740f081df0f561ebc3cc8807166e00cc02c804c8d4b08ac580854f105e0dbc27c8479036a20ca2facabd104108ce11985f50352035a119c2330a16144c175848b01aa21640028a6e8467002411982ed824e047c3f687ea846708cc3528005164e035c06a80530b4e195c2db85cb0352205c12c80e301c2001c07e81bb03ba07840ef878d15421fea119c0d70d4a0bb411946a581ae00243884583844a160a0c0c581101e21142ae85510a26142c2ad854f0aa60bac237848b0e8a1c140d28181036e12e40dc883d0d4a0d2c0ff4181904608943ff40d7800a002441f884106da2a4a004c00906be0d841ae87a3109a0602005c5510a9e2a2a004c005001600242c080d70eb706a4540457b953a2102004c00b0012035402785510af61e54580881d0eb51e5606b8009035217d65a3881e8af7002c00480d50af62c042fa875b8aa2153c42f8853104e281c43045f59602002c00480d50bea0ddc3e045f58aa2154c2fa882a8af7035c06a8009001615ec1bb88848af7144c28584b710e5035e00280091076035c549884081af00141bb88408017013c2a9875b0012001406a857b01ae2c0459b8b4506f60dd41bc87eb10d2214c005882a81af00242bd8795000a153c3da80d7102d1ed62ca80090af61e542a784f5044e08ca3cac3790fad15ee002854f10760de419a880f01af1ed42774009800a0354289850b05d6035c0048581147612de245885880130024027855110da035c2bd8b01096d165612c88468af7001406b800901aa0bac28585130916013c2a8841310822164104c1a91041035e004854f0b0e002459b804f0aa221b418580d70412211c12c81a9102d08260028b2700a6169c32b85b70b4a19542c881b701aa2c4c3dc40d7800a165406b88650412205a06bc5950012153c02982330af6089c59d80d68b2b001441b88230af6089c2ca4009800a03542a8854f0f2a2c0400485811096049c3f5885f104e0dcc430c85509721d22425c0050f2a2c040048581096f12dc573484781aa05a62a885530e11002602f804f0aa60dec423805f009e154c14e837500be00142a7816906ea1e54580805f000a153c4138823041600223cac2eb01aa144c28587950916212c093885f10b315442a7874909ce1d1a425c0050f2a2b9c3c7c7bb0f1e28ea3cac05f009e154c1bd8795108f0a743f5479580be013c2a9829d06ea017c0028595102e16a60d488368b2b00142a78865001105a659380098b2a014a002c04f000a2c0410e800906b605a42d48a5f0f2a217c1b28a7905611e5606a804f0f821c0654e87848b5305a41ad821d05d60d8c1588a7d163616ba158cb4d10e905a61ad835f06c20d740c08335169a21a2004c005043a013c0048169024e212c15888470fd505a6002821d009e154c14e81690012001410e8b0101aa013c2d48a5f10c229e442b45a98e0216a43e0885706d6214a2d4c36f06f221aa0b4c005043a013c2a9829d0012001410e8b0101aa013c0b48a5f096e014c2d386570bf61e542d44169801200145808085096e014c0b4885706da216a0b4c5a70cae17ec0048085000a2c0406a885902d20db41b98adf067a21d2042c37b010916a6413885710be29f419e88548013001410e804f0aa200242d4812710960ac4436c4130fd516a62d48005009e087452a45a98012001402785a9166e218442d8a9d10a5218658080d5009e154440ec4130f8315442a7855310de20c44438a0710e116a600480051602035402785a9096e014c2d386570bf61e54413885f067a2d3442a47958b4e195c2fd80051602013c2a8841302d30354443883102d2) (q (ReplayFast.packedGroup 6 0x1e340f68ac885171efc127880e82d305a45498886829b0024042800515c60a2c580833d149a17dc34285fb067a15442a9804f01f6023c59682eb0b5e162c0a687ad003e014c2d286550b2200e418588770b96103a0a6c551009e104c59680530b4a19542df8591000a2b8c2a88553009e03ec0478a5901fa0db42e5814d090612e42ca82a1028d162e002858b15c517d62fa87c88d0b20f441184b910890a2e04280090f760a2c2a88553009e03ec00a8a4d0afa104c00487bb010a0a2c52685510aa6013c07d80150afa1a1455b457d8a9e154c02f857c85170bac2858513091616bc00287e10fb61f3c23786a505161c3a352c0050fa601bc40287de8013002459b8009009e1544209881f0d0b06a404288408bef013c036806f151e1e4206bc00501ab1f4c00281a90f9d0026042804f0aa2154c02f837901aa03ec00a8009107606a40cc8818801302142a9805f0a9e154402780d501f600540ed84b7011e00141bd80e106de035c0cd846708f2002225bcb27168a208a004c00910fe06d441f414d896e1e94417801f15e9035e042836f0f162d041ad808510ca00141bd80e106de12dc02f80d681ab00141bd80e106de12dc1bc835b00be1f4c3ed87dd0fb2082c06b4085800a2b8c02785510a9e154c04280d50faa217c07d8017029a12e42bdc85506920dcc42d414d81aa053410d882682d329340028ae309721a1206ac169009e15442098169000a013c2a8854f01aa0d2400b85db0fbd03560428169000a2b8c02780d50af6086c2c5cb35106115ee2ae85510aa615ea19ec005169d05a60b4833d00be0214580858b000a2b8c02787dd0fc229f4566433d82d20cf42e5c05f000a2b8c02785510a9e154c1b68adf06e61f7443a80fb097200540ed882e867b05a402f804f067a29f443e433d810a017c02785510a9e154c19e8a4d01f600542bec1db0b950cf60028ae30fc21f3c19e8acc82d30214002804f0aa2154c2be816901c21a945808b2d056217da352c0050afa05a407080850f761a920b4c05f000a2b8c0278b53153a0dcc0b484b910d11a9602f804f0aa2153c2a985f7149a03ec00a81db0b96281c40c824f0f85172e0028ae30d0a1a9425c85ca8d4b1f2434fc24f10411a16406824f0f7917de038835b00be001457185510a9e154c3ec87e1140e2b345888ae903ae1f343c381dd00a600842fb804080130c2c038835b00121eb400f8a428afb02142be85830b1715442a9804f0561160e2a9805f0a9e154402780fb002a076c526800515c6162c1b985830bf704a43e487c50beb12e43de4583965a001457185fb0b0617d4237824f0f9117ee038835b0012172e40d85b7849e1f122c5ca4d0b1516563fc81090f3d162e40f824f0f8d160e41a846f101915f6038835b000a2b8c3f082190afa2c04566837301c22b9a2bec0050fc22b8c3e7857d159a0dcc3ef457d800a0cf658881a50f99035600287de810b0014027855d0aa2154c110857d0a9e088427a833d01aa021219ec00506f21f6452687c3067a093c40c40d586f60dd443c80d5160200141bd80e106b6060425b8221009e15442a9858301f600540cd84670f4e00222c1c0d5160200141bd80e106b6060425b82210fa2084406b40d586f60dd443c800506f603841ad8221009e15442a7855301aa03ec00a81db0b06084410a880c8b07060425b822101ad0356002837b01c20d6c0c084b70442153c3e7821501a915f63ea8a5901f6023c155837b10b515ee52c80fb011e0aae1558060896f0014027806d00ca01c43fa879902121f7219ec005009e15442a987d9056303ec00a8af2855701ec03f811a846717c42c8418186de2c6a0a6c005009e15442a785530faa05344134169800a013c2a8854f0aa61f64415814d952203ea070c1290f8e29343ef40d78a9e03563fe80098b16219a002c04f0aa2153c06a800500c601bc038800901ae1e4441f834b0fde053451d85810302203c41d836b0b06208c25c8037035a0384390414d845a2b2a06bc009000a01b41554009800a01c4037806d01ae0014004807100da1fb442d4009809e0354002806f00ca01c400481690466087453e814d00c615442a7855304b21c1c5b5836d1666013c06a800500de0194038800902d2018c1198b6b06da221a119c14d009e0354002806f00ca01c4004816904661e4c42f88170696215425c82b1029a002442f804f01aa0014037806500e205a43c9834b10aa12e42a8854f006e06b4390832110b90ac640b885f0aa2144c285854f0916214c2378744846705340db804f01aa0014037806500e200240b4806d0aa2153c2a982590e0e08cc1758a07056212e43e089ed0fe50ac6119814d04b20024410804f01aa0014037806500e200240b485510aa600dc0d686ff06422222119c5530aa203540a682590012144c285848b0e0a00242a880d50a9e154c38384e7032a20820a6c00500de01c403680d7000a0194038806d0fce0534002806500da01c43f3800916c6013c3fb804f01aa0014037806500e200240b485130a160dac25b41698aa2144c285854f0aa620fc42b888116ca0964383887d0972139c43a8705140e0dcc158848a81c30c84421400980120dbc58d800500de01b403880d796ce2102004c00500e201bc031804f107e08840428060800b001406b800901c228ec2c080e30352) (ReplayFast.packedGroup 6 0x154c13445458a4e15121f9c55107e513362a784cc87eb15441fa43f78aa20fda1f8c55107e1117e294845e88cb14a423244638a52118a1d9c52b07650ebe29583ae876314ac1d844cb8a9e132a267c54f099d131e2a784c68a8f149c2a3454b8a4e152a2a4c5270a91099e2a982668bab0cc40844005800a29222e5c2d713fd16de002877c8b6b00143bc45af800a1dd22d5c0050ee516a600287688b4f00143b345a5800a1d922cec0050ec11656002875c8b1700143c0448389be159a1adc08901fe037219ac44d00350b1e2bb827513b90afe2718350856304c4208412b858e158415f4085810a2b8a084c04f14e2038a042c8590d72153c06c868c80a719542da404f8562013c00280530eee1dc40958a59020e03f40848a4d000a15443b6876115821d743af820b02520094042803d0b3a195c2d384830ef227b43bf4085800a07740f08ad50ed5014e00287710562021458084b7009e2934002876d155a1d843b2812905420cd4002855114b203f40a385c50c7616ac029835b08261dfa19ac1370efd0ac6042804f0aa2154c19a812b05610cd6042804f066a21540698b01104e2b8c57984b9002a217c2ed805d166d13a6100807b047d0cd602780d315c60214580804f000a1ddc3b5833509721e0a19ac0050eca048c10e8b010aa2153c2a983350302162c274846709f2066c02e8333802a03ea071c0050edd02160ef804f149a038a027c14b03be013c5808333000a02143bf4333800a1ddc19987828b1708742a7847909e1162602a8059082513a6002876b01ae1de43ba878104220d7416a830915290cf61b28886866b0de419a404f809e052e0028762809f077c0028777067a013c0a5800909d20a1c2a982890df913a62a889ed024e0a7c0b484e90af600142a785530ed217540ee81d902de2afa274c169066700142a7855316be1daa13fc0050eed052e0a5827f103621e409d85b684ff052c02d85590aba013c162833d0a9e154c004813b09d2075c2d281ed04fe1f942fb87e884ff077413f8865024e162c150807315b60ccc2c4458b94c6203a274c5590aba0b142c584e90fca093c3db44e985422b6c2fa869f0972093c406414b8ab2157402782c5067a219409385510b2a206c41e887b0fe60a842d488790b9620f43f980730aba15442a78797022e1694080805f0d06103c2748415029516a641e87f3054215642ae82c50aa620b412c86fc8b2b15642ae804f058a0cf42a885950af600242d485af0fca104c2a7855300be075c0f685f783461f8a2d7c8650aa20a842d784131042144c2858377091629fa2d7c2a1024e15442d785cb8826153c2a9805f06da075c0ee81ed150a068c40345af8aa2104c2a7855300be075c0f681a3101516a62a88b3f0b4b15742ad854f0aa629940eb45958ab2157402782c5067a162c002854f0aa61e0c3b587650972096437d458b8a9e154c3428b130c390cf62a7833d0b070174543457d93da00222bdc0050ed9120e1ae8ab4867b15444008008809f001402787708517019c54c404f81c6013c09d800884130f6c21a41df800a1dc20b4c0050f05013e0028763000a1dc4027821b15d205a43d8808306d601820b4c553009e153c10d8b1115d2075c0ee81df024e16bc0b4800901062aa20efc04f15d2156c0c0835482d300143b487790ece1d7410a802700d6055658c8040829b0a1c33f40e3800a1da41278760809f03540278b4f000a144c285854f0aa61da43b887770f06096425c877f153a122c3868774809f013c58d40d7800a1d9403a877881ab00143b5404f86f600263bf8005801200140278a74800b001402785510a9e154c06b80fb002e0d2402f80e2800b0024027855314da001457180d50012038c112822d0d0a28ec3c484b910a1038e2a9804f053a002206bc0d701ab0554004400b843e0a72004c005009e15442a7855300121f5407d80170af6001400487d50aa2154c02780fb002a2b8c00588171602209c25c89d110bd02161bd8b36801702142d48009810a001402785510012002c58084b701c203542a78551140e0cc4002804f0aa6038c3ec80fb002e0d241b9820881c7153c2a8804f0aa6038c07d85f7002e0d241ad836906e6014c2d286550bfa2abc43e40e3800a013c2a887d30fc201bc1b380530b4a19542fe80e308261f7a071c0050fc20d9c3e9806f06d22abc3ee40e186ea2cda06aca6101c1002e042854f0aa20024503833101aa1f5c00540d5810a002406a854f0aa2013c2a980d701f6005c1a4858306d20dcc43e40d5800a013c1ba80db002e176c06a4009800a2b8c00480e316020cf452685fb0012038c580833d0aa2154c02780fb011e005c00a80850bee2cb40a6816910d21eb400f81df00a60d6c209887883bf169432a859103bd05a600480e316020cf42a88553009e03ec0478017002a02142fb800515c61a14596814d02d2014c1ad8365148d05a60028ae31602169432a859102d212e441587a5003e077e01c82fd0332017c17941698b4a19542c887b310e6007c01c81b505fa222423e82f681c705340428005009e154406b8a4d01c604a407082970f85038e042814d01c6214400540e380121eec04280d7149a15442a9804f01f600542be8169036e0a2c071836503bd0a2e56a81dd009e296407e85f7149a014c2d286550b360a2c0d48ad1007a))) (q (ReplayFast.packedGroup 6 0x172603585c8910f08445854885803a2c3222ac35d08a9103e09b840e910304dc2e7485b804a216a22dc4d308b521fe143856c8c5f15cc317487d8aa2154c07c80170a9e03dc02e8349026a013a3c5c4d90f1521ee07683f490f303b41f9851d140921de1bd822700c121d613182c490e30584219486f8abe21b61d6850f0a9121ae10e819e90d30054007818c821f01e4087486782da0672432c44509b2118234fc69f01a1218e01980b090c30c2c18e479f826e1e7a42fca350ad11156167833685d305d450d402d805a0c4c22a82e8881f0dcc1f6840e8ce7136c2268345098d13c633981830cf513be277805f09e121761fd8395074d173e1f680f48b5b062423141bb8376173c2d6468580ce1a1218ec31d062a0c644e1431d936a0c744db485b820a019c01f48578a320ec2213c427069e159a428c30910a10aee0f28040856b0aec15a46658cca14d242ac02903c205523d0c7a101a91f9e1fd87e690a706944994851860622fa426c43b09a611622dec5bd1149212e1828990908f0d1c263484589c6012c1ac484385fe22c241ec833116520de1ff841c906b008c01c82e90bde164a419c30b062a263a418c393074d08ce1668232905f068c0d288a8905b17bc173482b850e15b4151c2a3104f17a433845bd834622b22d1c27914b513e60d481a5124900f60d4896e800f146428e817c8007016402b84f8800309640f0800301ba000400385a2800716f42dd85cf0b422c2c001803c904b0134411c2730acd168e10385a285bf0b7c28f4099813202d2410c279022e2b4c08d481f8aa609bc2b3465f8aee197a0fec32d03fa0cba40ec3d30759206e17184578876115a40cc12f0f85205e2a78a3b045a13c23d3c3ff0f4d20361a383568943110c250480b8abe0d041aa480987f20f92403c27909c6012c0ff4805850e0a92400c89f12a20c144a947ff8886117a3fec52d0aea151a3fdc3dd0a911286250845e8bbb0ffc2928245051217723fcc38908691fde26d83568feb182c1d347f389ca15c23f8c4e10a52159a3f7c521051227623f6c52909051fae21d84588fcf0e541d4447388e6147a3f2c5df0bad167e00e80390b3e28f23f1c15905851f860ad81168c47188c335478d8f1a0e9a2eec4d5037219642ee825a8fbf05e40bd851e8b5b081c2d647dd836a25723edc9bf08322462079c13504c603ca3ecc12f00c11f5e03f87d5826201823e8c37905f11f3e0b781d28f9b277c29a445b8876116a3e4cae507cd168e0f0803d0b4606ea3e3c125011603723e2c7cb0701191e01586468f87089403047c1940e1ef626d84c88b630c5c1d280390b6202823dcc09b01f513d602c805709e91ede11b827509c6011c0ff47b589be118a3c8c133012a02d2120c3710f2108ee120805704751ece33285368f631bcc24c86ea8f5f050420e47ad887211623d3c3930f4d1eae20e87a98c3a19ba3d3c3bd0ada0ea4304866a8f4b0f7421847a38aea159a3cfc08f01e51e761d6851908bd1e661cc83ac8f2f089414d479586f613da3c9c2530a911e4616b82f48f1b182c2ab460387f2107227dc6070c4e115c27d83a685070e641d8425f8506097a2c2c445068e131c27285688983161430184c08f171114263478984fa09a23c3c34707e11e1607683f28f071124223801a8f030e641f8477f84e2159a3b2c3fb0ec91df60af815300c11de605583ae8eef07342644775818a04523b9caef0a651dc60e682668edf05bc0ea476d95de14da3b5cb090ed3185c32685368ecf10ec2604765872a0fa23b1c22504c62b5a3b0c3650bf11d7e03c80608ebb003c0c44685828e1a1401e475b806606323a2c75b024a1d123adc9090252049c4784745824e2402390c44b098d08ce011830505e208cc01c44f384420dbc279471189c60d5a386c3db085d197626c865c8c7b0c9431e4335889e0cd2383c3e3081512061b684108127005c048809305f611fe23f84810a3d0b6e16d82d90a3d0af638382b7857a0adc2b3470780960902382c36b05e91c06041823e8dff04e403042b5856a159a2e4c01d062a172237ec101007d1bee26d84cc8deb111422f45c98cae00e20e0c2590422014c2e486f5000e070237ac259024e037235cc21f047d1a9614980608cc704f4331469f811a02d2346c03f0d0b27942e0468386f6193a33fc37705f5198e11689fc8cc30ddc17c465d888a133232dc37705e5195e2c989e5007d07de1b582f283eb07dc0fa85668cab0abc2b3464f845a13da323c3a50141063e0b9818e80df01bc18d864283fb0dac17d41f983fa15940fc410f821e0132322c4db0acd14061db86130a01190e1b083808c7b150c255463b80e22d5a31cc553141918c603f89ee8c5f149c4fb445b8a46116a1d5c52507550ea629283a8874f14941d344578a46115a22cc52308b1188e32786428c43193c31746118c9e18422ecc64f0bb117ee32e85fa8b67191c2d945f98caa2d2a2f5c6550bf117a62f585e88bc717ac2f145d18bd6174230ec6230c41186631186188c27188c309460b8c46182a301c63d0c7117f631e86308bcb179430145c58c7617122bfc6570afd17be32b85ee8aaf198c2ab45fb8cb6155a2c2c6610aad14063228500801b1614006457f8afe00321adc11f06b51536293854c8bef149c4fc45f5810227ca230c52908c113262a784c884d3) (q (ReplayFast.packedGroup 6 0x1b12514c7ab078a29043d5852314521a6426b83f90ed928a6520871b0f551dae1fc85370ed61944069861d1452107238dc4d307f21c6a520ca410f921b62520c6d90f5609cc076826901920fcc5208a4b87fe1b42520c27d154d287e53f8740941b0c0c1db47c9873227ca3b5c3c50ed51b7e24c86de8f871484269876c8f57055c379474d8a3a27ca357c4d709a61aba3a1c0c90e991d0626b871a8e6b05ac0ddc20703751c6e291876c897f12fc1fb460d8c1a1922373c3970f9215b2356c74107f61cd22c7c0490235130628e858e897f03b41398343148209220abc6e301921bac0ab80c9097e130434bc3f90db11306291857504e60fcc552827d098112fe0ab827301da27cc28c851d073209a450282e9036e0a4c13e85270aea207c26880ed0a46287c3e1833f10f6198c1bb8aa5141a0ffc3678889097d18d63d5856c8983094c3f144bf8c6a12fa1f9c6970d59055e06486eb0192292c0ab84c107e5163e05583d7075d130614386be87e7148c36c83f30ad912fe21d84be897b0fe43a143f387f2163a0abc0ed04e627cc28e8a7904e603b44f9851d0732055c134827d140a06dc06483f506620fcc19f8819022a027c378871b0dce03b41fa809f0e360cc425e83ff09811c6e3d3871a94f329943cb473987fe1ce252fc51d13ad292e26986ac948302a40248118897b1b3c25e86cc93af03b41398797029e29944eb49f381da09cc1fb8785067e299420849d787ea25f61a6811692c70ffc4be4753832a11c205ec0b9017a0452393c2fb06510f261c289f2855f148c52040c98e4e1b8c37880c901da0abc52a87530a82127c29f84a509de1b0c1e4888913551c7e4eb85368193032431c84df055e129438f40c9855e258c525849f0192295429f86e30da21bc411d84ef11121b0c1e4897f0d3608c435f46178c2e182442e4a4b8c72137c38fc71f08bd284e26f845e941703042a44797940a1e5c134497d87f21cca3bac0c70ee9258e2ba8a548ea7137c1398a4a8b7708c4415426b80b2104206ec29b04d5003606e85bb00191cde50985368e4f03243684725872a0f9a38fc449088e282a38dc73d09aa1a8a344c4df14bd18e626f8013009227fa157c273055e03b43a98a6509be10441b6833f06a116b64be81a312c50e7e1cf83bd078a18e21e3c24904cd0e7e1e38725073d0f1e39b83c70e350e7e1df8726855f032415784df0b5a298429784df13fe0e7c0248a79141518e61e1871e873f09cc28c851d073e118c0748638855f137c15785ad8032004c22385ac855f29542bc80c907c2137c13989ff009201143448351055e0e3a344c4df13fe012452a827306920abe505824900be017400a8689016a099c50282af02160332540c5210bf51b161e183c50d8929fe1e286da819322b4064412f825e0452249c4930ddd032652a857914aa137c13980ab02b20ec408d81150a321474231879101922c5c157826694fb09241344a0b84e6092400d80e9141509261238249003527fe4ff835694a301f41c740a1814229440a44a798a52154c12384490a3d29d624f854a94e302ac1ea83b2920302ac4804a6f81a609a2151c2a30ae1292e22f8a4b08c929b6244848714d70de41794a6580b604f41354a6189be128252ac52909be208a42fc3c510bd22b61eb8a6090f30f7c2fb43f38a5a03b443c8343067e0fcc17481bf0a3222b23a9c4df14a91ab63a984d70d59298e1dd8a6181560eca373c4bd0dcd297e02483589417281450582688da7297c33c83fd0da5297e1fc84010ced296e290876c94b3255c0d488b48ee714843b94a1b8a36099a4efc9df0a6522fe0a288048f1315b406987888bcf0a1c2f347318462179a25ec4e7097a18d631a85708d1322fc0ea46878d0e0fe41fe86888d0f1cc420086868feb135c2fd462b88ae1fd4315468b88061a2a4f0ca1b0a6518a631484569203056408d48bf889222fa345c3fb07fe1a2a411c55310451b7e0c189e08d2f134c26a86968c270f2c36f460b8c3a184c30583931201295613980ed07e6146428e863908c5292e28d86388f1b14943c64157808a055c08b481b892e206a43cc27310f10b7e16e82de949309bc3d144bd8882139c25e4a4789321ba2521c2550191290621d84d308b318a422c4a3d85ba027400d4a3586d20eb41cd839906911dfe2a9877e9437192c30a89c8941b14b424549ff86920da41ac49fd80ba0a6a4fcc2750f451bb629085230dd927de10d81da9377016c02e89ba93e70e2c03049ef8a4e15cc2b3476789a61d9a4eec09f0b452766143857093a30dd411389bb83b600641a4476987961da4484464d8c9a19aa392c3cd0e49050e0a18a2e936f04cc04a80f4936b02041c74919893e110c48c47ff893e1ffa48cc52d09091cae273872a8e9f139c3a7473b89ce1cea484c395101124061d383b705fe106a478c077145d23be009818c8a07140c2b348e78d3e033a3d1c5270f4522fe0b78462906f15b43d48836915b122c24384a305e510b61c483d9085922a60c384628c9b193429a48a5843608fa260c52309a61302444c4e70ddd130621d84c08fb70eec44484190fb60e94473488993760e9447748618dd6134c378400184160002412c5531049161626d858481270de404942bb86fa2182013c0270575214618788509037134c40d47a582b61e92035c06b007d) (ReplayFast.packedGroup 6 0xb9a3c6c4c3037d1e2622284c88f0b112c3a1477981da1dde13982688ee30cc4263476d848a09423b5c393076d1da61ea83ac828f01b40a38ab900711d9e18289bc8ebb177c12d474d913e11bc459474b8c0e20c23a4c2710ee11d1e3a181cd14351d0e26e87768e83012c388468b8aee21c2343c68b0d0d1cfe27188a88e73130c4e8445789a6115a013c069004d1cce26d880c8dc3138437046998aa61a62391c5510a9e21cc51d8a07009d0af603e82bc8e3b0c5401180388e37148c3fa4713846e08d4030470d84421f5a374c14508021072000c06900011b965348592853304f414c439d87320e7407d46e18892061423046d781d6028c08c46d5929e069445746cf803603a453e46178c2e24220f3c1b903cd064e2bd81930b291b2e1cd83b086670ccc0e945a7827a09a20c8c57b009e06442d346c58ace2c1408b46c1843608842644193949e064c0f080d480d700a403546af826a03ea352c0150eb91a8e11281da8323153c0c887a08d33006400a855101f6294c02e80db81b6013a34bc3d10765057e222815e8d2722dc4b981a912b113e61a18350897f12fc44b84f9123d18de09d80ce897f18dc25f415f82be1322326c64d129606d4451464d835606b4455463f91a226040d489668c6f06bc0d1889e8c1322e44bb81a912b9053e08d8119029e03ea2abc14f027d134602583548983261c4b982a1122912fe4a384f9114d10fe2ec866a87570eac4a381ad114d10f60ca8a0e82bf057c26e843d0ffe153c29484dd04f215e42b3443d888a1374266837509ee0884403415f888a137426681070096201c1a38221047e01540af8820875706ac0da889e820f041c22284dd039a13342648279009622a44038345040208840c2823f00fe006c0748116870f19342b44107839a111426e84cd020e22a41a28248869b0a4435242e589ba153c32f410784f2099c52a82b3100d037608383bb01ba00342bb816108620eac21a8387071a09cc20980ed087a045c2848049069e209206ec10714c60b9408380dd02a71b441e686c281bb003429883bb0712054c006815b02ae157c1c4870d075609cc209805f06e603741aa87910216290a172c2e50de5054e13980ed02a612fc3cb4153801a09cc5328153085d0b96006857304e6154c4f787a502b60eac34b8a5f069908261df86c2820f0034104810707a2154c006852b04e615dc2b38161086a10c41a783ab075a045c1cc82e4887703b41fb42e58abe1a4c21f4107841210ec083825505ca13043c880ab019513061398a2685cb056c00641078412130400682090ae610ec29582e5087e03b40728413070e10d408383b2890b015c02a829a85cb003413985530f2e29940a982e488b712b4242443f8766041c218443b84120f44006440786ea0182104c209080e10ec25f86d70d9e1a641fd874088771b44104843b0f860fec36c443b897e101e20383f30412148c36886d907f61db2203c20904e603b4134827d0f650b9620381168413082417286f2880f159c1a7843287cf0ea404f83e702290d3613980ed12fa0fda172c34d001a09cc2a989ef09a21b1439e84070e920fec1ca82e4869b0034139855313de134412186d1069a1b641ca83fb0876148c31f4407801a0d36139855313de147407683f7069a1f82202c39507f60f9e06983e685cb1e3417186c08413082417243ab84e603945324391948215a2172c7590d5e148c139873f05ca1d2c1fd855685cb1cfc006827301da09a450281b7044a0b9420381530f0a21ec08a811707220cc41a5809f0ece18dc30483ab05c61c343974209801a08240b0843d087d0826104840507f61cf41fd87130d460e5c365871d10fe060c22d46cb801a1b160ad84bc87b314b41ec443f887e039434bc5730f4a0f74349c413070e10d221fc00d02c215cc139855313de045c1a783dd086908261f9843f04110f662b983d909f7128c2a2443f84e6148c2ab4209801a0fcc2028161087a10fc29684bd0e921ccc3a387230726082225ec57307b21fe221fc00d0ae60f743c9443d84e603b4134829105260b92202c00d0aa609cc4f789d70db10b96139800d01da2884030833f080a21ea104c2e3091e18aa0abc389041103261c6838700c1003600687430192003437480c905ca090c28e87ab001a27cc21f81570a421b5429b83970c96192430a864113a610f44e4443f801a0324172851d13e61eac1e286d504861b2c1c985210a6e1da432586490c82274c21ec4b50ad10b9621e800d01920b943e484bc887b032417287c90f5600341e282730daa0e5c3c442e5801a032439c80c90f560f141f98a5a801b003437087ab001a1b7c34a415787761de2006c6e5001a147430c400d82ae1eac00683cb0d9d003637287ab02ae090c29180c901fa095c34c86cf09ae0ffc3a686d7072a291c29b864b0c92181c30a864109f6274c1d48725087a10fc172856d0112049c00644bf8a3a03b425f41578fd61d343d582730d261a5c0ab46938d260f143b541578fd61d343d58157143e1b1438d47eb8e9a1eac1e289630f851d363a686e48c3302ac1d8445b89a619a433586270c221fac506845a8aaf0e5c2ab8aa50c3209f453783e68dcb28a43708a290d2a1b7c51481570dc9290657083b88f1314dc32586490c2a274c3c483e68dbf10ec26986de945f01d451746c594e2))))) (q (q (q (ReplayFast.packedGroup 6 0x79a394c7550932127439447558eaa1cba4edc2ff135d1b9e06c86e693ab09c413349c9939a0ec24d7c2cd06ce2a524b5c96f076a23da478c3b51329218e1b083828cf71c0402f867a8f53111417b84cc8f4b218c2314781949e0dd43a14759806206320e5c4dd089e072c264475180aa01741c7470984de099a376c53713aa2762089c0a302251ba64d787a512b91b761b088f08db70d9c1194207840e2a5a33dc083071d19e602584e313fd158e291856284bb177c30a825d09fe276a306c3cb0fcd133e0a088268977005c00980b0876f134c54242f789da1c820a6c289029905561ff867880d301a40aa41458dba19ec0a286bc842b1ba443f4211842a08444a241798a22142428b851d0fbd04e604b813882ef0f543d4824702ee05e428d851105ee29b41dd848d0b960bcc1bb878105d60edc29986490e1212d64e982890ad90ede1cb85330c1a0eda0bcc3d50b9607dc53582f306ee1ea40bc851b099e12ec1dd83d714321b6c376875914d60bcc1bb824305d612d236dc3d70f021b6a25dc3d707a21d4225ac397076e183c30a8641139212d425d896a8f53029428e83b0814b0294056801a8667047c199460b950e1ea21dfc3bf0c151b9608f86e4927304f449c48c1861223020f3c4d503cd06462a9819081bb114406e4001824e00023eec1a90fb910c62bb84308327299c0c9480d8a9e2032412c06510491e361ba878c885b15cc21646f589b21bd2515c1331489161e2a7850b0a2613bc24483790aa2281c2c3804e8d9f09cc367462b89a618aa392c3fb0e49215e0198a2a8667019c42b404384c6015402b86af0666023c02142b385520acc2b34aa1844e130c3b7483d907a2652549c4df152508a6114819e8f53208c00645d98bb20942374c7a90dd1208e2718822953b0f4c3cc460b87fe182a54cc145104d2a4e1c4835087cf0e541f34a9189c61dfa43cc4a310f12a3e3ab84e70eb10d0e26f834306ad2a360c186ea899b1334263822709ed1a963528862951705d40cf822904cd05f60e8817c9513251412c894e950f136c4114a858a422bc24f9c4d913e520de2b284c88fe70914320438186be0e023aec3bd106d10de21b87f3099112ce259875c87e304840a4439987320d1c1f883b09487111452384df13e61ccc0b7803103da290a23cc4790f850b6e16d82f2903f15dc40f45b1811216c22c6c76d0b1a1d4a53fc08f01e9211e26d884683b300640e981d9044e19ca53cc3cb0ee529be26e81cd04e20802532c03301991f561b987d48acb157c2b282c094c713842314a5f851219920dcc1b904b5295605185a294a704f42084a4f89ba07342664a47868e1bea521c04d00ae01f450b81d4948301f40264a298a56159a268c4e309a11f6611687d893f701cc4fd4a2784ee0b12511c4ef09ee0dd4266404984e601243674a2189b61c8238ec4210e39287e17e85ca9437107c4f84a0f88461c72506c17515d608024fdc20d152d27ce2228462837b02041b781bc93d3020c38082b509c608f24ebc08313ad277e1f684128e3b0dcc38e49d784422b2a4e8c06d00710b1e163838e8fbf1f7c0ed419b88fa066a4dec31f0b9506f619281bc827304e405a4977825225da4c0c35d059e0ce24bec123041617e24bbc211152d24e61b7841f08212476383845485bb0dcc16e447584e6046a239c47508e5010e13c804302351bde14382890ded1be614386f88b7b09c42de489d821a22522cfc0650b3d225601780b09127224c49c895d034a22e2449c893035a069c44b4893923e06cc44f460987ba15122dec26d026a099a1d5c3ab0c1106d62de889d036a224c2de889d036a225244ec5bd036206cc0d3889c912706ac44948c186160bfc4604827904e21fa2f0c4e313d10fa62f083e8863b1234187831c836b06b40da81b31239259e1448aa490af04040a4470587a60eca120c2410e0a0d52125c019002e092a40dc8570f69125e24b881a929b20741cd89fe9297056405585a281e3006c0788a7c90eb09c443a81fe867f138c11a871301920cfc1aa492b889206143da479f880217ea327c3750c9d1c761f689fa8d2b2dac24346338dba060c34a458d8b1a18ca218c161086118a6038871c8ac7134c31442ab8ac60aaa3c9c02b0f250fae22584c885bb0b741f5834887e30fdc3cf83f092470724136489b89c21182386c37b0e1921ee1a3887a8b4f04dc2d3476d832a1db22dec9230b7a226a491c923035206944954923924606bc4a641918aba156c0fd8190814300640088273078d021e04381210141206e40d83cd13bd245641883931445096e144824504b5119626f84648df30a2437c4909844e076a468c36b05f1209e41388049157149420185fa8eab126c3aa48a9804200e20b9c1730eb5229e13b811691471f7c0e948738242051a34fc0cf02761a7a438c87d02951bfe37f80ce85e30b541b182f0904b007401c480d84f213744f747f98ae610d2111c443093e11820bac175044606623fac37105ae0bea3f5c221147210aa3f0c36108351e2626c87888f930d1c1fb47c38456067a3d9c35d07011eae2af87fe8c47188c2b6466d8a9e136c3d145fd8bfa19b23d2c46f08d6266a0e7c1cf038a0032372c01f011203fc03680df0dca00e23d0c2fb003206720bdc1d703a605ec2634797812a22022d8c01f0b611e4e1668301074a) (q (ReplayFast.packedGroup 6 0xe661cc86ce87fb19f420186d0876f0f5454a876881e303c418e439983a20f1a0aac1d1053503c624c80f10732138c33e83fd02aa14ac40f83b708021b8a0aac53501e2192c26985230ace05542fd45678da203c424bc4970d010ff633e80f1073214d4269864b0c922a1445584010da21c2c295827509c6159c4f3439987321a6a078c0f10de10e6607886df0de10d362728a2085cb15a43b8880884bb07343a487810f6e0d32078c2e501e21b4c07882e50a6a19244e983fd0cfa1b64371825d0ad20e642b643cb8d0e19f436c86d10dc60f2c306872501fe1072078c0f1068e19d428c8a4f0f521aea33ac5350c92274c32585df0f92034c567856d070e0e6613e84e50e8e1aea078c0f108961fba078c34705ca136c29a864913a6281428c844d089e15b413e867507321fdc1d8826f005e03c233ac15507fb14d4325871b0d350b961fe854f09b6197c28287ef05ca14d432586750d03055c36146758c0e12d636c86d50da10ff629a864b0a4613b42fd84b5089619d434083fd0f521fbc35946818f521a0233ac57709b6153c1378a290cea1fbe42384e5070d1ea629a864b0bbe1fbc12d84e5036e1ef225ac5350c96148c27685fb0f5214d432484b50d751ea62bb84db0a9e09bc40f8a290a0a281433a44ed89ae1a6a133c1cd0f0a13b413346d585c61b520bec24702f91a460db89ca82fb113c0be40f789b203da230c4610d21098e01782628eab2b543aa40f780be1ea2021c04301ed184e253861285cb14ac1724a578b4e1042319c2890d7516f626e81cd0e8616f447b82268c2708a444945d18ba21eb430945d18c66060c2e849738a620e7a3b8c4e50ee1029e28c80a7076124d649a88b7035e25ca3f3c6d10fce1b62385c4b50e1522f636888bd0dc5293606880cd025a02d2502c347108e27f6266836f86de0d42496c33109ca1e2a42ec15b0af1159e2bb85668dab0f3442e44d18daa24b21f7c70107de13424bfc3c906b119de1a0806085070a0c33b435581920d524b2c0110099130652984c0919f259446781a912fd076619a81d9003511c621c847092fb29041a8496392fa0d42353c3c50d4d1ab64b186ac8d431a8426b8714853728144fe8a7e84cf099c14d89fd84ce04d450246a789ae1a9a39ec05f13f91cee39d873c933b11340ecc1d913391bee02b805909ed17662b885d90cd5074e26d86fb03a6131a511c4db06b119162a786448acf15442b344598a4611624cec3450df5252626d82269243156c1ac4729895a1ca2469c3450cb9167608f8121029629342ce47298e52162a460c045071d212e1b5838e8e5b212c44f472b8e561cb244cc575118111a6234846b08da2672234c95308d2257a425c9530616255a113ca230991074e11381d2905f0cd426447678ece20bc44c81a912511d9e4a487671241210e032806d11a5078e48f88d503c6251223dc47b05b50c4e1168a5685770c4c15d419383260b0241ec5b50b560bfc2d7481b907a206c42588b4906717f42b841e78306079a40dc83310851b1e02f8ab08cef206c26f86cb13fe00c44e4892b009a016403e8349143119d6363867707f619d2363c40307fa1b1a53cc389108929ae3c18462888311042738752944b007434249f78886298a26ac4d50d350c7635f84930a6a0c7432449e78cfa0ff436c41c9815609c40e480a4939b0f444958aa292fb1fd419441c9848e072450285bd14fd13e626f84f892db06dc12d48a5919222943164203840227dc10140a7815e029c3c1494d835225b2461c4010ee51a3e0c1868e8f3f13543cf4863953a2532381c5310e0501de03b88628fa70f1453544478aee289207bc13501ed09862238a1282f309840bc47bf823e1f4c0908a4d0f7d22f61ff8a788c1315cc30446dd841a1b72444c07312f9057e26e815e90a3124c54248278abe15840fd47b1827a002a24ec8890de1124e249849d0a6229843d8479d89be1e7237ac9cd0ed11b3610b816b0972174a077c0ef0d9a0fd428e85a68d9b03bc1fb46138c261b3224ec49d0d85196632c831d93a621fa189c31d10a222f418988c2882f105c41342c38186031416146c9806200cc08d415582aa19d420086c88cab15dc4f3432787122a4c37a8a07064d0a9e1538654920309dc480417b82f6132a135c05504d52a963a5866895470eb454ac39b014a0eca543c39b07591cde0fd875903fd0fe61fc873682ab100c0aa4a5f827a018207cc08f01f11b9e1fe86e68e8f09c43a3425d851215b406c825d0cd11cbe02581168e071cbc3948a5f0e05289e2bb8161144d23de27584ed00c123ce47b88f3035e2232535c3f91429299e13c804b029d18b613c862c89d313a40fd4a4584960b6a097c135025d1a5e05586969423138c4fc47f987ba056c3fc466d84ee19b20f3c1e7109918b6271804b0401079e0f3862c86f70dec20849ef888a211a089c0e90225098e44a89cd075903de13180f6914b01fc45249c381062daa166c2cd05cd0f9e1ff83e682af15dc0b18156919309e402584e30405231e13c84e113dd1d76143875c9143228449848c18a5a1522451c931123e2286237893a8ecf06bc45047558a3e099445142bb857623243b389c282f308940bc42bb857623044634691894a0f4c2a2855f0f39118628783d314211126224816d08c117461e586908003040400041e78ba2) (ReplayFast.packedGroup 6 0x4ac0ba80bd073e233c4e288cb0db626fa115c5531376176a0aec23700020b1a054c27909c205642d1872f011e02a4535415184f205442d1872f011e04d64f9813505ed05462a784e10a520adc0ae8151100e071c3a08a831089060e0ac8182837b25b43c441918a52118c2ad851e83130f8c204414b927625e40f288e282131b240c4400181c61b0c2a78553002e0064115810909de161c18989090b0613d423b81df009e03542ed84070b5e052c11085ab107a15ec180834b0b6e16540de80010b49042611586c30aa2144c285854f032204242ea8a07000a122c41e85ab06060dea0c8c22b0b5205a410b86c30a9e154c00c857b0716013c13f82950d460ab41b280d503221694556816b097228cc2ce81dd0ba50e2e2d485510a26142c2a78331140e0014245883d0b5606ac1bdc3010b1618f42db422b8d8615442a7801700322c045798a73033203542bd84b703be013c02d822b15660cc450385db02d2001441e85ab02960d9c1a5812710aa16521b7c5730ff5099e2968a74838b0714064884484bb111439f8271039a1d0c52788d3078e0924327825d04cd09460ca8250841f14b4107425184a210fc2b643558ffe13841a2ca330683110c24f852d14da28dc02f822b05e6246219fc4850d710cd60ec871485ef061c0c2801a85cb084c4d7429d8bca0a7216dc68f0d7908062b0855f04762bfc02882008587127c44d42bb878a278215ac4fd0d2210da07bc65d01ee1f3a024c44514c2137c26680490f150ace52282f28557192c324861513a60b92153c4770fa102be1a38a43018a1d04057429f86ba18ea14ec2ff07010a4e01180390c5201b448742918b5a250a0f9c1f3047508f602f8a3883f305d443581f8844f087c4ea420f893e151a0ecc2310d51075e380880683a7100c48a41d182d6083c2e941cf802e012c1a18a668307098452a86e10036061c232417f89be1b120bdc5250da105c652586e282af08c434d415383061a6a09ac3450e8102a613b8159015104be5528568815f1ccc05788c1142d046e2e583568227001c1d640f192fa0d5a077c347142e1ccc0e98011148103ae07f8b0881bb01641c58726818f0d1453e400b80160c72062c2730586146407740bd818e03142d1400b8932002a057c4db00be0d04024817a815709dc08d88a701461aba024c4db06820dba005c0f10016252c07881590092002c34b80f0809303c413b800b015e012405580dd07320e6c30c40af815e163a055c0bd01e209dc055800b08a203ac02e899d0a6229c4381875105e612b415d40bd801603c413b853108a202f40558a710a561864075850f0a2a146428e805d0b060b6c22d40bd8a6a192c313800b01e209dc05e817f0156163c07589c900b60ec40eb819f000d02ae00580ab01e1012600580f104ee02ac48080a9022a04bc022811300920374074833502ad044e0788277001602ac08a87630152012406e80e905220cd44a4404981e209dc00580ab022a04bc02440eb822a01261ce83b0801703c40ac804909c603c402588a70016144c28280eb0ec60acc403400b81e2012402588a709c609dc22880eb026a1d8c40387b70c5a08d400584d30d9206340b885bd01da27fa075c0f10092054c2988451139e168c02581dd053e03f407584ad05fa06d42db8113039e138c15a8807119205bc3ad41cf916e221446f41b5864a2112089c77b110a1e6a075c0eb122e262c47081230d0a007445c40eb818a246c4d988e5119a048c51240498092054c22883f31179039e2858502817b2134378404981e2056407384510316136c2a780f10a6202f4282844b00920a9c30940bd81e209dc0a980e701de136c05e81130d4e25cc075815700ae01144bf40eb88a21f342e840bd84ee0a4c07280eb017a10242ab411381e209dc0a980e701de044c0ab80450236027c15541618ce606d43de411381e2039c13b80a902c2136c02b80450df6089c0898673036b074400d416188a214c4253815301e2039c0e787c302c22d44215416188a2062c0da415791ee073a075cb59052604aa073c0f102b2054c078827701ce113c05481d90146045407589cf02c102a6054858e81cf054c078827705ee055c11e83550d8e0a7407342f782a6273a11ec33f08a2062c26d815301e209dc0ab8347108e291c17b84eb02ea0d5411e88f701ce04dc09587750ecd0d560228732867f054c22885350c96189c19f86a70ba10cfe0a984db01e209dc50281568093113c226851b09b61c2402484c506ad0b0e1a3843a855714cc32586070fcd073e26d87bd098e073c33b40ef868e211c43d80ef06f5039e26d8347108e039c47b84cc82af14cc32586150c0e03c43d481570d69039e1a380e707e9058627686ad14b5055e35883e70d65054e07881610aee14c422881530096138c4538157026e0aac410835910ea08d406442ab82c2012c453813709c60cfc1f68807144e08941aa415782c2168c2bb868b08620e2425687290bc20314427415381e2055c1dd84470712054a0abc1570de2125c36841578a66192c30380f10aee09dc29884510c8a12d40ab82ab04fa1992155c50904ee169c513877916a2104a0abc57709b6287413b8645053a289c0ab8b5916a21b0425682ab0586220a14ec13d053a089411687bc896b03c42bb84db0a0e1a2c3c38389096a1b0a269c01911dd))) (q (ReplayFast.packedGroup 6 0x20a047c08f11d1027605188d5013a254c44f804112ae0d7c04080630f8a2092051c95b013a2544001c89f12a602040318023014600e42c8859914ba1794020895700f2243403d894706be02040318813102a1ecc1c18955082a103c481811f111227ec103894f12be000c4a240a38082020419586c2813b256c02c8813102a028c04e88d500f60eaa04ec059010201044ab80630152251c44f809d0c86257c21580410076256c409881508fe02f41a9409d813a180205eca2305b902a64ad881510260164051822f0755028e191847b0cc102760408a5d1049020e047895481032544020895700fb0c5444f4003898605e416e847300050106031807d11aa227c00e808100722004020895f0106251c44f807d11aa02043ee801d00c600e417e82a6810301044af8081113e200417e8951054e0c644ae40818b262794020895f113e01f446a8083128e0254040408f81fa0404481808f0b9d02562cf802703ba078448f8aa11289020604189550102254c3618321075502062c885f10082257c040890d0106251c1b182f11112119c4a7868312b50216091894f1272256a020c04112b2256c20f826a8083256c031807d11aa02044868951113e007418b89d10b26279402086fd120501062c989e50b22020c4a3820d113e01f446a801d010224340318085111217e44a7812111ea0254020803f03c203f40798944810b015402b836512aa0fb40648a0280d31e4447a404f818a0032023c48709120de40df400582761202000c51309c2117c2a78553008613840ee800115f2011c0c281e903da1a8c484871106b21eec198837d000a16ac438857b0b2a05a41b3802905da01a2023c5170a26142c28a81908003144c3da855d0aa2144c285854f00861384000804703fe1c441ac8181140e0da404181690b5e01844e1887101aa087c2d4848b03be11bc12c870e808f1544027857d009e011c0218a9f09c207741a8808501b60cc443880d50af616d40028a7b0b5205a41af816b06ea1f640ef8259024e06ea042c5510a9e13841a88a070662010c54f84e5010a16042d5887101aa15ec0ef883d000a29ec12c8127014502162a8854f09c20d44503833100862a7c272850b0a26122c2a988710af600142d4808510b211bc54d404f8152010c54f84e10002011c0ee804f013a0d4419880bd01b615ec43880d503be16d406b80050b5209641af873481b703840b440bd8aa2153c1a88a07066216ac43880d503be20f406b800504b2028e58e82e4813b15442a78351140e2a7c0518a3b0b021e3c04e883b107e1fa43df8839101e11bc03a89da813b28ec04e80a98b3a1692051c22d080d02762a8854f06a2281c042c83d0dba16d2027ca9f0696013c43880d50af6169413f8667023e01cc0b4858109720d940e885a880030174000801701b604f40044001823a13840c2848d0a261cfc021855d0aa2153c0ee82f7013a2a7c05180bd01520b1409e800108660bf453084a50dea205c54786870f4a1cec04285350e9e19443ed861d08361b7442040bd823a016c289851506960b84027827f01aa15ec2d282eb033604f4333833d00e61c8c36685a881532a7c051835106620b5c05480090aa21022054c05b0aa610542198299000a15ec0ef883d0b6a169406b835f11122c82051c1310011027602d855d008613840ff871106b2060419881690b2a00142d5887101aa0d9c01482130516169415c80e2808714a413c804b008602742d1872f011e04d405188230bc205fc34c805b1242076c0eb40a3813a168c13c872f011e010c02580fd03ba114405180a90c5a201c0c382f70f06211457f823d059609841a189c313ae1d043e0848b063a02f433d82fd094a09543ab814f0e9a210c41a888511b502f602185590152201c316823d04f202743978aff030e168c04788451386028c3c182f70e82012c1a189d70f82122c1308a79118e12aa054c0a30ab202742d182790e5e023c09a804b0a5202a417b83430e820b7c13289bb0f7102a604e85a304f21cbc0478135015218e43c18a628153232410d8279013a1cbc2d1808f0146156409a80430a5203b41f787de8147143453180a3013a168c13c872f011e04d402582f706861d0405489bb01f502a604e85a304f21cbc04782f704c214e4051804301ca07142bc40a38a2202742d182790e5e023c021804b0c5a201c17b8aff108a0d0c380822701f5027605e809d014604d204ec0bd020e073c13c80bd015214a43228043013a15e2054c0bd0a5209e4322854f0086012c270840d02be202c0e3877c813b09e40258119017a153c2948645088a02a404a809d0136147c29e8132817b02f442241338a76033205ec043017a2294025827905ee1b5c33c40bd82b6010c02582790a52005c13083430e820da40998483017a21720a7c8bb110a238a099c553029e030407140bd894a26d442240a980860bdc452404382b202a42d182790e5e023c17b8183108a1d041b4804b09c214a40218253094a27e42ba815d0325010e02580a90b4609e4397808f05ee0d0c0c3818502a2060c3a08a3d108a0da422e852909c2010c5308a79036a103c05e82350e2604cc067800913d102f62d182790e5e023c403822b0a5e147c132824a8087252c3a082d704f21cbc2d1808f108a0da4255846702ba201c3c6822b0caa0b1c20780630086) (q (ReplayFast.packedGroup 6 0x255c44f8069005a23541b08a3f12be07d443b889d0226098a01fc89511a9008e01189d0807300bc4ac807d007e00bc1d0895112b20c0405b890d113e008c0368055007100fe014803f11aa01e405488f480f300bc1da8958807f00bc4ac807d004e022c4ab8389007600bc4ac8951060200fc44f895506ae01941b184db0466119c03c403f805e25644a88029113e256c3cb803e811725441af802d113d01f61da88f480d300bc4ac831b104a16642f285970b8a164c4f280650052009c20a837f06c20d744ad895f12aa220404a8903128e0ccc020890c805f25440138069005e01f2034c06912ad020e1ed85ca80d3107c4ad402f87b6009a016c027082a022a014c951005a255c01488d5021a24340858903023e009c20a80fd00ea052404185c2805b254401488d5021a24340858903023e044401380fd082a204c40a889f004601b40a485c314ba00e418b842712b100a64a8802900ca227a014c027005a256401788f5005203f420a889f0b92255c214890d0d1a0fc2017c0bb005b00b447a802f113e00fe4818027082a0c5c41285970b8a0ccc05b890c805f01a4016c027005203f420a803f0b4217141f8815b1219009e04782fd005a2544017802701fa0d2c46a8029113e018e41280650cad009e017802d0696227c04788d5005a00bc1b48027011e0bf4031859f03ba1a92013c2fd11aa20942c989e50006247c2cf802703ba078c4a38b5900a100be048802f017702ec4ac402f812200bc09d895a805f00bc01683bb011e0cb41b5841112b502a60468894805f024444f895112aa0b3c016808f05fa0c844a98363005e235441285910bd6256c19b836d02761c1a017c955011e00b4190895306c625440018091113e008c17e802f021a042c486890300da274408f859112b617e41b6813b040a0182017c02f00c617b4048c02d011e23d40488325064225641da8952812323d44aa809101522562048c02d011e0c7c4a98363113e25744a882fd12b602f407e809100a70db40118953000601b40908873166208cc2c8846900a617e449c8205129e018414081370f8e240a05ec02d011e0c7c4a9836312a2257416782fd013a16442f885eb05e2119c2348939129e030c4868889128e13cc2578338815300b41dd895b06da028e15880ce813b227c41283ab11262a7c46a409b8d3e256a016c951005a256a045c6290b32179431d4083913e2974314402d8106255c04782fd0776030c05d890d113e23d404d8953064625444ae86290b2217ac4ad808b120600b41d5408b86ee103c09b891d12a900b631485930bde16440118953024201d4001881310222054045809d0bf2256c1b0835d12be2554331809305ae253c12680a30afe059c00d8033005a247a051c2d105a6140204ec0230006081404e894f12b60ddc52f409d80060a14108887301fa040446a81eb147d026e061890d12ae227c03a808f05fa254431485990bca0e02048c0c31219023e4a8808f12ae01f603e86c2811f000c4f8895a8107255c03dc40907c6227c31485910bd611544aa8373056218dc20840798e5613bc4af40778cb6256a031c89f00c6255c03b895900f6020c4a989510f3201e4037c6290b32179414f806e810701dc4ac806312ae0c1c361807b80ee2564031895700f625443cc8329113e18a42cc85e500f2020614f89550fea11dc4af83610c7501ee03b8063065d01e620c890d1412256a03bc3d500c6255c4a8807d0742227c01186290b2617bc16682e712a60b3c037c5cb12a901ae31482cf105a164a031c06b0186018c486406b92b22a1c3cc806b070a01bc4ad89ed019d01be500895a80d707dc4a983b511ea256c09d89ea80c70e84001889f12a201b4031806b10962002035c06d00c6008c01c85930bde0b341738953059607da031c02305fa0c7c01c895300ab164c2f782cc808b02fc47a404186c2257c386895a8007256c03780810082255c0318077121a02744a8889f0526008c2c885930b2e014c4f285c500aa240c001806b028e052446a841500f6280c4a383e30542037c4a7808b011d000e2c4808311aa01dc4868055120603fc474806f0122254400180810082227c14985910bd601144ab83e308aa255416b889502ee1e6202ac9510102010403b889f052616442f5804500de255c02a809b01ea220403c408392a202040208077113e0a4c2c885eb008a2434037895700aa0404041890312aa026c07a83e308a9011607e89510082255c44f85c9008a235204ec1230242253c047c13911e9020e082808e80ef254402c80570fae251c02a875f11aa227c03785110a3a0204020895700c6204c40a8077120617242cf810303ba0794474891f012200cc42b818f0596114441a407780aa015c02c875f11aa1f5c4a3889f010201dc2cf407987c601e203bc06f0a36144428e8057102607740f0807680f311544aa40778eaa2512037c951013a256444f806f11aa01e4486804112ae106403d894712b6020400182930b32179403b829f12be255416b85cb0cfe11dc197406f92a201644ad8057010624343eb8947113e02744ac80810082255c412859f0b2216640ee81e503c217ac2f2891f128a01bc3b7895f095e130c4c089548107227c00e809d12b2256c040804112ae10644e885930b3227942f280810082255c031805510b600fc1bf88e906ba) (ReplayFast.packedGroup 6 0xe435f403f801600bc22284df0aa214a440f86550cbe03ba01cc02f068e00e400589ef09ca1bb201cc00b001a1b441e689cf15261b0a017c00d0da20f04249800b09be14a400686d1005e00e433e83fd063a207c37185330ca2187432489d30ada217c20e83bf051a0a3c50a87e1028500e626f85510a52010c0278655063900be378800b09be1544294800d0da21aec18e802f0086195434d85dd0dc500be35d824509261bc400683fd0a661dcc144864b096615aa015c39505550036005849300561b8c1e2800d0cfa00bc01c88c2801b00ac37183c5092614cc32489d3001a00fc2c286d8807f124c299864913a6029c3da84df07f215a41be84e506b22c5c264402b8d2e00aa01dc38d146100be01d802b892600bc015403b85061bc433e86e3078a100424985210a66192c328879f0c3a1a6c495803b0db2106c1be84f9014900ee24987d305760df41988a188073124c01c86e3078a14cc2aa802c8073124c017c5550a6a00b437889cd09a900b632489d30c96185452186d9072e15a449683e4805700ac37183d1005a296c3cc89e6805b0eec01689e7150a12343ce800a805b0eec3cc402b8cfa10041e28a5a801b1a5c021869b092614d432585df0de200340dc86ba80531bc4430804309a9002e00586ea804f06540014025917606a44bc40238e9a22ea00fc05704421a52001c9510046256401682fd004e23a444f801f0052000c486802512aa204c40a83a500d6255c190802f0b26209404e88d500560eaa017c02711d2008c4ac83a5113e00944aa82cf005a007c17e882c804700b417e889f005200944aa831f12ae008c4a8402d80062434016806f12ad00b6012895512a2227c314802f0b261054016895a80570d3c15e402980062434015895b0052255c4f68003121a04b401280990f220fda014c9530072256444f830d0052254201cc003121a02fc015c89f11ea254c001890d12a220044ad83b50262256421080290902255a014c02512aa008e31480710055004e18b806d14ee008a001c0030282026a001c95b002600e4396895b0052000c50d403992b6000c01c836d005200ec1c74039804a2554009895306c60b5401d80390bfe255c03a87b2807725440128955082a107c4ab802f113d00e619d802512aa062419b402d8676062422a402985fa00944aa801312a60d8c01388e900062544014836d064a227c4ae806d04662cc42348591010a17e41028061026e04ec48188f501fe014a014c9510026254c4ab8075113e18a414e8598802700944aa800312a200a44ab807500260bf444f8629005716642f287b2802719841bb82f30006009c014802510262054365803907c214b41a9837705e6004c1a882bf0abe013430582b280530ddc20f8adc804b009c47480250052243401688d5020a02044de802d11aa00a4486802711d204144a8802b113e2004031402d92b600ec4a98029121a0d2c4ab8075004e23a42e5802d05fa240c44f86e507c62bdc01f402d826e00b201dc029121a0d2c4ab89510082240c08f804500aa256c01d8003040a018409e894f04320844105895f128e130c0f5896503a901560138029121a0104481811f12b600ec1a5895712a2000c422811504e601141028061027a253c10c821112be130c4f1404585fe0d7c51740418076256c09b89de80770dcc4ad4029805223541a5800300761f544ad403b804a255c01d895306e2172c19180bf11ea254444f862914ba01c41d5805b0006010410f8051129e25dc4a2403b804a01141af802512a2227c3148a5d00e2000c4ad8421081e1f544818205024a2a5a014c02905fa172c4004029804e23a401489030206227c4a8802b00c500a6012871d12b500964ad802711d2009446a89590696255c4a8889f0c52164c2f7879312a600a403d402592b2009c474803b004a01e44868067020a256c02a890312a20e9403488f5010e1054207406987da01da02ac079121a256c01388e9020a02044ac8055027601a42d9807280d3170c034407992b2009c474889f00ca01e448181030b62254203cc95b07da27b44ad895900f2254c04080fd0f2e01f203cc95b113e009c03c8903141e020407e8797019901e601388e90206287c03c406f8bea256a01fc37705ae0d24257802711d2172c17e8413007e04dc098813d0b8216fc2e38903121a253c53489e50bca03fc1ad806f0382095c4ab89450e720dfc1b0895e81070c5c361408192ae25442e4889e80f3009c474802500c501de4db8475145501ce01388e901fe02244ac864712a101be01388e90696216c46a406980062a0c1b4802711d216e41ad8069128e014410f8a8880d3009c4748089023e16e406f83e300e6052420a83690816256a02ac141004e0eec065403f804e23a409d8131026e23d4486890301fe0fc201cc02912a210544ab889f005e020c4aa402f8c521f2c14f402d86ee277a014c95112ae105444f862900de166419785e50101009e0138029005e00e44a9802d11ea023402a895700ee227c034803e80ef1e6405b842f02760a5a02ac03912a60dac02a82f30072254c017802905b20eb425d40558712009a016c03912a6009c02a8017005a255c1c48076805b227c02a803912a625444098815005a0d84049895e80ab02cc02a802f019d01564a8802f0052009c0018813102a256c21281310846)))) (q (q (ReplayFast.packedGroup 6 0x1bc44e9809d0ad2034c1a6409d8016094c02786d10176027422880a6813b002c02786d100220eec3fe86ef0162074a037c00b091a01bc3fe86ee809f0274005400980160aa402787a30f620022077c07b0eed03b600587ab041d03ae0cf819d00b6200a063c88d076a22ca05ec003017a0eac33d80c681d3124437b40e581be1f52070c8b71326033c4cb40df80b628b2069c3310c2e0282068c73702da209a063c0d3018e034445a40d381a622e206ec0a106a1036e46e8905020623aa06cc991116a033c4ca40d7809629ba06ac7f90015034e06589a481a30c2436140cf860a1b0a065c30b0d85032618a86c2806b00d43614037806e1b0a063c30f0d85031624a86c28183126c36140b986361b0a058c2ef0d8502b61e186c281570fdc36c40a1868e1b6203dc0ed0db101ce1de807280ef105c32c407387fe04ba036c7990db1011e0ba819d0452028201fc6ab04621c5a017c02f04ee0564025855b0a9e154c1018699022d00be13b8159005e15640ac85510aa609dc162804b015500be0f8802f022d00e636c85510025009e058860a804302c4411401f816205ca009c0b10bc1001e003800b07a6207428787050ae6282c25e4007801622b400583d3002220741cd850f0e0a2a7423080ad000e21bc2a488790ac2004c01f81c910c603c41a580c4802703e420486d9003e1b8c009893700ee031a00fc86700270a544c489070006053406c8072800f002c38283d300222a74204881d0736147428c850f018202e4003854503fa0cb4197856106d60edc010829501f2004c09f83c9032e007c3264021807e0a6c0e482e9008d004e00583d3103a143c00383b70e0a0cbc196836b073607f405c80c100222a742048519052a03e409f83c9032e007c31f40078162002c38280b901820f4c0088a9d081220741cd851508c20bf424684a30a82037436980c912c628a41db8321019607743bf829501f21d1409f83c9040a070c01c80070b3e219c0fa81ef00f5001e28c83a1000e11e44358027146a00844a08943127a242c49f83630025008601080ce8073232c44783b51189008603688a9004216442c985f90bde00e41b182cd1371033e48881af1121032e00583d30022207428c870508c2062c13d8a3f10c6009c0be40c98812138c26d818b0dc61bc406382af028a242a063c2db153213c2062c3d512c5030e08d836b14a102f64cd81ad116502ee17186c2816f02c454840b386221b0a058c527001502be29184d70e6102a618686c280ef219c03b40a7894e026425440a58e7a294a026c289048a148c1c9856d077a01344b3409f894a284c286854a813b0f5c008409b841e157c111409987be004204ac05b0169024e18386c281230c04361408f844a206437f408d935a11b44cc408b936625840d5897a81130f74008408780360924491408582a61aa2040c4d50de1003600680228023094c008407d82da1d6203dc8d7111606a446c4079833e017c3d0407782ea21ac0fd407580ae2c8a039c1950d6d01c60ca86ee804f1f0c0d087bc802301d40388575113201dc0138073033a08a40cf886b04ee004400a812b00be02c40b182b111d901de2ba886c808b09dc022407591321bba038c8990dde15d42a4850f013e0ebc03885750a9214444fa8899004e11e40d0822910ce067443580730e12004400a812b0aca09d4087882f0de2139c4c6814b05121a72039c22910d60b02038c07111320654001822910d6058c0954071874205c437183bd072615d42a4809f0a1a226403884e509ce1bc403983b90c22187c20e814101a101ce05980cb028218d413e824f12b20684435883680e315a41c8866f016618743d780ca80df123c361406b835e24c2034c8531169019e13084d280c714b427d406181d6180a029c35500a5015643381f880a7110c161404f8aa62922005c00b0de500be43e855d0ab21a640848b03005e0632026c6230cd2114c3a5404584a60112000c5590001012606c83e904bd01162ba87e28083206c361403f875a0ecc28e839b02aa029201dc4e7088217f44ec403993820d944e3402f83de00043f8402d929a22ba015c4690dd100360d288a080170034368802f0db20fec01c800b0de21354428400b805a1aec144802b001613642a7802d00721aec00686d1005e1b641ca85290a4200fc1dd83cd0d8627cc07b83310076195435f80410a6a123419340418c9619242ef87f313a60ad201fc5370e3e192c27285df037900e601c803f0de2002c270800d0da200bc36c83fb093a128436183cd008600ec2588a5a807f002c01f878b09ca00e201fc3310016010c01dc02d0d7600bc36c800d0da219f406c87650c36178c567403989260e1a016c00d0da20f042a9802d04e6002c01c86f109b214a401586550d7e111400686d1005e1b6429b864b0ca6181c30a85e90fce027c4f9803b007e050420682a506a21a24202827d018d00fe13986c9022a034c07480e50eca058447b833113f900ae005844509b200bc36c800d0da21b8c4e7802b0a6d00b600686d10782124c01c86f1001a1b4401786d907f6002c01685328073003401c89cf095e124c01785330c96194430386150c3a00fc01483ca807f00e401786d9001a1b444e784930a66192c1fd8a8080730c7400585290aa609bc2bb8482805f00e40178347001601240574039807e) (q (ReplayFast.packedGroup 6 0x5c17d800f0006134400680fe801f0094008803d0046042405a801705f6003c00a88e701b603ec00f803700aa04340f7818d00fa01840154023803e00dc008803d00aa009425f805107560bec030802310d2025427b4023800600b401180fe803f00dc008879101c600f402a827104d214742888097008a02d452680610212007c25f403780221e4408080f702720274047826c802300f401280550022040401980030d26014417d80c7035225aa008c03d004a004401b80bd05f6016406c8321019a035425d4059802200943fa80590212239c3a080ce80b30044012803705f600f402a8051875612fc03084d2806f004401e805900ba0dac01b8845013100de1bb80dc802301540018037002226a402880c6802301fc02e805900aa009404183730112062404c80ef00f6004204cc09911cd01fe02a8025010601fc044c0a7016d01fe01b8055000601bc06380a300a306a44ba403780aa009401e808300060424085807f00a227542888037014e01bc20880c7008a0694030893703e2022203fc10900fe239a044c10b021201444ea8511048e00dc08a8a650319020e001806b11f2260c1da8986805700ac07f898880fb037c05380e7022501ae0ca80fe807b0094049800911a200f202ac05502ea020c03580a5020e00dc03e882680d70154041819d10ce01e43e180eb039601ac040849d076a23fa041c1090216212202ac17500aa029408380370abe158450680d080d3116421c86ee807b020c0704025814a034c0348037014e0222011c003004a008c237803c8123067c06f80eb11f90226048808900de2344041409180de029401b855f01260024061808280d722cc035896e80df01bc05280d3006e01a42af80b30122002406180e08123034c03480910d2611f44cb40b380de034c03481050113024c00440818d26219c49a406f935209ac06f8089015226ac037808101661272040c26b06e60394260406f935209ac06f8089015226ac0c4806f09ce020405080b389b6132c0d086928153037c3ca4093812602cc05c88b08127264c06488b68123024c06588b6810702444598083131d024604880a91161001e003867c8233019425f40bd950e0bea000c001017903a600080e881370004274403f800200fa005c09b0015027e04f800a80c7018c00541178c12002a08ac0010401044e1b7800a8223000419a410f8682002a086c00103e5042e000823c8213000457f410784ce002a082c0010cf5040e00086a08203000439e40ff80021be207ec00105b503ee00087ea81f3203400540f78002121207ac4bd001503ce1ec800a81e322b400540dd885a002a06dc00115f903662a6800a81a717dc00540cf800218c205fc3df001502c61ee800a815b27d400540ab8a82002a053c57300150296296800a813b000414a409980020592044c001047d021e00086bc8103000438c406f80021c5a036c49f001501a6251800a80cb000411d4061894a002a02dc543001501162a5800a806f152400540358a7e002a019c001067d00c600080a4803b002c2b984cf0869006e05d85628013002c00080090066128c00d8933003a00c401a89a6803b002c00080090066129400d801d126500c600580090066128c00d849d09ca072c018800b001200cc251819c806b1fac4b881a30f86000a019c9a5003624cc0d988b48037002c004887900361e4400580090066269425288fb09a60f7c4d089a30cfe23c2019c00b00020024246862f10ce000c0d5897115fe08f4037401b8016002443c801b134a00cc4338003006a06ac4b8403580160004004887907be006c01988670006152c28889a504761fac0f48aff134e09b4583846b0df22612019c00b0012006c4d28879126606c40d3804512e1007611d82db12e2054c0ec401b80360074018c06900050076005800907be268443c819d01d6067c00c88fb00be0bec478401b8016002425284d310d2062c01880870036059c0b7816d12d200040ee8009120a22d452c897115fe07c458388dd130a019400e88870b9a20a2018c00b00120f7c4d08905006200cc45a899111ba036c47580650b610026000805b000601b4004805f00b222d404089950b960de44cf89a7042e1cf44c2806114b200dc01a89710ec22bec11c859b0be62372040c2eb01b1002600480ed05f20362004c06d09a60022030c0610252048c47d80bf1225016e005806d00c205b41ee819900b6017c037c411134501b60348003001601b404d806f10d625c2037c933035e22d2036c933116a06cc03489a5000612a423e80d880c3268445a80831321014e1048830800f000435f800b000e0f3c2b982871056055c05b86bb0dce01b2003c6e3000e02b410a804f80021afa022c86b000500be498892f019e225a008c51d0155002617980408003002c000827702b215d412982c9045e02240138045002200bc33686f100121fb4375869b0d7601bc0f340098ab60022017c00b0aea00bc00940018002004604c800a8003027400086eb0022002c26f834504450046029800a80030274375800b002200045084011809e1b44005804f011205c437186ef001602c41c9809d00220eec3b5860f0c2219f437586070c2a22ac30f84df0752020420d806106fa037204ec00b0132002c129806f01121b8c027817100220eec368867d072602ec1d3862b0c0a) (ReplayFast.packedGroup 5 0x1400d800d0182007c0798171017e018c2288019003a00cc018804f0da21b8c05783bd0d36000c148401f89221bba00ec005003a006c00680c101e605c405f806308a2006402786d10dc602bc1de869b0006022a00ec22f1056013a00dc4650dd500360068019850e013a006c00d001e045c28680a50dde013c375800b0546226c0ab400f822e02943778071001620cc238400d800a00340b8800f009e0a1c37580af0d36006401988c8803300140b8800d0dc6003c02782870dd602bc34d80190da205ec06b8861000e01dc05f89b28033001437586d1009a1aea007c04f000a2194006817b02e21bc4014803b0bce1bbc4fb800e802f124421c858c80230014368400f82ae013a005c04f0b76139c272800b050e1bc43758789088a1a6c0db87430d761db43f2825a8017148c21c800b001e0914121845109ca005c00886ba802f119c24e40118d3609c40e68749039613740198736801f19042eb843c80170a1c27f8250800302ac000400980b60002003c6f100361baa002c0f1000d000e2b0855f02ea034410e8aeb01350006008804f0002003c004800302ea00140828075100e03b40cc8a37003207dc00a802e800b000c0058005108a019400a81571249002e00580430d122b12001c0ed000600144228118800b21140c54003800a041407184bf03160eac01a80128003001405f800f001200140018027008e00d444980010756019c08582f48007003c0048003033e067402b805f00320e3c17a80408007038c00280030026012c02184e3006a224c00084d30481000e001809d00ca01ac0164011817e0012007c009001b1b8c0278a990cf900260588005801a00f400280d900c2062c0048321001e009400a8081097e24c407583b511e5001601e800f00120034037801100c20c840c5801512620ed44798005126d005654680848023009400480ad008a1584288801105d60054001801706da00c42408a570276020a00bc00f004a0034046803f12e900560378011076a00940484011808a144405685610abe00940068011007e00540cf819d045201e454580df089226c4074899a802b003c1d54011801e00944b780790755003e0068064801300940048093001a019400780d9091a01840c5801102a6249401f8015003a040a00ac7ad0c4a274c43f804e801f027c007800d031601940088153126e249406f80a9007e067c4514011822220ac043400f801a019403c800f05f628cc25f400f86ee040403c800d00ca003c03083aa801f00340c5893701fa0a1c4c4400d80aa00f4008800d00ba042c05a84bf07560184434400d806e004402a8025003e008c08480fb016a))) (q (ReplayFast.packedGroup 3 0x1e00280030012000400586ef00c61b44246801b00420ff4003401780060004004801d0c66005c03180050da202ec001848d003e1b8c2b786690c4e181c22b86f101f20ff4029401f800a01cc3684017803a18cc35d80170ddd00760018001016d006e272800b0f0a1bba00cc6330dde01c435d800b048a1762007c3950091000e0278287001a000c00c86e3022e003c052801e8033001402782870da2003454c875d0f4e19f40a089dc801b013c0ab882a8007000c033800d0dd619f400c8a61021d006602782870dde01c400585710bb219ac33884fd0c4217a43a988bf100a0314371814101e9003602186ea8007) (q (ReplayFast.packedGroup 2 0x55c001800100120054494800700c60822003c0030012013c002815700ca11440c5801512520044276848d00d20e8c4934005800a000c00084510da2005c272800b0dde001c35d800f07fa0fec01c400f800a138c36880030012000403180bb009e12342b186f10a9e0fac3908013036e0cc4050800f0cf9) (ReplayFast.packedGroup 1 0x68003000201b4246804f0dde00ec378825d003100063758011000a0194228818b009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21823 : (runProg 6 (evenMask 217) (s21823,get4 s21823 0) p21823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h110 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21823 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6368,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1127,(R u62 Z2364 62),Z3691⟩,⟨⟨(R u71 Z369 71),Z6688,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1555,Z2656,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨Z654,(R Z7262 u47 47),Z654,Z654⟩,Z1820,(R (R (R u57 Z2948 57) u59 59) u61 61),Z5527⟩,⟨⟨(R u20 Z868 20),(R Z7730 u47 47),(R u20 Z868 20),(R u20 Z868 20)⟩,(R (R Z2053 u38 38) u56 56),Z3320,(R Z6024 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6448,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),Z2487,Z3762⟩,⟨⟨(R Z462 u12 12),(R Z6814 u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1614,Z2695,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),Z7497,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1850,(R u62 (R u57 Z2966 57) 62),Z5683⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7759 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2136,Z3376,Z6104⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6524 u47 47),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R (R Z1234 u84 84) u120 120),(R u57 Z2518 57),Z3835⟩,⟨⟨(R u76 Z584 76),(R (R Z6861 u68 68) u98 98),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1654,(R Z2744 u61 61),(R (R Z5359 u26 26) u90 90)⟩,⟨⟨Z758,(R Z7554 u47 47),Z758,Z758⟩,(R u102 Z1900 102),Z3115,(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R Z1049 u5 5),(R Z7820 u47 47),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u43 Z2245 43),Z3470,Z6200⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6604 u98 98),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1484,Z2608,Z3877⟩,⟨⟨(R Z623 u5 5),(R Z6999 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1706 u98 98),(R u126 Z2816 126),(R (R Z5399 u26 26) u90 90)⟩,⟨⟨Z800,Z7601,Z800,Z800⟩,(R u7 Z1987 7),(R u126 Z3203 126),(R Z5964 u68 68)⟩,⟨Z1079,(R Z2289 u107 107),Z3595,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6392 u47 47),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1135 7),(R (R Z2448 u107 107) u127 127),Z3710⟩,⟨⟨(R u1 Z392 1),Z6712,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u63 (R u27 Z1566 27) 63),Z2663,Z5014⟩,⟨⟨Z680,(R Z7367 u47 47),Z680,Z680⟩,Z1824,(R u121 Z2953 121),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7738 u28 28) u47 47),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u102 Z2067 102),Z3326,Z6044⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6464 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),Z2498,Z3778⟩,⟨⟨(R u76 Z477 76),(R Z6835 u68 68),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1634,(R (R Z2715 u84 84) u120 120),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z7518,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1866 u68 68) u98 98),(R u126 (R u121 Z2996 121) 126),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),(R (R Z7763 u28 28) u47 47),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2159,Z3385,Z6136⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z6548 u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u121 Z1280 121),(R u121 Z2542 121),Z3858⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z6876 u68 68),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,Z1658,Z2767,(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R Z780 u12 12),Z7584,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1923 u69 69),Z3120,(R (R Z5832 u56 56) u120 120)⟩,⟨Z1054,Z2253,Z3517,Z6232⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6632,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1496,Z2619,Z3882⟩,⟨⟨Z631,(R Z7097 u28 28),Z631,Z631⟩,(R Z1735 u38 38),(R u63 Z2839 63),(R (R Z5404 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z7647 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2007 71),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z5980 u68 68)⟩,⟨Z1103,(R Z2320 u61 61),Z3619,Z6308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6409 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1143 7),(R (R Z2452 u107 107) u127 127),Z3719⟩,⟨⟨(R u65 Z421 65),(R (R Z6790 u47 47) u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1581,(R u20 Z2670 20),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z695,(R Z7441 u47 47),Z695,Z695⟩,Z1829,(R u121 Z2957 121),(R (R Z5581 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7743 u28 28) u98 98),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2083,Z3351,Z6060⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6484 u47 47),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1193 20),(R Z2503 u110 110),Z3789⟩,⟨⟨(R Z491 u90 90),(R (R (R Z6840 u28 28) u68 68) u98 98),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1640,Z2722,(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z7524 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1871,Z3071,Z5761⟩,⟨⟨(R u20 Z983 20),(R Z7779 u47 47),(R u20 Z983 20),(R u20 Z983 20)⟩,(R (R Z2187 u98 98) u110 110),Z3413,(R Z6160 u47 47)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6572 u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2560,Z3863⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z6881 u47 47) u68 68),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,(R u1 Z1668 1),Z2772,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z787,(R (R Z7589 u28 28) u98 98),Z787,Z787⟩,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R u126 (R u121 Z3156 121) 126),(R (R Z5850 u56 56) u120 120)⟩,⟨Z1067,(R u76 Z2281 76),Z3534,Z6248⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6648,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1535 126),(R Z2635 u59 59),Z3886⟩,⟨⟨Z644,(R Z7185 u47 47),Z644,Z644⟩,(R Z1788 u3 3),(R (R Z2873 u120 120) u127 127),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7692 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R Z5996 u68 68)⟩,⟨Z1114,(R Z2342 u110 110),Z3642,Z6324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6424,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1149 7),Z2472,Z3739⟩,⟨⟨(R u65 Z428 65),(R Z6802 u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1603 u127 127),(R u20 Z2681 20),(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R Z703 u110 110),(R (R Z7465 u47 47) u98 98),(R Z703 u110 110),(R Z703 u110 110)⟩,Z1834,(R u121 Z2961 121),(R (R Z5647 u56 56) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z7751 u28 28) u47 47),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u121 Z2115 121),Z3359,Z6084⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6504 u98 98),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R Z1229 u84 84),(R u57 Z2509 57),Z3806⟩,⟨⟨(R u76 Z575 76),(R (R Z6846 u28 28) u68 68),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1649,Z2735,(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z7529 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1894 u5 5) u38 38),Z3102,(R (R Z5776 u56 56) u120 120)⟩,⟨⟨Z1032,(R (R Z7805 u47 47) u98 98),Z1032,Z1032⟩,(R (R (R u43 Z2212 43) u47 47) u59 59),Z3445,Z6180⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6588,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1461,Z2582,Z3873⟩,⟨⟨Z609,(R Z6989 u47 47),Z609,Z609⟩,(R u65 Z1700 65),(R u126 Z2803 126),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u76 Z796 76),(R Z7593 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R u102 (R Z1976 u98 98) 102) u110 110),(R u126 Z3195 126),(R (R Z5869 u56 56) u120 120)⟩,⟨(R Z1074 u69 69),Z2285,Z3575,Z6268⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z6664 u47 47),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1546 126),Z2646,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z650 u69 69),(R Z7248 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1816 u67 67) u107 107),(R Z2877 u127 127),Z5516⟩,⟨⟨(R u65 Z854 65),(R Z7696 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2022 71),(R (R Z3315 u120 120) u127 127),(R Z6012 u68 68)⟩,⟨Z1123,(R u62 Z2351 62),Z3661,Z6348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6376,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1128,(R u62 Z2367 62),Z3696⟩,⟨⟨(R u71 Z370 71),Z6694,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u63 Z1557 63),Z2658,Z4987⟩,⟨⟨Z657,(R Z7322 u28 28),Z657,Z657⟩,Z1821,(R u121 Z2949 121),(R (R Z5529 u56 56) u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z7734 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2055 u56 56),Z3321,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6452,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2489,Z3763⟩,⟨⟨(R u76 Z467 76),(R (R Z6815 u47 47) u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2700,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z713 7),Z7499,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1852,(R u62 (R u57 Z2970 57) 62),(R (R Z5684 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R (R Z7760 u28 28) u47 47),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2147,Z3378,Z6120⟩⟩,⟨⟨⟨Z287,Z6528,Z287,Z287⟩,Z1235,(R u121 Z2535 121),Z3837⟩,⟨⟨(R u76 Z585 76),(R Z6864 u68 68),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1655,Z2761,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z773,(R Z7561 u47 47),Z773,Z773⟩,(R u102 Z1902 102),Z3117,(R (R Z5825 u56 56) u120 120)⟩,⟨⟨Z1050,Z7825,Z1050,Z1050⟩,(R u43 Z2247 43),Z3471,Z6208⟩⟩,⟨⟨⟨Z334,(R Z6616 u98 98),Z334,Z334⟩,Z1487,(R Z2611 u98 98),Z3878⟩,⟨⟨(R Z625 u5 5),(R Z7000 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1726,(R u126 (R u102 Z2818 102) 126),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u76 Z803 76),(R Z7627 u47 47),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u7 Z1990 7),(R u126 Z3206 126),(R Z5968 u68 68)⟩,⟨Z1082,Z2295,Z3596,Z6296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6400,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1137 7),(R Z2449 u107 107),Z3713⟩,⟨⟨(R u1 Z398 1),(R (R Z6728 u47 47) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u63 Z1569 63),Z2665,Z5029⟩,⟨⟨Z683,(R Z7408 u47 47),Z683,Z683⟩,Z1825,(R u121 Z2954 121),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7739 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u102 Z2069 102),Z3328,Z6048⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6468,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1174 71),Z2500,Z3782⟩,⟨⟨(R u76 Z479 76),(R (R Z6836 u47 47) u68 68),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1637,(R (R Z2717 u84 84) u120 120),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u71 Z733 71),Z7520,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1867 u68 68) u98 98),(R u126 (R u121 Z2997 121) 126),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R Z7765 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2160,Z3386,Z6144⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z6552 u28 28),(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2544 121),Z3859⟩,⟨⟨(R u76 Z595 76),(R (R Z6878 u47 47) u68 68),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1659,Z2769,(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z782,(R Z7585 u47 47),Z782,Z782⟩,(R u102 Z1954 102),Z3121,(R (R Z5835 u56 56) u120 120)⟩,⟨Z1056,Z2254,Z3519,Z6236⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6636,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1497,Z2620,Z3883⟩,⟨⟨Z632,(R Z7132 u28 28),Z632,Z632⟩,Z1765,Z2863,(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z7686 u47 47),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z5984 u68 68)⟩,⟨Z1105,Z2332,Z3620,(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6410 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1145 7),(R (R Z2453 u107 107) u127 127),Z3722⟩,⟨⟨(R u65 Z422 65),(R Z6793 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1582,(R u20 Z2675 20),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z7448 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1830,(R u121 Z2958 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z919 20) 27),(R (R Z7744 u28 28) u98 98),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,(R u57 (R u43 Z2086 43) 57),Z3352,Z6068⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6488,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1206 u56 56),(R Z2504 u110 110),Z3792⟩,⟨⟨Z493,(R (R Z6841 u28 28) u68 68),Z493,Z493⟩,Z1641,Z2723,(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z7526 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1885,(R (R Z3092 u59 59) u64 64),(R (R Z5765 u56 56) u120 120)⟩,⟨⟨(R u20 Z986 20),Z7792,(R u20 Z986 20),(R u20 Z986 20)⟩,(R (R Z2188 u98 98) u110 110),Z3415,Z6168⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6576,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u76 Z1439 76),Z2566,Z3864⟩,⟨⟨Z599,(R Z6936 u28 28),Z599,Z599⟩,(R u1 Z1669 1),(R u62 Z2777 62),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z788,(R Z7590 u28 28),Z788,Z788⟩,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R u126 (R u121 Z3157 121) 126),(R (R Z5857 u56 56) u120 120)⟩,⟨(R Z1070 u69 69),Z2282,Z3545,Z6252⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6652,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1536 126),Z2640,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z646 u69 69),(R Z7205 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1813 u67 67) u107 107),(R Z2874 u120 120),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7693 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),(R u126 Z3302 126),(R (R Z6000 u68 68) u98 98)⟩,⟨Z1115,(R Z2344 u110 110),Z3644,Z6328⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6428,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u71 Z1158 71),(R (R Z2475 u47 47) u64 64),Z3741⟩,⟨⟨(R u65 Z430 65),(R Z6804 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1604 u91 91) u127 127),(R u20 Z2682 20),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z704 u110 110),Z7484,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1836,(R u121 Z2962 121),Z5665⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7752 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2117 121),Z3372,Z6086⟩⟩,⟨⟨⟨Z247,Z6508,Z247,Z247⟩,(R (R Z1230 u84 84) u120 120),(R u57 Z2512 57),Z3823⟩,⟨⟨(R u76 Z576 76),(R (R Z6847 u28 28) u68 68),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1650,Z2738,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z7530 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1895 u5 5) u38 38),Z3103,(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R Z1044 u5 5),(R (R Z7809 u47 47) u98 98),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2242,Z3446,Z6184⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6592 u47 47),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1469 u30 30) u61 61),Z2585,Z3874⟩,⟨⟨Z615,(R (R Z6993 u28 28) u98 98),Z615,Z615⟩,(R u65 Z1701 65),(R u126 (R u102 Z2806 102) 126),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u76 Z797 76),(R (R Z7594 u28 28) u47 47),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1977,(R u126 Z3197 126),Z5930⟩,⟨(R Z1075 u69 69),(R u76 Z2286 76),Z3579,Z6272⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6672,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1547 u90 90),Z2647,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z651 u69 69),(R Z7252 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1817 u67 67) u107 107),(R u57 Z2945 57),Z5517⟩,⟨⟨(R u65 Z856 65),Z7701,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2023 71),Z3317,(R Z6014 u68 68)⟩,⟨Z1124,(R u62 Z2354 62),Z3663,Z6352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6380,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,Z2429,Z3707⟩,⟨⟨Z387,(R Z6704 u47 47),Z387,Z387⟩,(R u27 Z1558 27),Z2660,Z4994⟩,⟨⟨Z663,(R Z7357 u28 28),Z663,Z663⟩,Z1822,(R u121 Z2951 121),Z5561⟩,⟨⟨Z897,(R Z7736 u28 28),Z897,Z897⟩,(R u102 Z2057 102),Z3323,Z6036⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6456 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1169 71),Z2490,Z3775⟩,⟨⟨(R u76 Z470 76),(R Z6816 u68 68),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2706,Z5287⟩,⟨⟨(R u7 Z716 7),(R Z7512 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1861,(R u62 (R u57 Z2971 57) 62),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),(R Z7761 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2151,Z3382,Z6124⟩⟩,⟨⟨⟨(R u102 Z288 102),Z6532,(R u102 Z288 102),(R u102 Z288 102)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2538 121),Z3840⟩,⟨⟨(R u76 Z588 76),(R (R Z6866 u47 47) u68 68),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1656,Z2764,(R (R Z5361 u26 26) u90 90)⟩,⟨⟨Z774,(R Z7568 u28 28),Z774,Z774⟩,(R u102 Z1903 102),Z3118,Z5828⟩,⟨⟨Z1051,(R Z7827 u47 47),Z1051,Z1051⟩,(R u43 Z2248 43),Z3472,Z6212⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6620 u47 47) u98 98),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1490,(R Z2612 u98 98),Z3880⟩,⟨⟨Z628,Z7032,Z628,Z628⟩,Z1732,Z2825,(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z808,Z7629,Z808,Z808⟩,(R u7 Z1993 7),(R u126 Z3208 126),(R Z5972 u68 68)⟩,⟨Z1088,(R (R Z2316 u47 47) u61 61),Z3613,Z6300⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6404,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1139 7),(R (R Z2450 u107 107) u127 127),Z3716⟩,⟨⟨(R u65 Z415 65),(R (R Z6754 u28 28) u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u63 (R u27 Z1571 27) 63),Z2666,(R (R Z5051 u56 56) u120 120)⟩,⟨⟨Z689,(R Z7413 u28 28),Z689,Z689⟩,Z1827,(R u121 Z2955 121),Z5577⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7740 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u102 Z2071 102),Z3339,Z6052⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6472,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1175 71),(R Z2501 u110 110),Z3783⟩,⟨⟨(R u76 Z481 76),(R Z6837 u68 68),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1638,(R (R Z2718 u84 84) u120 120),(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R u71 Z736 71),(R Z7522 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1868 u68 68) u98 98),(R u121 Z3046 121),(R (R Z5702 u56 56) u120 120)⟩,⟨⟨(R u20 Z980 20),(R (R Z7766 u28 28) u47 47),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2183 u98 98) u110 110),Z3388,Z6148⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6560 u28 28) u47 47),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u27 Z1353 27),(R u121 Z2550 121),Z3860⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z6879 u68 68),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u1 Z1663 1),Z2770,(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R Z783 u12 12),Z7586,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u102 Z1960 102),Z3123,(R (R Z5840 u56 56) u120 120)⟩,⟨Z1058,Z2256,Z3521,Z6240⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6640,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1498,Z2623,Z3884⟩,⟨⟨Z635,(R (R Z7134 u28 28) u47 47),Z635,Z635⟩,(R u43 Z1770 43),Z2864,(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7688 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R Z5988 u68 68)⟩,⟨Z1108,Z2336,Z3632,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6412 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1146 7),Z2454,Z3735⟩,⟨⟨(R u65 Z424 65),(R Z6795 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1601 u91 91) u127 127),(R u20 Z2676 20),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z701 u110 110),(R Z7449 u28 28),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1831,(R u121 Z2959 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7749 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u57 Z2089 57),Z3353,Z6076⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6492,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1210,(R Z2506 u110 110),Z3803⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z6843 u28 28) u68 68),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,Z1643,Z2731,(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z7527 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1888,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z7798 u98 98),(R u20 Z989 20),(R u20 Z989 20)⟩,(R u43 Z2198 43),Z3441,Z6172⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6580,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),Z2576,Z3866⟩,⟨⟨Z605,(R Z6961 u28 28),Z605,Z605⟩,(R u1 Z1672 1),(R u62 Z2781 62),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨(R u76 Z790 76),(R Z7591 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R u102 Z1974 102) u110 110),(R u62 Z3191 62),(R (R Z5860 u56 56) u120 120)⟩,⟨(R Z1072 u69 69),(R u76 Z2283 76),Z3550,Z6260⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6656,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 Z1541 126),Z2644,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z647 u69 69),(R Z7217 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1814 u67 67),(R (R Z2875 u120 120) u127 127),Z5513⟩,⟨⟨(R u65 Z849 65),(R (R Z7694 u28 28) u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),(R u126 Z3303 126),(R Z6004 u68 68)⟩,⟨Z1119,(R Z2345 u110 110),Z3645,Z6332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6432,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1161 71),(R (R Z2477 u47 47) u64 64),Z3756⟩,⟨⟨(R u65 Z431 65),(R Z6807 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1605 u91 91) u127 127),(R u20 Z2686 20),Z5225⟩,⟨⟨Z705,Z7490,Z705,Z705⟩,Z1837,(R u121 Z2963 121),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z7753 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u121 Z2119 121),Z3373,(R Z6092 u47 47)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6512,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1231 u84 84) u120 120),(R u57 Z2515 57),Z3830⟩,⟨⟨(R u76 Z578 76),(R (R Z6856 u68 68) u98 98),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1652,(R Z2740 u61 61),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z7543 u47 47) u98 98),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1897 u5 5),Z3104,(R (R Z5783 u56 56) u120 120)⟩,⟨⟨(R Z1046 u5 5),(R Z7810 u98 98),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u43 Z2243 43),Z3447,Z6188⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6596,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1470 u30 30) u61 61),Z2590,Z3875⟩,⟨⟨(R Z620 u5 5),(R Z6996 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1703 65),(R u126 Z2807 126),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z798,(R Z7595 u28 28),Z798,Z798⟩,(R u7 Z1981 7),(R u126 Z3199 126),(R Z5956 u68 68)⟩,⟨Z1076,(R u76 Z2287 76),Z3589,Z6276⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z6680 u47 47),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1553,Z2649,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z652,(R (R Z7254 u28 28) u47 47),Z652,Z652⟩,Z1818,(R u57 Z2946 57),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨Z859,(R Z7727 u47 47),Z859,Z859⟩,Z2030,Z3318,(R Z6016 u68 68)⟩,⟨Z1125,(R u62 Z2358 62),Z3689,Z6356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6384,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1132 7),Z2431,Z3708⟩,⟨⟨(R u1 Z389 1),(R Z6708 u47 47),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u63 (R u27 Z1560 27) 63),Z2661,Z5013⟩,⟨⟨Z679,(R (R Z7359 u28 28) u47 47),Z679,Z679⟩,Z1823,(R u121 Z2952 121),Z5562⟩,⟨⟨Z909,(R Z7737 u28 28),Z909,Z909⟩,(R u102 Z2058 102),Z3325,Z6040⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6460,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1171 71),Z2497,Z3776⟩,⟨⟨Z473,(R (R Z6829 u28 28) u68 68),Z473,Z473⟩,Z1633,(R (R Z2714 u84 84) u120 120),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z7514 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1865 u98 98),(R u126 (R u121 Z2992 121) 126),Z5691⟩,⟨⟨(R u20 Z974 20),(R Z7762 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2157,Z3384,Z6128⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z6544 u28 28),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u121 Z1279 121),(R u121 Z2541 121),Z3854⟩,⟨⟨(R u76 Z591 76),(R Z6867 u68 68),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1657,Z2766,(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z7578 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u102 Z1905 102),Z3119,(R (R Z5829 u56 56) u120 120)⟩,⟨⟨Z1053,(R Z7831 u47 47),Z1053,Z1053⟩,(R u43 Z2250 43),Z3475,(R Z6224 u47 47)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6628 u98 98),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1495,Z2613,Z3881⟩,⟨⟨Z629,(R Z7079 u47 47),Z629,Z629⟩,(R Z1734 u38 38),(R u63 Z2836 63),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨Z811,(R Z7630 u47 47),Z811,Z811⟩,(R u7 Z1996 7),(R u126 (R Z3210 u110 110) 126),(R Z5976 u68 68)⟩,⟨(R Z1098 u30 30),(R (R Z2318 u47 47) u61 61),Z3615,Z6304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6408,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1141 7),(R Z2451 u127 127),Z3718⟩,⟨⟨(R u65 Z418 65),(R (R Z6761 u47 47) u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u63 (R u27 Z1572 27) 63),Z2669,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z692,Z7418,Z692,Z692⟩,Z1828,(R u121 Z2956 121),(R (R Z5578 u56 56) u120 120)⟩,⟨⟨(R Z915 u90 90),(R (R Z7741 u28 28) u98 98),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z2081 u120 120),Z3341,Z6056⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6476,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,(R Z2502 u110 110),Z3787⟩,⟨⟨Z484,(R (R Z6839 u28 28) u68 68),Z484,Z484⟩,Z1639,Z2719,Z5308⟩,⟨⟨(R u71 Z739 71),(R (R Z7523 u28 28) u98 98),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1870 u68 68) u98 98),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u20 Z982 20),(R Z7768 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2186 u98 98),Z3390,Z6152⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6562 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u27 Z1358 27),(R u121 Z2551 121),Z3861⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z6880 u68 68),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,(R u1 Z1666 1),Z2771,(R (R Z5378 u26 26) u90 90)⟩,⟨⟨(R u76 Z785 76),(R Z7588 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u102 Z1966 102),(R u126 (R u121 Z3155 121) 126),(R (R Z5844 u56 56) u120 120)⟩,⟨Z1064,Z2280,Z3524,Z6244⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6644 u47 47),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1530 126),Z2632,Z3885⟩,⟨⟨Z641,(R Z7164 u47 47),Z641,Z641⟩,(R u43 Z1773 43),(R (R Z2872 u120 120) u127 127),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7690 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5992 u28 28) u68 68)⟩,⟨Z1113,Z2339,Z3633,(R Z6320 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6416,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),Z2467,Z3737⟩,⟨⟨(R u65 Z427 65),(R (R Z6796 u28 28) u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1602 u91 91) u127 127),Z2680,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z702 u110 110),(R Z7451 u28 28),(R Z702 u110 110),(R Z702 u110 110)⟩,Z1833,(R u121 Z2960 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨Z956,(R Z7750 u28 28),Z956,Z956⟩,(R u57 (R u43 Z2095 43) 57),Z3355,Z6080⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6500,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1222,Z2507,Z3805⟩,⟨⟨(R u76 Z573 76),(R (R Z6844 u28 28) u68 68),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1646,Z2732,(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z7528 u28 28) u47 47),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1893 u5 5) u38 38),(R (R (R Z3094 u28 28) u59 59) u64 64),Z5772⟩,⟨⟨Z1023,(R Z7801 u98 98),Z1023,Z1023⟩,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3443,Z6176⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6584,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,Z2581,Z3868⟩,⟨⟨Z606,(R Z6968 u47 47),Z606,Z606⟩,(R u65 Z1698 65),(R u62 Z2790 62),(R (R Z5393 u26 26) u90 90)⟩,⟨⟨(R u76 Z795 76),(R Z7592 u28 28),(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5866 u56 56) u120 120)⟩,⟨(R Z1073 u69 69),(R u76 Z2284 76),Z3574,(R Z6264 u98 98)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6660,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1542 126),Z2645,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z649 u69 69),(R Z7238 u28 28),(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1815 u67 67) u107 107),(R (R Z2876 u120 120) u127 127),Z5515⟩,⟨⟨(R u65 Z851 65),(R Z7695 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2021 71),(R u126 Z3306 126),(R Z6008 u68 68)⟩,⟨Z1121,(R Z2346 u110 110),Z3651,(R Z6340 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6440 u47 47),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1163 71),Z2485,Z3760⟩,⟨⟨Z440,(R (R Z6808 u28 28) u68 68),Z440,Z440⟩,Z1606,Z2694,Z5227⟩,⟨⟨(R u7 Z707 7),(R Z7491 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1849,(R u121 Z2964 121),Z5670⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7754 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R Z2131 u107 107),Z3375,Z6100⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6516,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R Z1233 u84 84) u120 120),(R u57 Z2516 57),Z3833⟩,⟨⟨(R u76 Z579 76),(R (R Z6858 u68 68) u98 98),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1653,(R Z2741 u61 61),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z754,(R Z7549 u47 47),Z754,Z754⟩,(R u102 Z1899 102),Z3114,(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R Z1047 u5 5),(R (R Z7812 u47 47) u98 98),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u43 Z2244 43),Z3469,Z6192⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6600,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1471 u30 30) u61 61),(R Z2607 u98 98),Z3876⟩,⟨⟨(R Z621 u5 5),(R Z6997 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1704 65),(R u126 (R u102 Z2815 102) 126),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z799,(R Z7596 u28 28),Z799,Z799⟩,(R u7 Z1984 7),(R u126 Z3201 126),(R Z5960 u68 68)⟩,⟨Z1077,(R u76 Z2288 76),Z3591,(R Z6284 u47 47)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6684,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u27 Z1554 27),Z2651,Z4966⟩,⟨⟨Z653,(R Z7256 u28 28),Z653,Z653⟩,Z1819,(R u57 Z2947 57),Z5524⟩,⟨⟨Z864,Z7729,Z864,Z864⟩,(R Z2052 u38 38),Z3319,(R (R Z6020 u47 47) u68 68)⟩,⟨Z1126,(R u62 Z2360 62),Z3690,Z6360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21823 ok21823)
