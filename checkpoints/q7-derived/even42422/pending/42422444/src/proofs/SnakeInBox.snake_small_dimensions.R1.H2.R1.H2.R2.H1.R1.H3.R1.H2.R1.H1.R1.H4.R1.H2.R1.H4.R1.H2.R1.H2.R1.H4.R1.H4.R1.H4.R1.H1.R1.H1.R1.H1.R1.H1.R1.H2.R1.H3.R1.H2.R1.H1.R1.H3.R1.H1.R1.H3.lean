import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 855768595756826650) (lf 57349)) (node (lf 55528894341157) (lf 8486511165991677591580) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 1035927976699150390) (lf 5973286921) (lf 5973286921)) (node (lf 15906676909) (lf 792724802137096230) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605864921497911300) (lf 112159514787892) (lf 8781505954281794551846) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 112156226453544) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 1008911876090413120) (lf 16040714439) (lf 16040714439)) (node (lf 1153058409375531192) (lf 7305541231908302716936) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570207763) (lf 1117004867103031372) (lf 8781541996272953114686) (lf 5570207763)) (node (lf 136902151184567) (lf 7527172396562072010796) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 13691076684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 882806691161735176) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 1116978477548240924) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 109957203165236) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 1130522262853320712) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260747) (lf 8560081960708442816524) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 8560036937906308562980) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1008900880973791272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874296258696) (lf 136351656640566) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 860209) (lf 138002265882666) (lf 860209) (lf 860209))) (node (node (lf 80999653353768227677749252) (lf 918834384642424843) (lf 1071965570347876394) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 737320) (lf 3288703017) (lf 3288703017)) (node (lf 14161584277) (lf 136352327729216) (lf 14161584277) (lf 14161584277)) (node (lf 140754267504828) (lf 7010438362724686807048) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1220755) (lf 9329000538) (lf 8781650087062056714310) (lf 1220755)) (node (lf 1126004373065261210) (lf 1008900880974135340) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510338137) (lf 1035951066443415642) (lf 6510338137) (lf 6510338137)) (node (lf 3457321) (lf 7969885227341442498568) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 85767947190300) (lf 2080595991) (lf 2080595991)) (node (lf 11953832472922519257092) (lf 7114244148) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 972854493581082636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 891813891221798932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 9060401192) (lf 972878685588357156) (lf 872488965)) (node (lf 57727112224777) (lf 426024) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 112162668904506) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 138002266783818) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 918836587893719098) (lf 7969876242132420296752) (lf 647185)) (node (lf 3959873587) (lf 837764092583641132) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 8486511190180933402696) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 10134659209) (lf 125351439925259) (lf 10134659209) (lf 10134659209)) (node (lf 96111964126363120197550110) (lf 1026915280154820652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1117015860944126048) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 666609713483513868) (lf 3522869) (lf 3522869))) (node (node (lf 1302685) (lf 102265050841116) (lf 1302685) (lf 1302685)) (node (lf 8412634141899923931268) (lf 136347495776308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047028777) (lf 137998775959574) (lf 7047028777) (lf 7047028777)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 837764098019508268) (lf 7969786164642314584102) (lf 11074183301)) (node (lf 59926403964965) (lf 918839882200645672) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756131000460) (lf 12483117114) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712130743) (lf 1130525565549002822) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 12886040640) (lf 999907981276201030) (lf 1187857)) (node (lf 65425170161687) (lf 8412535047308448284716) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885001) (lf 1026932871938129996) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 8781397851398063046664) (lf 3260687) (lf 3260687))) (node (node (lf 14564139145) (lf 16643981319) (lf 14564139145) (lf 14564139145)) (node (lf 175926223028272) (lf 864793387331960884) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070778040516) (lf 138001460928574) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522881) (lf 6493947545257412608012) (lf 3522881) (lf 3522881))) (node (node (lf 2885984291) (lf 918820091930968092) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7527172402059630149686) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1130512368456482842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 8560181045397803286550) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548869) (lf 100064618266635) (lf 1044936278955327514) (lf 548869)) (node (lf 125905692565667) (lf 1026906484061798428) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 100062672404534) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 1130507971215212582) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 125353654517812) (lf 8781541983078813581350) (lf 900799099506311300)) (node (lf 3288719403) (lf 112157300195368) (lf 3288719403) (lf 3288719403)) (node (lf 630857) (lf 1026926274868363328) (lf 630857) (lf 630857)) (node (lf 1007675) (lf 6124985639985762959368) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 123154631229526) (lf 8781623061066245931070) (lf 12013707411)) (node (lf 1531963) (lf 8412616112101741101100) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520526) (lf 737366) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440925) (lf 999900281473581064) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 7379472334386467536924) (lf 51129237020685) (lf 51129237020685)) (node (lf 13356277955) (lf 13422362676) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 666609718516678668) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 972878683977744396) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 10469212171) (lf 972867685371428900) (lf 1138823)) (node (lf 126455045701766) (lf 1116987273641295912) (lf 126455045701766) (lf 126455045701766)) (node (lf 50032947060803) (lf 105565599039546) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 138004682096682) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 1008906381149601846) (lf 891813893100847152) (lf 95118293082253)) (node (lf 4362477585) (lf 1117015860944044072) (lf 4362477585) (lf 4362477585)) (node (lf 118761350267028) (lf 8412634141893413404744) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303889002688) (lf 7969669054559328321544) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10537312389) (lf 737291) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 1116987273641639980) (lf 12685107373) (lf 12685107373)) (node (lf 17248821471) (lf 125351439925338) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 7969903241739952013320) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 10469408796) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 125351037190196) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 1130488178797658132) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 7305793440084505690132) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 125353654517800) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 100061329932328) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 42336231399437) (lf 1008908577555562554) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 138003608961118) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 102263910383674) (lf 8560289146082511536176) (lf 647215)) (node (lf 12550824099) (lf 94563771777068) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346977352) (lf 1026930673317609544) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 1777815) (lf 15301927012) (lf 1777815) (lf 1777815)) (node (lf 106115691405495) (lf 1116987273641803820) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139264549) (lf 9150621013826612281444) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 7231790286609372577804) (lf 3391803) (lf 3391803))) (node (node (lf 1843359) (lf 864776896402423836) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 837769592020877366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 1130511268676403222) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 828759098526138390) (lf 3457387) (lf 3457387)))) (node (node (node (lf 73735) (lf 1008900883859898412) (lf 882806693175001126) (lf 73735)) (node (lf 11068532859376786292748) (lf 1026926274868150312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 778319) (lf 900825484630753344) (lf 778319) (lf 778319)) (node (lf 1693419988264583272) (lf 1130534361910591562) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 1026930675263766600) (lf 1044946176573243466) (lf 3288473609)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 13690945612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 891787497708011528) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 774704900767809564) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1116994970222805044) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062977070777794724) (lf 1130485978969063432) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227973) (lf 8191093036038052151308) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 918820093004709916) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 900819988146356278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1130534358689366042) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 738675004102967322) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 8781505947684724785178) (lf 155659)) (node (lf 1026915284114751620) (lf 10469851164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 1008906379203444790) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040902862) (lf 1130525563401519142) (lf 16040902862) (lf 16040902862))) (node (node (lf 352267) (lf 136348770959412) (lf 8781650069469870669862) (lf 352267)) (node (lf 3154468903) (lf 125351037157416) (lf 3154468903) (lf 3154468903)) (node (lf 12396644405983100600336) (lf 1008911876761583680) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 893021) (lf 7305577260705321746440) (lf 893021) (lf 893021))) (node (node (lf 14161207443) (lf 9329000534) (lf 8560199085085080240196) (lf 14161207443)) (node (lf 32439015923739) (lf 918828887755554860) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212558) (lf 15033172054) (lf 15034212558) (lf 15034212558)) (node (lf 3260709) (lf 7453340364479616499720) (lf 3260709) (lf 3260709))) (node (node (lf 10537361557) (lf 8412490002516081475612) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 1026932871938015284) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 1130488178260787212) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 7969885229540465754124) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 9328558120) (lf 7231916400593078714404) (lf 1204363)) (node (lf 26940786663461) (lf 105557411659816) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8486403096093294919738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1130512369932877872) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 1035927979182309430) (lf 1044936280431722544) (lf 112711552835717)) (node (lf 12886352044) (lf 1117018059967332392) (lf 12886352044) (lf 12886352044)) (node (lf 52232775720983) (lf 112163608428616) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 693629112224530440) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 123154362876000) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 1116987273641672748) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 15435874394) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8560262102494514708488) (lf 3440941) (lf 3440941))) (node (node (lf 1564831) (lf 8264961085922410414108) (lf 1564831) (lf 1564831)) (node (lf 125907840344261) (lf 123152416636980) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 1130507970007253012) (lf 8121032805) (lf 8121032805)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 136348770959400) (lf 855775192826593318) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 100062672109608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939107644646129676) (lf 8412724206189379584058) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958517) (lf 1130512370872401982) (lf 958517) (lf 958517))) (node (node (lf 1302673) (lf 900825487650652224) (lf 999903583229689918) (lf 1302673)) (node (lf 1387172460461703188) (lf 94565113954348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 13422641224) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 6494001586253917896712) (lf 3326217) (lf 3326217))) (node (node (lf 1220745) (lf 1117019160754192486) (lf 1220745) (lf 1220745)) (node (lf 105565935583414) (lf 864791188308672564) (lf 105565935583414) (lf 105565935583414)) (node (lf 107598678076773038304280612) (lf 136354743648356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277119) (lf 8191020978444014092300) (lf 3277119) (lf 3277119))) (node (node (lf 12953297041) (lf 105563585773596) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821735768159698950) (lf 8486340043499488362550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093896) (lf 1130534358420930582) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408241) (lf 891813891356016662) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 999900283486847014) (lf 1122439)) (node (lf 97318390243469) (lf 918844280247222312) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 900825485704495168) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 1130534363923857512) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187981) (lf 1117002668079775816) (lf 1044957171689521246) (lf 1187981)) (node (lf 135802505322663) (lf 102266124582956) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 9150593979034708475980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162391) (lf 7010555456314998652936) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 864776894657396764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 105558888153140) (lf 17248559295) (lf 17248559295)) (node (lf 57731273252903) (lf 1130494775062216712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 7305658327697637818380) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 85769021210652) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 8265060179407863906358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742765) (lf 101166076616740) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 828753601236353050) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 900805696709787676) (lf 6494001601647080685604) (lf 548883)) (node (lf 56628540153895) (lf 837764092583575592) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044953874296258756) (lf 9150611981338590085174) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449944113) (lf 16845832234) (lf 7449944113) (lf 7449944113))) (node (node (lf 1663115) (lf 864791193073483830) (lf 1044931877552914474) (lf 1663115)) (node (lf 7449468967) (lf 123151745499176) (lf 7449468967) (lf 7449468967)) (node (lf 12470404365078690807826) (lf 125357211287616) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056381) (lf 6124994647185017716744) (lf 2056381) (lf 2056381))) (node (node (lf 1220629) (lf 1138774) (lf 8191327255104513048646) (lf 1220629)) (node (lf 105016045559963) (lf 918828889097732140) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160269275294) (lf 15435874390) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 7305793433487435923464) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 864776894657495068) (lf 10537312397) (lf 10537312397)) (node (lf 15235375299) (lf 13690830900) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 1130507969470382092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277145) (lf 8191093040436098662420) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 8191147092427720228900) (lf 1597587)) (node (lf 57727649128487) (lf 6040223784) (lf 57727649128487) (lf 57727649128487)) (node (lf 927853687049044106) (lf 8265060181606887161914) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 1130531061630828592) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 12214919222) (lf 7969849220534656024624) (lf 7527046280383705464964)) (node (lf 1466419) (lf 15435874344) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 1008916274136957000) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 8559982879317617229832) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 15033491552) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244511) (lf 1008900881645305900) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 8486529217773582450784) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413))) (node (node (lf 14966579355) (lf 7379535384781250838556) (lf 14966579355) (lf 14966579355)) (node (lf 15369609413) (lf 125351439925300) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 1130534358286712852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 6125057705276382412822) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 94561490010123) (lf 1044926379994726438) (lf 13221568645)) (node (lf 1417261) (lf 102260621656104) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 9150611983537613340730) (lf 129756131049668) (lf 129756131049668)) (node (lf 7986798679) (lf 1130534361105285182) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 1035933476472012864) (lf 999906881764573252) (lf 1302663)) (node (lf 34638307680295) (lf 7527091331768779194412) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 1026932871938097228) (lf 2040025) (lf 2040025)) (node (lf 3326221) (lf 7453232278088559411208) (lf 3326221) (lf 3326221))) (node (node (lf 14564139157) (lf 136348770959466) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 100061598367796) (lf 1581121) (lf 1581121)) (node (lf 128108474425509) (lf 137999045009434) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 675616912738271244) (lf 3408193) (lf 3408193))) (node (node (lf 1843393) (lf 8486403079600620503068) (lf 1843393) (lf 1843393)) (node (lf 8486430125394151096454) (lf 7527136373262611120182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930565173323) (lf 1130500273828397082) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539313) (lf 7305766419586253045782) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 100064886702132) (lf 7453340380972290916390) (lf 1122313)) (node (lf 103915460010125) (lf 1035937872303685672) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 8265060184905422045248) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410315186392) (lf 630578717441228808) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1450129) (lf 1026932874287022156) (lf 7969876249829001691198) (lf 1450129)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 125358016593996) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 8191147077034557440008) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 1008892084880736284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248559289) (lf 1116998268757737524) (lf 17248559289) (lf 17248559289)) (node (lf 61029808136231) (lf 1130507969201946632) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 999876089398771724) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 85769021243420) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028805) (lf 112162400469046) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1130514568150859812) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 8191102050933888303130) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 7010555466210603302938) (lf 90117)) (node (lf 55528894275589) (lf 1008892085552283676) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047028745) (lf 12214517814) (lf 7047028745) (lf 7047028745)) (node (lf 15906480301) (lf 1130500274633703462) (lf 15906480301) (lf 15906480301))) (node (node (lf 9740205152082650513412) (lf 9060401204) (lf 7453376409769309945894) (lf 9740205152082650513412)) (node (lf 1062952877965025420) (lf 1008918473160097832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 1026926274868330560) (lf 16040845519) (lf 16040845519)) (node (lf 2056315) (lf 7969624018563054534664) (lf 2056315) (lf 2056315))) (node (node (lf 1812127763) (lf 13690830859) (lf 7969903271426765963326) (lf 1812127763)) (node (lf 16711622839) (lf 900814489246040108) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034719) (lf 136353133035596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 891813890416492552) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 1008916274136809524) (lf 5570601027) (lf 5570601027)) (node (lf 128108608643239) (lf 1130525561388253192) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293515) (lf 882806691430170636) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204357) (lf 1035913685262712860) (lf 792723697592254500) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1026915279751708712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296242312) (lf 7379562422871689527354) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1657385143260479536) (lf 138003205521450) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 81000833945388945089052676) (lf 918834388870463542) (lf 1044957166320730154) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 1026943867054456872) (lf 4362477613) (lf 4362477613)) (node (lf 14564237461) (lf 918844280918343752) (lf 14564237461) (lf 14564237461)) (node (lf 17249018081) (lf 7231799291609604079624) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 136348502523994) (lf 8560289160376162697290) (lf 10537312403)) (node (lf 1126003273486450842) (lf 1026915279752052780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321753) (lf 123152416637018) (lf 6510321753) (lf 6510321753)) (node (lf 3522857) (lf 8191246156226359771144) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 1008892084880834588) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 136347495612468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1130525561656688652) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 1044936278552674324) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 9328836648) (lf 999900283352629284) (lf 1409359877)) (node (lf 57727649128457) (lf 837769590141796392) (lf 57727649128457) (lf 57727649128457)) (node (lf 5167996997) (lf 102260621885498) (lf 5167996997) (lf 5167996997)) (node (lf 2056371) (lf 118759604789336) (lf 2056371) (lf 2056371))) (node (node (lf 253959) (lf 102263641784378) (lf 7969885249331675054128) (lf 253959)) (node (lf 12550856883) (lf 864785690750517292) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 1008916274808094792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 828752500516749320) (lf 3482023) (lf 3482023))) (node (node (lf 14563860629) (lf 125353654567012) (lf 14563860629) (lf 14563860629)) (node (lf 11732417495893935505438) (lf 9150611975841031946284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 15033253984) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031))) (node (node (lf 12953313437) (lf 7379562406379015110684) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 868404) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 1130500273559961622) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359083) (lf 7010510428015306260502) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221666949) (lf 900814492802809900) (lf 8191147093527231856678) (lf 13221666949)) (node (lf 26941055082509) (lf 105558888153128) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 136351925076026) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 918844284475113544) (lf 1044943977549987910) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 1035940071327088716) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293455) (lf 792708304429465608) (lf 3293455) (lf 3293455))) (node (node (lf 972878684649324680) (lf 16644104312) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 21475369008) (lf 102260621656116) (lf 21475369008) (lf 21475369008)) (node (lf 1062977070778040484) (lf 138002266234954) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 6493992581253686394892) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 8265060165114212745244) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 900819986804178998) (lf 4899528773) (lf 4899528773)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 8781541974282720559126) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 9060401163) (lf 7969849208440028119066) (lf 155655)) (node (lf 125905692565637) (lf 9150611967044938924060) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906183) (lf 12214550582) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958118) (lf 1130512369261789222) (lf 1958118) (lf 1958118))) (node (node (lf 1138699) (lf 126452897726516) (lf 8781559997477323096102) (lf 1138699)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 794701) (lf 105560230543424) (lf 794701) (lf 794701)) (node (lf 2056379) (lf 6493920521460625080328) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 125353386082390) (lf 8560289153779092930622) (lf 14161191059)) (node (lf 34638576115755) (lf 8486403088396713525292) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756454942) (lf 1026943867054456918) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 1044936277747367944) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 7527046286976412385308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 112155958018100) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 666609718919331852) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 1044936278015803404) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 10470121500) (lf 1044925280483098660) (lf 1204359)) (node (lf 1035927981061849222) (lf 11543085096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 7527172404258653405242) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 101166881923120) (lf 1007715) (lf 1007715))) (node (node (lf 112711552868493) (lf 1008906381418037302) (lf 909828291610361904) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 15033172008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14094467220) (lf 8486421118188385828936) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 8191029983444245594120) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1138778) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 11543429164) (lf 12685107357) (lf 12685107357)) (node (lf 17248821465) (lf 1117018059967332442) (lf 17248821465) (lf 17248821465)) (node (lf 3260715) (lf 8191264170624869285896) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 7084369465202851627036) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 136347495645236) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 1130494775867523092) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 7969885233938512265236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 8191246171619522560036) (lf 2483134469)) (node (lf 58827831877675) (lf 1008906378532012072) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241755205) (lf 1026922976333479994) (lf 6241755205) (lf 6241755205)) (node (lf 1126035161941164210) (lf 138004280049768) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 882809992917844030) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 94564040212524) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 9150611991234194735176) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227913) (lf 8191093033839028895752) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 15301640203) (lf 12416376969) (lf 12416376969)) (node (lf 106115691372703) (lf 11543593004) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520101) (lf 126459138850916) (lf 59930162520101) (lf 59930162520101)) (node (lf 3473723) (lf 7305577262904345001996) (lf 3473723) (lf 3473723))) (node (node (lf 1286289) (lf 8265006121918684200988) (lf 1286289) (lf 1286289)) (node (lf 98531217785703672605851654) (lf 837769592289312822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1130512368188047382) (lf 136904835899593) (lf 136904835899593)) (node (lf 3285391) (lf 7010555464011580047382) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 1026915282369413164) (lf 891813892429758502) (lf 188423)) (node (lf 11068532857727317475340) (lf 105560230330408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 909391) (lf 8265042170506912530496) (lf 909391) (lf 909391)) (node (lf 1693419988264583256) (lf 1130525566756962392) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 139273) (lf 1035937874518523976) (lf 999917876880851032) (lf 139273)) (node (lf 105015777091735) (lf 7527109346167288709164) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 8412724216084984234060) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 972852292208640008) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 85765396955164) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575609) (lf 12482723892) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 1130488177992351752) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 8560027917512914272268) (lf 3293509) (lf 3293509))) (node (node (lf 12013838499) (lf 112160655638556) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 109963377180726) (lf 5973286983) (lf 5973286983)) (node (lf 893035) (lf 137999715483684) (lf 893035) (lf 893035)) (node (lf 3449251) (lf 6493992588950267789338) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 85771235524636) (lf 7969885237237047148570) (lf 286731)) (node (lf 125355399856260) (lf 136349911810076) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502109321) (lf 123157516910646) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040902862) (lf 1071947978631921702) (lf 16040902862) (lf 16040902862))) (node (node (lf 614411) (lf 425995) (lf 101166881308714) (lf 614411)) (node (lf 4228243499) (lf 126450683002920) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 1711434936395595868) (lf 7969660047360073564168) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013756563) (lf 704519) (lf 8560262135479863541828) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 918828888023990316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160269275294) (lf 1035953265466703958) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 7969849198544423469064) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 774704904928591900) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 1035940071326974004) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 1130493675819008012) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277139) (lf 8191029990041315360788) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 100064886702120) (lf 7305703376888051138596) (lf 1335435)) (node (lf 22542605918217) (lf 109955995041832) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 109963645616186) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1130514568956166192) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 100062672109579) (lf 1071957878195994672) (lf 112711552966797)) (node (lf 11879678096) (lf 15301640232) (lf 11879678096) (lf 11879678096)) (node (lf 48934106488855) (lf 1026930672914841672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 7010456377123196321800) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238822162438) (lf 123154631311456) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 11543461932) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 136347495776346) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 8781623031379431981064) (lf 3457325) (lf 3457325))) (node (node (lf 1826975) (lf 8412535038512355262492) (lf 1826975) (lf 1826975)) (node (lf 15369576645) (lf 1117015860944044084) (lf 15369576645) (lf 15369576645)) (node (lf 7047258185) (lf 1130512368053829652) (lf 7047258185) (lf 7047258185)) (node (lf 3375461) (lf 693636808805924886) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 1105960) (lf 891803990382428198) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1008908578226700346) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 105562176667712) (lf 891820490707484740) (lf 1695889)) (node (lf 11363716796102272647188) (lf 1116987273641361452) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843417) (lf 136352864600136) (lf 1843417) (lf 1843417)) (node (lf 3178765) (lf 828753600028393480) (lf 3178765) (lf 3178765))) (node (node (lf 1515669) (lf 15436144742) (lf 1515669) (lf 1515669)) (node (lf 105565935583390) (lf 900819985864507444) (lf 105565935583390) (lf 105565935583390)) (node (lf 107598678058756990325784612) (lf 15435907174) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309887) (lf 8559955859918876213260) (lf 3309887) (lf 3309887))) (node (node (lf 15101075613) (lf 7527172387765978988572) (lf 15101075613) (lf 15101075613)) (node (lf 127007083520195) (lf 837769593363054646) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080077512) (lf 1130493676758532122) (lf 136355080077512) (lf 136355080077512)) (node (lf 3441009) (lf 972878684648833046) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1044936279760633894) (lf 1237127)) (node (lf 130304007577765) (lf 109956934729768) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 109964048269376) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 5460866824533992112136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 13422878792) (lf 1071978769453793374) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 864785692227010604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 123158993305676) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 7231916385199915925512) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 918820090991149084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559225) (lf 105559156588596) (lf 12953559225) (lf 12953559225)) (node (lf 61029808365639) (lf 137997836435464) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 855760899175432204) (lf 3227975) (lf 3227975))) (node (node (lf 1017911383462019235) (lf 10469687324) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 48933166964745) (lf 8412634131997808754742) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 1130507971080994852) (lf 893029) (lf 893029)) (node (lf 3187075) (lf 7010510430214329516058) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 828753601907441700) (lf 548899)) (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972888033719779464) (lf 125356540198966) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 909361) (lf 138001460477994) (lf 909361) (lf 909361))) (node (node (lf 1155085) (lf 864791188308672523) (lf 127555697705002) (lf 1155085)) (node (lf 7449600047) (lf 125351037190184) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 1035933474525855808) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 675614713715015688) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465171) (lf 123154631229530) (lf 8560262136579375169606) (lf 29139004465171)) (node (lf 105015911276699) (lf 9150503889449974857772) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966964382) (lf 868438) (lf 14966964382) (lf 14966964382)) (node (lf 3309863) (lf 7969876220142187741192) (lf 3309863) (lf 3309863))) (node (node (lf 12684861581) (lf 900805692213329948) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 6040502324) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1130511268005314572) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293529) (lf 6494001592850987663380) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 8560081973902582349860) (lf 1597603)) (node (lf 57727112241161) (lf 123151745187880) (lf 57727112241161) (lf 57727112241161)) (node (lf 113263389532298) (lf 8412634134196832010298) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 1130534360165761072) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 12214255627) (lf 8191210149419573297200) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 868392) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 109958277054536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8781343808202534502408) (lf 3326211) (lf 3326211))) (node (node (lf 12282224791) (lf 15033171979) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 9150593961442522431532) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 1026943867457142880) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 5682263784414951669772) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 7527109337371195686940) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 1117018059967332404) (lf 13758931077) (lf 13758931077)) (node (lf 57731139051561) (lf 1130488178931875862) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 738672805079711766) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 94567328546860) (lf 1071947978161602598) (lf 10000375941)) (node (lf 26941055131685) (lf 1008908577555300392) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 125356808634426) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798647) (lf 1130512371275055172) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 1044942878038360132) (lf 1695879)) (node (lf 34638307680279) (lf 819749695953223724) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 112157300277324) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383))) (node (node (lf 1515657) (lf 1106026) (lf 1515657) (lf 1515657)) (node (lf 175926223028272) (lf 1008906378532012084) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132933) (lf 137999850315814) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 6051225687487578062860) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880251736208) (lf 900805694495195164) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 59930564976683) (lf 138001058578458) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 7969849206241004863510) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40134926016521) (lf 102263909990452) (lf 7969849215037097885734) (lf 40134926016521)) (node (lf 130303739076749) (lf 1117002666804314152) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8412634137495366893632) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315186360) (lf 6493884492663606050824) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 7969885257028256448574) (lf 1204243)) (node (lf 9076653869361651826838) (lf 864785693569187884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 1035940071595622476) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 8560081958509419560968) (lf 3326231) (lf 3326231))) (node (node (lf 711654513434574986) (lf 1026906483658653724) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602264933595545776) (lf 12885426228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 65427854647335) (lf 891787500862357512) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 1044912086343565324) (lf 3162443) (lf 3162443))) (node (node (lf 55528357437477) (lf 1116978477548650524) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899512329) (lf 100061598629942) (lf 4899512329) (lf 4899512329)) (node (lf 7315693613) (lf 1130525563267301412) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 8560036932408750424090) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 891813891624452122) (lf 155653)) (node (lf 88253503491431971867082756) (lf 9150593952646429409308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 1008906378532306998) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 101166210834470) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152083120300038) (lf 125353386082356) (lf 7969885243834116915238) (lf 9740205152083120300038)) (node (lf 1062952877763625100) (lf 1026932871938015272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770998051014) (lf 12885606464) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007723) (lf 5534689829625983565832) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 9060434006) (lf 8560199081786545356862) (lf 10134659219)) (node (lf 16711688377) (lf 900814489514475564) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 125351037190230) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 909828288926007304) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 774704901304713244) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1035937872303685684) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 1130531058946473992) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342667) (lf 891813890684928012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335429) (lf 85771235967004) (lf 855774093314965540) (lf 1335429)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 864793389076840506) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 138003608223786) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 100064618528822) (lf 855785096081817648) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 1035951066443415592) (lf 35737416572945) (lf 35737416572945)) (node (lf 14497235140) (lf 918844281186779208) (lf 14497235140) (lf 14497235140)) (node (lf 17249018049) (lf 7305586267904576503816) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286293) (lf 136348770959450) (lf 8560289168072744091736) (lf 1286293)) (node (lf 1126004372998078618) (lf 1035922479141011500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348696) (lf 1117015860944044122) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162411) (lf 8560181037701221892104) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1026906483658752028) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 704564) (lf 13490495683) (lf 13490495683)) (node (lf 7047274597) (lf 1130534357749841932) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 7969849205141493235732) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 123154362794024) (lf 1044936279626416164) (lf 2483101701)) (node (lf 10920940892388331929636) (lf 900819985864507432) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6241755211) (lf 1008908577555529786) (lf 6241755211) (lf 6241755211)) (node (lf 1859795) (lf 118759604838488) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 102263910252602) (lf 8560181059691454447664) (lf 385055)) (node (lf 12282388643) (lf 900814488306352172) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 9150593976835685220424) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 7305649318299359805448) (lf 3383707) (lf 3383707))) (node (node (lf 1237129) (lf 1117018060974129252) (lf 1237129) (lf 1237129)) (node (lf 11732417495893667069982) (lf 125355869110316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 136354475212896) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 828743704692031500) (lf 3408183) (lf 3408183))) (node (node (lf 15100797085) (lf 7527136358968959959068) (lf 15100797085) (lf 15100797085)) (node (lf 56630687899719) (lf 16643981364) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 138001058545686) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 7305658333195195957270) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 918828891312324652) (lf 8560081975002093977638) (lf 13221798021)) (node (lf 59926672416805) (lf 105559156588584) (lf 59926672416805) (lf 59926672416805)) (node (lf 647243) (lf 7527172407557188288576) (lf 647243) (lf 647243)) (node (lf 2039929) (lf 1130525565817438282) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 109960223178824) (lf 1071965575314260038) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 819749697295401004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 112157300310092) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 101164196904968) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1008908577555300404) (lf 106115691421873) (lf 106115691421873)) (node (lf 1044961022799544484) (lf 1130480481410842632) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 7010501415318493364236) (lf 3178821) (lf 3178821))) (node (node (lf 3422904355) (lf 8412634117704157593628) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 1130522264061280282) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 8560262110191096102934) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286727) (lf 136348770959367) (lf 8191210137324945391642) (lf 286727)) (node (lf 94569074278532) (lf 125354795368476) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 8412724203990356328502) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040902862) (lf 1130514568285077542) (lf 16040902862) (lf 16040902862))) (node (node (lf 106507) (lf 126453166161972) (lf 8191327237512327004198) (lf 106507)) (node (lf 4228259887) (lf 13690830888) (lf 4228259887) (lf 4228259887)) (node (lf 6510190609) (lf 12885639232) (lf 6510190609) (lf 6510190609)) (node (lf 1007725) (lf 828743704423596040) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 125353654517846) (lf 8781695118660283990078) (lf 10403111059)) (node (lf 34638576115739) (lf 900814490588217388) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393488019486) (lf 1035951066443415638) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 1071957875511640072) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873654468620) (lf 774704903854850076) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14161584323) (lf 112156226453556) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1130484879725854732) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7969849200743446724620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335431) (lf 94567060045864) (lf 828759099465662500) (lf 1335431)) (node (lf 126456052375686) (lf 100059182432296) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979607107) (lf 900822186095870010) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007667) (lf 138001058758704) (lf 1007667) (lf 1007667))) (node (node (lf 95118293049477) (lf 1026920779659116598) (lf 972878686393663536) (lf 95118293049477)) (node (lf 106114751766673) (lf 1035953265466703912) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497120404) (lf 918844282260521032) (lf 14497120404) (lf 14497120404)) (node (lf 3187075) (lf 8781325793804024987656) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 1035951068658057312) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1008900880974168108) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 15301640282) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309867) (lf 8560199052099731406856) (lf 3309867) (lf 3309867))) (node (node (lf 1302683) (lf 7527091322972686172188) (lf 1302683) (lf 1302683)) (node (lf 15369543875) (lf 737332) (lf 15369543875) (lf 15369543875)) (node (lf 7047274569) (lf 137998641741844) (lf 7047274569) (lf 7047274569)) (node (lf 3342687) (lf 8191246162823429537812) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 126453166161960) (lf 8191327236412815376420) (lf 4630618117)) (node (lf 58827831894059) (lf 1026920777309929512) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167947789) (lf 102261695660090) (lf 5167947789) (lf 5167947789)) (node (lf 991349) (lf 138004682702958) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 12482723851) (lf 891817192172601406) (lf 1187979)) (node (lf 837769598262853778) (lf 1008900880973856812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248956297288) (lf 125357748158536) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260681) (lf 8560027915313891016712) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 15301959780) (lf 14563860617) (lf 14563860617)) (node (lf 105015911309471) (lf 136350985551916) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 1117018059967381604) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506491) (lf 7453151215494289850380) (lf 3506491) (lf 3506491))) (node (node (lf 1581213) (lf 8412580074508629049372) (lf 1581213) (lf 1581213)) (node (lf 98531217821732469624815622) (lf 8264979114614571089974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 1130514567211335702) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 8560081966206000955414) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 94565113888779) (lf 909828290939273254) (lf 319495)) (node (lf 11068532859376786243596) (lf 1116998268757737512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988130267224) (lf 1130534362850115672) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 401425) (lf 1035937874786959432) (lf 1044953873154637912) (lf 401425)) (node (lf 101717107859607) (lf 837764094731173932) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 8486511192379956658252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 999873890375516168) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 819740897712603164) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953575601) (lf 900825483422728244) (lf 12953575601) (lf 12953575601)) (node (lf 61029942616135) (lf 1130493675550572552) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342661) (lf 747674506776330252) (lf 3342661) (lf 3342661))) (node (node (lf 15235063971) (lf 85767947468828) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 918834385313693750) (lf 7047028807) (lf 7047028807)) (node (lf 7315742821) (lf 792723702625468452) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 8191093043734633545754) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 819740903416971292) (lf 8191327230915257237530) (lf 548875)) (node (lf 125355869642884) (lf 94561490010152) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595131529) (lf 8486529194683838267446) (lf 128106595131529) (lf 128106595131529)) (node (lf 909421) (lf 1130534359494672422) (lf 909421) (lf 909421))) (node (node (lf 1155211) (lf 1138740) (lf 855780690384781354) (lf 1155211)) (node (lf 7449468971) (lf 7114244136) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1026926275271098432) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 5682272789415183171592) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 1106006) (lf 8781695121958818873412) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 8265060173910305767468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15034212510) (lf 125351439925334) (lf 15034212510) (lf 15034212510)) (node (lf 3211559) (lf 8191210127429340741640) (lf 3211559) (lf 3211559))) (node (node (lf 12684861595) (lf 819740897712701468) (lf 12684861595) (lf 12684861595)) (node (lf 15235342531) (lf 112157300195380) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 137998104870924) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 6125057704176870785044) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 102263641554984) (lf 7453277329477995986980) (lf 1597579)) (node (lf 57727112241189) (lf 112155286732840) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 918836584336949306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 999895882152001584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6346382602072256233604) (lf 100064887128118) (lf 7305766433879904206896) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 126450951569448) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 109958277021768) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 7305604282303086018568) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 8412724198492798189612) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 868442) (lf 6778806339) (lf 6778806339)) (node (lf 3522861) (lf 8560289124092278980616) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 819740901202378780) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 15033172020) (lf 13490495621) (lf 13490495621)) (node (lf 7047258153) (lf 1130514567077117972) (lf 7047258153) (lf 7047258153)) (node (lf 3391845) (lf 7010456384819777716246) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 327691) (lf 909818389160345638) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 12214255656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 123157785346106) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 1130525565012131902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 105562445135936) (lf 909834889216999492) (lf 1302667)) (node (lf 1387172460461588500) (lf 11543150636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885001) (lf 112156226535500) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 7010510420318724866056) (lf 3195149) (lf 3195149))) (node (node (lf 12416360585) (lf 15435874315) (lf 12416360585) (lf 12416360585)) (node (lf 105565935550622) (lf 918834384642424884) (lf 105565935550622) (lf 105565935550622)) (node (lf 107598678076771388835266596) (lf 136354877866086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 900805693421453340) (lf 1581201) (lf 1581201)) (node (lf 127007486189767) (lf 102266795671606) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084363) (lf 1130494776270176282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457393) (lf 999900282413105174) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 11543863340) (lf 1071957877524906022) (lf 1368199)) (node (lf 103915728511117) (lf 1008916274136809512) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 918839882871832640) (lf 7449731143) (lf 7449731143)) (node (lf 141303956054201) (lf 5534653800828964536328) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187977) (lf 112159514902604) (lf 1071984267011932264) (lf 1187977)) (node (lf 9076653869361651925158) (lf 864785692495446060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1026932872340865100) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7305703361494888349704) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 85767678656540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 1008911876090232884) (lf 12953526449) (lf 12953526449)) (node (lf 56631493189671) (lf 1130500272620437512) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260743) (lf 909804095509184524) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 1008892084881145884) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 918834386655871030) (lf 57729259986953) (lf 57729259986953)) (node (lf 893005) (lf 1130511269615927332) (lf 893005) (lf 893005)) (node (lf 3219847) (lf 7305658335394219212826) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967367708) (lf 7305658340891777351716) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 900814488306286632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 126456051843126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893033) (lf 138001863180330) (lf 893033) (lf 893033))) (node (node (lf 42333143932933) (lf 900819990092513334) (lf 972881979022753834) (lf 42333143932933)) (node (lf 1450033) (lf 7114276904) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 126456722931776) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 6493929528659879837704) (lf 2105533) (lf 2105533))) (node (node (lf 29139004465157) (lf 126452897726554) (lf 8781623065464292442182) (lf 29139004465157)) (node (lf 1126004373065261234) (lf 112161729380396) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 16643981398) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 918820090991247388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505150531) (lf 123151745466420) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 1130512367516958732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342681) (lf 828753600833699860) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352424) (lf 8781442902787499622436) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 125351036878888) (lf 26940786647049) (lf 26940786647049)) (node (lf 112163810721930) (lf 918836585679126586) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 138001461477438) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 12214951990) (lf 8560145030894435418160) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 16643981352) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 13422510152) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 15033524320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 123156845821996) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 125359358771296) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 6051198665889813790732) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 837755298638151708) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 15301640244) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032777) (lf 1130493676490096662) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 6493992586751244533782) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 828759099599880230) (lf 11074117765)) (node (lf 26941055131661) (lf 102261695397928) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049612) (lf 1035930175990972474) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986667575) (lf 1130534361507938372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 12886007872) (lf 1071964475802632260) (lf 1695903)) (node (lf 34638307581975) (lf 819749696221659180) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 13690912844) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 8191102041038283653128) (lf 3211535) (lf 3211535))) (node (node (lf 1777801) (lf 868363) (lf 1777801) (lf 1777801)) (node (lf 21475369022) (lf 1026920777309929524) (lf 21475369022) (lf 21475369022)) (node (lf 128108474179749) (lf 16845283370) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473729) (lf 6125012663782550487052) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 109961632350236) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 8412580088802280210486) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801099) (lf 1130507970409906202) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 8191210135125922136086) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061023700435124228) (lf 105562444922932) (lf 8191210143922015158310) (lf 9740061023700435124228)) (node (lf 846773498580074636) (lf 13422362664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 918839884214009920) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315055288) (lf 828739306377019400) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1543675923) (lf 1035940073810214988) (lf 8191246185913173721150) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 126457528238156) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 8781442887394336833544) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759242) (lf 1035913683047612444) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1597507) (lf 918844280247222324) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1130512367248523272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 828759097855049740) (lf 3195211) (lf 3195211))) (node (node (lf 55528894308389) (lf 10469720092) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1008906378532274230) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315497005) (lf 1130534359360454692) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 792718200034115610) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 999900282681540634) (lf 286725)) (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 1026920777310224438) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960551) (lf 138001058676774) (lf 7449960551) (lf 7449960551))) (node (node (lf 13490069641) (lf 125351036878859) (lf 8191246172719034187814) (lf 13490069641)) (node (lf 8707709976289488437388) (lf 1035940071326973992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510190665) (lf 1008911876090445888) (lf 6510190665) (lf 6510190665)) (node (lf 1007707) (lf 6051198663690790535176) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 9328869462) (lf 8191327250706466537534) (lf 10403094675)) (node (lf 136352328261814) (lf 8265042159511796252716) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909938767) (lf 7114276950) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391773) (lf 972878683709308936) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069845) (lf 6715389547731715719196) (lf 51129237069845) (lf 51129237069845)) (node (lf 6644359235) (lf 1117002666804314164) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 1130534357481406472) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 909828289194442764) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 891802890870800420) (lf 1597573)) (node (lf 100066766635142) (lf 94565113888808) (lf 100066766635142) (lf 100066766635142)) (node (lf 50033081294923) (lf 864793390150582330) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 138004279394346) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 100064886997046) (lf 882806693846089776) (lf 81000834017453136398098442)) (node (lf 4362477609) (lf 123152416636968) (lf 4362477609) (lf 4362477609)) (node (lf 14497235092) (lf 8265060189303468556360) (lf 14497235092) (lf 14497235092)) (node (lf 17248821441) (lf 7453160220494521352200) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220741) (lf 1106010) (lf 8781695136252470034526) (lf 1220741)) (node (lf 12953559227) (lf 94565114232876) (lf 12953559227) (lf 12953559227)) (node (lf 15101321433) (lf 15033172058) (lf 15101321433) (lf 15101321433)) (node (lf 3195179) (lf 8781541966586139164680) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1116978477548339228) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 123151745499188) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 1130485979774369812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 8191210134026410508308) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630585349) (lf 125353386082344) (lf 8191210142822503530532) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 918834384642424872) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5167996941) (lf 12482953274) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 138003206307928) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1026922978950807610) (lf 8191327243009885143088) (lf 647199)) (node (lf 12282388627) (lf 918828887084269612) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 123158724870216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 7453223270889304653832) (lf 3178761) (lf 3178761))) (node (node (lf 1515671) (lf 1117018061242564708) (lf 1515671) (lf 1515671)) (node (lf 11732412989545260630046) (lf 126455380754476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 1035953265735155812) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7010429357724455305228) (lf 3359035) (lf 3359035))) (node (node (lf 1581215) (lf 864776896133988380) (lf 1581215) (lf 1581215)) (node (lf 56630687883331) (lf 7527109351664846848054) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 1130507970141470742) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 8191102048734865047574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1105927) (lf 94567328858156) (lf 855785095410728998) (lf 1105927)) (node (lf 11068532859376786292772) (lf 1008911876090232872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 647239) (lf 900825484362317888) (lf 647239) (lf 647239)) (node (lf 13872496543863466164312) (lf 1130531063375659082) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 139277) (lf 109960491647048) (lf 972888582535184458) (lf 139277)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 1117004865827717196) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 855758700152176648) (lf 3178773) (lf 3178773))) (node (node (lf 50029859676187) (lf 16644137080) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575613) (lf 1035930175722176564) (lf 12953575613) (lf 12953575613)) (node (lf 1062975421309026468) (lf 1130484879457419272) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195205) (lf 7969732107153134878732) (lf 3195205) (lf 3195205))) (node (node (lf 6644129827) (lf 8486421093999130017820) (lf 6644129827) (lf 6644129827)) (node (lf 57729259987013) (lf 8486403093894271664182) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288167125515646877738) (lf 1130525562596212762) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408249) (lf 8781623039076013375510) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548871) (lf 85771235426332) (lf 8560145018799807512602) (lf 548871)) (node (lf 125355869642914) (lf 126454307012636) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147913) (lf 8486511180285328752694) (lf 128106595147913) (lf 128106595147913)) (node (lf 1958094) (lf 1130522264866586662) (lf 1958094) (lf 1958094))) (node (node (lf 221195) (lf 136348502523956) (lf 8560289140584953397286) (lf 221195)) (node (lf 7449485359) (lf 6040502312) (lf 7449485359) (lf 7449485359)) (node (lf 794697) (lf 8412724209487914467392) (lf 794697) (lf 794697)) (node (lf 1007709) (lf 7231790284410349322248) (lf 1007709) (lf 1007709))) (node (node (lf 12013723795) (lf 126452897726550) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 34638576050203) (lf 109962706092076) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 123152416637014) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195173) (lf 7305766411889671651336) (lf 3195173) (lf 3195173))) (node (node (lf 1279072873654419468) (lf 8264916049926136627228) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15235326147) (lf 1008918473160097844) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1130485979237498892) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 8191210129628363997196) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 94567328481320) (lf 7010555471708161441828) (lf 1597575)) (node (lf 1035927981061849222) (lf 102258474123304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8265042167208377647162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130507971886301232) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 1026920779927552054) (lf 999900284157935664) (lf 112710479093893)) (node (lf 105564995944592) (lf 125351439925288) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775721031) (lf 9150503904843137646664) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 6051225685288554807304) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 1035951068926492768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 94565114265644) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 126450951569498) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 8191327221019652587528) (lf 3391789) (lf 3391789))) (node (node (lf 1302679) (lf 819740900128636956) (lf 1302679) (lf 1302679)) (node (lf 13758963909) (lf 1026943867054456884) (lf 13758963909) (lf 13758963909)) (node (lf 7047274537) (lf 1130500273425743892) (lf 7047274537) (lf 7047274537)) (node (lf 3490145) (lf 8191327227616722354196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 9329000488) (lf 101166210170918) (lf 2483200005)) (node (lf 58827831861283) (lf 1035927976698888232) (lf 58827831861283) (lf 58827831861283)) (node (lf 6241755149) (lf 12482986042) (lf 6241755149) (lf 6241755149)) (node (lf 958565) (lf 1130511271360757822) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 12483387450) (lf 972881985465417790) (lf 1187975)) (node (lf 1387172460461703204) (lf 1026915279751774252) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272265) (lf 126457259802696) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 747672307753074696) (lf 3293449) (lf 3293449))) (node (node (lf 14564139159) (lf 126453166194790) (lf 14564139159) (lf 14564139159)) (node (lf 864796144299327646) (lf 837769590141796404) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 107598678076773038304280644) (lf 15301689444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244351) (lf 7969660049559096819724) (lf 3244351) (lf 3244351))) (node (node (lf 1843357) (lf 864776897476165660) (lf 1843357) (lf 1843357)) (node (lf 98531217821735768226848774) (lf 8412553067204515938358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108541542600) (lf 1130525562327777302) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375473) (lf 855785094336987158) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 94567328989228) (lf 972878685722574886) (lf 581639)) (node (lf 103915728511141) (lf 12885426216) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 8486403099391829803072) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456473) (lf 1130534363252768862) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731940489) (lf 109960491778120) (lf 1071975470918910040) (lf 9731940489)) (node (lf 105015642742935) (lf 837764095804915756) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 1008918473831350348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326229) (lf 828759097586614280) (lf 3326229) (lf 3326229))) (node (node (lf 85231410240267290920763402) (lf 837755296490520604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744817) (lf 918839882200645684) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616103) (lf 747672312786239496) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 828753600296828940) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 1026906483659030556) (lf 12013854883) (lf 12013854883)) (node (lf 4899528713) (lf 918834385582129206) (lf 4899528713) (lf 4899528713)) (node (lf 7315742797) (lf 1130500274499485732) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 747682203357724698) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 747687700915863588) (lf 286739)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 1026920777712959542) (lf 128107668906121) (lf 128107668906121)) (node (lf 909417) (lf 138000520839210) (lf 909417) (lf 909417))) (node (node (lf 1269899) (lf 837769595577647158) (lf 972874282441244714) (lf 1269899)) (node (lf 4228243495) (lf 704552) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 9150611986836148224064) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 6051207670890045292552) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 8781560015069509140550) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 8412634126500250615852) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269275294) (lf 15301640278) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 8781505937789120135176) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 837755296490618908) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1130500272888872972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227993) (lf 6493992585651732906004) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 7969786163542802956324) (lf 1335443)) (node (lf 26940786663433) (lf 5771788328) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 918836584605384762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 7453340386469849055280) (lf 7526974222789667537028)) (node (lf 12886352016) (lf 1117019159478976552) (lf 12886352016) (lf 12886352016)) (node (lf 52232641470487) (lf 13422477384) (lf 52232641470487) (lf 52232641470487)) (node (lf 3285391) (lf 7969687068957837836296) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 1117015862219309152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 8486511174787770613804) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806307) (lf 16643981402) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 8781650052977196253192) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1035953265466703924) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 1130525562193559572) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 8191048005539336503318) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 1138728) (lf 999890383049932838) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 864793387331960872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 1026922976736215098) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 1130531062570352702) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 1008911878707740736) (lf 972885284000301124) (lf 1695883)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1777865) (lf 1008918473160179788) (lf 1777865) (lf 1777865)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 15436177510) (lf 14563844233) (lf 14563844233)) (node (lf 105015844192414) (lf 100061329932340) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678076773038304034852) (lf 16643981418) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 6124994649384040972300) (lf 3375425) (lf 3375425))) (node (node (lf 1843345) (lf 8265042150715703230492) (lf 1843345) (lf 1843345)) (node (lf 927851487757353094) (lf 7379562420672666271798) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 137999044395034) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 1044936278686892054) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 100064618266676) (lf 7305766428382346068006) (lf 1630343)) (node (lf 130304007577741) (lf 1026930672914726952) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 918839883140268096) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 6051162634893771505672) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456905) (lf 1008918476045942860) (lf 7305793463174249873470) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 9150611993433217990732) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 7969786148149640167432) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 85767947091996) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 1026926274868150324) (lf 141300197695665) (lf 141300197695665)) (node (lf 65428391780423) (lf 138001058430984) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 972854491231895564) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275619) (lf 1026906483659063324) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286981) (lf 9150503894947532996662) (lf 5973286981) (lf 5973286981)) (node (lf 892973) (lf 1130512369127571492) (lf 892973) (lf 892973)) (node (lf 3375485) (lf 7453232287984164061210) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 1026906486007955484) (lf 7969741127546529169444) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 94563771711528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 12214681654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 892977) (lf 138001997414442) (lf 892977) (lf 892977))) (node (node (lf 42334217805837) (lf 918834384642424839) (lf 1044942872669356074) (lf 42334217805837)) (node (lf 35737416605737) (lf 136347495645224) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564352197) (lf 12885770304) (lf 14564352197) (lf 14564352197)) (node (lf 1941693) (lf 828744803935240200) (lf 1941693) (lf 1941693))) (node (node (lf 1243008891726479364) (lf 7114276875) (lf 8560289158177139441734) (lf 1243008891726479364)) (node (lf 9224227824150620029082) (lf 94564040491052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 1026943867054456922) (lf 6510338141) (lf 6510338141)) (node (lf 3408169) (lf 7453376393276635529224) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 85767678754844) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 125351037157428) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 1130514566540247052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 8560081965106489327636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 112159514787880) (lf 891813892295540772) (lf 1089541)) (node (lf 57727649128485) (lf 136347495333928) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263322349706) (lf 9150503897146556252218) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 138001998348358) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 900822189384204346) (lf 7305793455477668479024) (lf 253969)) (node (lf 3557187603) (lf 819749693805723692) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 8412724213885960978504) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 738665108498317320) (lf 3416479) (lf 3416479))) (node (node (lf 1237141) (lf 1035953267681312868) (lf 1237141) (lf 1237141)) (node (lf 34638576148527) (lf 8486529189186280128556) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 126458870415456) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 6124985642184786214924) (lf 3473717) (lf 3473717))) (node (node (lf 14966841503) (lf 8264979100320919928860) (lf 14966841503) (lf 14966841503)) (node (lf 15369543813) (lf 15435874356) (lf 15369543813) (lf 15369543813)) (node (lf 8121032745) (lf 1130494776001740822) (lf 8121032745) (lf 8121032745)) (node (lf 3408231) (lf 6494001593950499291158) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 819749699509993516) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 24741897609229) (lf 12482723880) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 126456320278586) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 1130514570432561222) (lf 16712130791) (lf 16712130791))) (node (node (lf 927828394321723526) (lf 12885426187) (lf 972886383511928902) (lf 927828394321723526)) (node (lf 65425170161703) (lf 8264961094718503436332) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1008918473160212556) (lf 16711950553) (lf 16711950553)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303))) (node (node (lf 1777849) (lf 1138794) (lf 1777849) (lf 1777849)) (node (lf 175926223028272) (lf 12214255668) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497435301) (lf 138000521404464) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506497) (lf 693631311247785996) (lf 3506497) (lf 3506497))) (node (node (lf 2617548835) (lf 918820091662532636) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 105565330604086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 1130511268944838682) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424627) (lf 7969885235038023893014) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064116) (lf 8560145025396877279270) (lf 9740205138888510980100)) (node (lf 1062952877965025444) (lf 112155958018088) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14966972615) (lf 112163071557696) (lf 14966972615) (lf 14966972615)) (node (lf 1121531562716496056) (lf 7010393326728413020168) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812111379) (lf 112159515033676) (lf 8560181067388035842110) (lf 1812111379)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1117004865827848268) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 855785093397463048) (lf 3195163) (lf 3195163))) (node (node (lf 837755303000948874) (lf 85769020833820) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 109956934729780) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1130514566271811592) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 7969786150348663422988) (lf 3244363) (lf 3244363))) (node (node (lf 29140078338053) (lf 8412724189696705167388) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047159881) (lf 1026920777310191670) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 137999849701414) (lf 15906676941) (lf 15906676941)) (node (lf 3473789) (lf 101165404864538) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p34466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb42944c35925124582947c68b2512309a946c06d238e375a945c3691bb54a2660f8335193d4a1e15e82cea50b06dc1ab5283835a47d22d3c5a7228d08560da8214a503025c3458041008636646d88107032e05fa909c0f1242548a66eb85e11bc5475e90591d70c8618dc34581b106ae48a417c8a2b1c0e08dc0a28d768a2b14546b552298d1606c41ab91d705de182c2ca927f1b8a39249148b2aa4ff120c307522d85120a2c6ff45178906145a904c06b1c4a387c91681a9241149f634581bb05d60d5a93dc0ef2431475e8eb920aa4f307a410651bd81a203548de516f8ca245ba8ebc68b23ae49de06e860ea2df0af48b75275825e040c07e8da8a4e7094c06591e30e4d1c963f98724a4cb1fc43344d93a4ca364c6ca52059c42462470f51f983c647e49028abaa4e3078c2bc8222a4df487c8e3526d8fc61c5a935c12f1b8149a607480e51ac9499e11882371ad94996131825d1bd51b2e3f186caa4c735fc8c48d7ca4b301b411b9258a45f178470646b38d6648ba930c06b0196488409b525f81da032a8b7c2cf22de0c5292ec8050e8d496e32882cf233e19a26c9c25b1b254966021807ca4af1a2c32186370362476417c8356a4ab38342bc8e5ea4a71fd436a525185ae471a927cdd51bc615e48c48de0a29318d434991490fb547362a88635239a1eca926c6071a69492e02e80b4a4931c54923c7f50e4d487e90f8716a48b01b491d52438db61fcc3695219812a014c05a47138d16317a35ec47108ea397a35cc77901961af437246ad8e261c6c35686b90d8e1ddc90c52418dbe032a90cd219010148fe3f18772a47b01b40378e0aa477078c10e5239870a12ec1e852379c66462471852358bc20e142748434842b025c10a523381220974072800ca4634624730522f8dea04ba916c0fb020647546eb5227a416489a915c07d000a04ba914c4bb1c7d489e8ec8e2ca44b488406546b78d6e032a911c7e30de9488637a921f8fc61b7a35bc6b70dc1487690d8de7035236ea90dc1a1034a373a90cc0090795003614782ab23821cdc006806b00de1ab46e08dcb0e4a462412985e11b99485e04780911bad485602e820ca42702540cc91bca4231fcc378520f83fa2b52906c5e109d22a728dfd1bf0d8d482e30d91dea41312ec09b52078f961c026facdf51ada0fa46fb52058d16092c52f520383620d5a900c56b07a147fe345836905d20d428fec415082e129235bc6b70dee04ba8fdc29d04fd47e6145806d0d16032c8e086df06b21acc1a8871705ae086a8e8d1d10e2547de0d0812ea3eb064c8ee51f38b8e084a8f8c7f30e2547be3fa86fea3db1a6434b8282a3d711ec28d51e98fe61dba8f3c46700de069406586db0dbe1ab4359878b0ee6124428083c8a3cb1bfc8f1c7f50db947860d8868b06da0d4a8efd1d91c99477634591db812e05f28ecc68b0362475e1b58352a3ab06dc8d447198dee1f2c38c51d3825e01f437891d18fe61b1a8e7c7f50dd1473640287daa2d702648b551cb8d721c6a8e4c15b1b0d1f163fd87c4a3871c6c06586b90dc5085634591c2841f083c01282148187031406191c783c6086a8e2c51b1cdd470e0868180a3830aac0658737237f1fcc36d51bd80b602d28ddc47308de46e673191891cd146de8d98dfca36b01d48d9c1e9044d1f56181867a8d871b0c3ea51b180ee0e241ed51af804e00ec10647f78fee1a4a8d6c64123570ecc25251a98d16469e04b8180a34b11fc28d4745860619f2362c0dd06a51afe18a87470e921b1435f87390fca1d141678669046a0b8a8b7d16f0e8d07c60f781f10c95468e26a91a18b9219e28c9d1930e8d467e3f3873b8ff61cea8cec3af09491b063f486c10eb60d6a8cdc29d06b5466633086a5060219f28cbc1ed00791d5e3ab8743900a1d0a8b7c8050e711f7e168873d8d2645bc39e466b8c9a19aa3cfc7df0c691c163cf88050e091d363d287b10e994656402879ea32720143f243218d160c82384c70923231fac39e518f8bfe0ee422c518d89a21a8c33c41eb83d6460a8c5c47f22d110de1c88436a313026423c8391087d461e79283ed1e414616351868086471a2c1948322a3071a2c191518181a2034c289517f865a1a82792c3ff07d63c928bec07707ad000600480050002119c1f584b3079204c48bdc77522f31f2c37b517781ae036c01e51758be645ce327855722e31a4c3db916f8fd61ff20f6c1eb03da192a8b6c07708f20f5a8b5c47b087d3ebe03b86790cbe0f7a7d6c48301bd3e4e7d78f9309663eb28b4c1b30a25459e3528680a2cb197c33f47a78fe61e9a8b1c0cf01b2076a8b0c68b18c1457e03880f701114576038915b882a02228acc0f922af0dd415b4437813211e421b45159afe13a46c145118a2a037428851558d260d6c3fc87fb0eb1454e19886a0a2a30cbc350514f89ea1a1c21585ef229b13b48a5c6930f3e452640287f6a28f19343348551228b1f9c3dac7fb0f69450e34384f50bfa099c8a0c6930e661f5c3ff513f8c8244f630186a0a2771a1c27a842b09e144e63518303226f137c33e5135822a05ea899c64d0cae19aa898c49b093a00f2897c68905820cd4189512d89e61a1c280849509d9320664084c3098a31aa640cc67098e32025f1d12d17c6131c5fe512d898613145f2512b84320912333c64d0ccd44a6244848f19e1) (ReplayFast.packedGroup 6 0x371a8e1c6db0195379697c828d1c35374e23784731ca646247284dc99b920a6414d8e089b93385414b8e58807f06bc01f42dfa462399216cce2109d234c20e2c2df05b2452201fc03f038a370244dd1c30439071601f80dd254600fc6df81b31b9e4b8c0d68dbb038a37343b7c4e90e9f178469a41c581ba03540349189087610fc6e5844106fa0e2c2bc8dc9008e0fa41e5876f0fe61d941d0403f8c8618dc09592ff007e071419982fd1ba60b7444d92330e9d374e97f803f038a0b7409586430c6e0ccc17e889b0e9e374c0d9868b1c4a0c3c5214dd380d20a5c16e889b01d249dc3a7808f035a067c98192d708ee4ba23a7c297035a067c94687170fc61d3c1a2489b85ba0a5c0d6819f01ba01a411b823325be141c6ed8dd91ba60dd46f2889b25b2375a97bc30f17a94b7e11b82dd24674c0c1878e171c320dd45ef41c5a5fe4c240e282371c7a38bc1ba92f6838b06b49848ddd25fe04ac0d99305007e4c1c71e81c5246649dc72c5233835a377497d8069053248cc10e871b0f561ddc9858e5309d2322c925c5e11c3548ce2bc8e512312394c2748a64838b06b46ee808f033e034406a806903860dd496f80e9051649dc72c84772382096470d923304b636649258df2807f04ac0d681c5036600fc92b8ddc807f07141ac92ff025600fc11b925725ef034415b8e2e807f04ac0e2930525fe037498492f725f6040c047819f01ba036403480eb08d2032c36d86dd0dbe1fcc3fa87e30d8e1abc37f877d0e2e08742b586131cb215e472891891ca613a40b88183007e0df400483d907c2020201fc0d101aa01a400e842f007e010422080b71b314c2e06e80d5231210fc728837d097611cc1e847dd8ff61f7431a5307a5f6067c034930b260e086a985c0dd25ef0a6497b53098256495a983c71b0f561be49655305a4ae39520e2c35925fe04ac321863706660b7417e81c5036629540688237056e38da958c1e3061e22ee12c82508a0f06cc6f341c5a5120b74605829706b207140d6819f00d21a5c45d8c030976141c6f0918901d6378c065842b0dbe2fe43f1845d0e2e4ac494641c598164c0c0b489b7038a304c2808c02a6071a2c5ea52ff825606b432186370d16375492b81b305fa382470892ff260213a470691891c1612ec6ff830f188d4c063458c0b066a313a97fc12b24ae38240d68dd50d1637fc18781c718514bf60348233008a01f297dc1e31c354ac60d6823704664ac46ec52f985260a2471752f78c1e3962900c0dd08da11c47308e6f1bf316543094df7853638a26fac0dd01aa01a403c8df9231210fc6fb837d071612ec6fa83c89bd74bcc6f5422f81ba036406a8e53231210fc728803b06fa12ec900822ea5eb12ec62352f381b246ca8dbc2d701b246da978c0dd01b203540349189087e372c01d837d071608bc6e4856b07d20f2a977c56b04514bb60cf80d125d70d14915c359056d474e06e85890c251b3e03486cf0f561c6c10d8017000e474a367c0690d9e1be4915521f88ee46ea110d21f04414ba606583450dc24b9e3e58750a5cb0d6412c82aea5c711bc2398dcd2312372a970c2911c354b7e71782dd1b85379607080e31b220dd46f252858d164a1296ed289184d478e00e80cb23c61aba96dc7ab0e594b660f183450e9e1d4c3f187ab0e2e1b8c11180cb0ad611dc30891baa5af37a41878e288ed31f8c3b447798eaa1de296ac7530f561c0a921d24301954b4e36e80caa3cb0c3c06591e502dd4b4670b830f1c5d49e60309278a59f01a407180a100fe4b3636586d6a597040c09752c9861e0942963c4f3092a140427752c58a0234f2961c68b036e0d4a960c09104a14afe14f83629bdf1bc40d691f5258208540be86430c6e37bc5a592bf2586475417b52c38d321a5c8ac82829bdf06b48d48023006e47d410a86430c6e09641068d931bde478407c82f705fe0aba960c6f1157607d40d691f5257e2f0c0fc8b4aa57f1a6434b8284a57b0ecc2b052b984fe0a1407982b68e931fec3a4472b8f961caa6d4c0d1056d1bc63788da902a6376a955c0f325554ac66e9927581e6379613882ae8de305f416b8abb0232376c17f814702b6057c6dd8d6b1bca01ac02192b11bba069c93a86f10fe61b1c95c8dd9257703e415b52b981d2100403f52b185d2478495852b7812a03cc138924aa56b47846ec52b38fd21d6a958cdd5046e3762957c3e91bbd4ab628e8510a55709c415952a98cd24a6634987e70ff61fe2947c3b90acd499639f87218fae1c8235fc48919a105f635f895f25124a3c345817d24ca4a646ed52a787de46fe06591bf00fd49963459265012e041c092817ea4cb1afc944928f02a235ac09f8dbb0232256c6ed8305183e35648b086bf15760b0417082dd1786355c6ea82d123661d046e9876304824992952c4d3094d4a8e3078dd0a54308f46e946bf8d7e458294fc68b06d20d4235fc6bf183d47560d891e123aa47d401b802323da0832905d20b1c051e863fd87a08e8f17142b146bf85822aec34187471aae193432b86bf17851d1e1608bc30ca22aec341868b062a1d1c4028739253e38f49428ddaa53f18fc34b864117860b3c16881f503fa04646a785630cee129a0bec1ad039a05f23f4c7eb0fd14a7637180caa537377410a8dc6a533190494bc15f094d4a566e29293842a376a948c651057a)) (q (ReplayFast.packedGroup 6 0xaae34592f4807f12ec621400d807e06b406e800d055637848c48df923750aae00681ad007e485c0cf80dd00d20aac0d781b10366374c3b780cb0dba1b843fa87cb0dfe1c9c3be87a9255e37e4957918925be48d4900810302ea0c3c974c74f1ca548d66e892351cb14b7e3418d5d1c3648146e08e251c5212dc69a52af9b96387c728923582060c3c0ba5231801201fa900cdc71b9a0b8471c51618d161b961878c4e85b71b9406542ab801a06b401f9217033e037406c80d500d206bc0d881b30baa374c095876f061e032c36e86e10fea1f2c37f875124ee0aac8c48df51bee0b6c081816e85b70c3c34184f7237a39946b184e722c20b6c1a351bd861e37f634583449bef373c2748dcc9beb39bc27491b8855704ac1878e6109d2397c1a3843f05ae0aaa6e9cdd305260a547288df91cb1374e70d8e1f1bf237aa6dec3e107ad369e6f58da68edf0374307921f1cc248046e945d59ca239548c484e91ca504ae90284e91c4900360d69217033e01a493b8467001a37a46eb9305052a032a006c12b001a49dc0d885d51c3639643b78dc70976394c2f084e91a0d369e70d82951cb104ae006846724ee06b490b819f00d204ac0dd92311c36396414a80cb0dba1fd43be876f246a394a3b7c1ad007e485c233819f00d2003493b8e591c360a5406580dd01b2035421f876f0716393a6c7cdc11c4a22ee25d8d08801b119c93b800d035a00fc90b819f01b201a41998deb01961b7436f86e10fea1f8c3e586ff0e4e1dcc3d49305035e06cc6cd88bb1bea05bc985801701fe040c1288da704b24c249098dbd04be363a6fac1b3035e037406a8069061e37dc6e08e251c420fbc25d843f06fa0f226cdc68b189e0c3c6e08e250976143a45dc183035a00fc90b8467033e01a493b8deb01964c140d981af0dc21f2c3a886df0fc61dcc36e87f50e4e1bfc06c8169261622ec6cd8dfd237a4abc12c82511bea07846de52af81ba034406a8697016a02ec013805f087e11628dec68b255e4bd46c74dfd9bd646cc6fdc2d7068d366e345809b030a4abc97a8da691770364068819f007e06b490b800d08ce49dc6f5806901964c140d781b326164b7c36f87e30ee61b743fa87270666037406a869726124bfc97888bb25e637d412c91bd1b364ba422e4df5835a485c128825503c237f46fd85e11be94bfe02092fea6171a2c6e092f51c494c26321863723664c1e8ac82f6a60b119c93b803f035a037406c80d5237610fc3b7838b1bbd4c0e2208490a5ff06b490b8467033e01a493b8deb254d4bee1f7807e85b7175c2ef82da917737046c78dbd237a078445d52f381ba034406a843b016e367c2748da2a5e300fc93b8deb08ce00340d69217033e034406c806300b6365496f8d9aa5d30e2c21f52e589724522971c0d105650d0611682af05ae0d641a052df80d2032c37087cb0ea21b7c3f187730dba1fd439383e906fe0f2c2b58229045a077416b825125ca0d0296cc02504514abe6e78db71b46040c0c2816ea5471a2c6278c4709d24a8625d8dcca37706b48dbcdef245237a271cc5e1086937de0cf81af0366370471284bb09d2143a6f5c2931bed1dbe36f87e30ee60df401d806907d24bbc1e5473785ae089a2eec43f1c4117560d981b11ca9141e8ff8e48897b1b2c3c7422f80d212f2006c03f035a067c06e8069001a37641178e2f037606fc9138dc31c6e184c8e98df9020615ac71c8e3107ea11cc25ec4bb026245ec1e7422f807e003470b81ad1bb20c3c06e868b045e38c48c48e331bf238ec1a2c5e118c10b86149830f0032006c0ba842d04ad08be0d6800d1bb2385c187822e855700ec113422f8d1606bc0d98dc325ea38da006c0dd0c1e06b401f921700d2489c6f2822f05c2489c6f282ab001a11c42ea400d835a00fc90b92271bca067c03480cb0dc21f2c3a882e1068a0b5c1a186db0fe61b1c0d782ab001a37ac022823d00f900360d6803f242e067c1878def04964bcc950800c855706b401f9217033e01a471492d7036639bc8dd80cb0db61b843f987cb0e6e1d441a091b7047a096c15542e1807e489c6f281ad242e067c06e80d500d21dbc1708de925ae06bc0d98dd11cde040c8dd80cb0dba1b7c3fa87e30dfe1dcc0ba84e91cd2462421f8e6306fa0e2c25d83c907d23972170c069035a00fc9138de50ede485c0cf80dd01aa4b6425e85d70bc2177c2ea80cb0dbe1f8c3b982e10a0e378c0d79189087e36ec6f0837d071612ec95783c88bab11dc95142e1861e1a2c62781ad007e485c0cf80690d06032c36e86df0dc21fd43f187cb0dfe1dcc3a8834705ae17540d782e1020605bc27b82db092a311a170c03f25e2373216dc2e105b645222eac0dd01aa18fc34b868b0c9e358c62d92f3087610fc1d58566897b485c0cf86830d16375c6ae846b035e06cc0658dc11c4a1b7436f86e102061fd43f187cb0dfe1bd43d484b7240a12ec09b8335188d12de08184e90bba17540ba81710a16143c18684fb097a12dc8a452d9a42e067c378928905ae4b6423581af03663704712810324c212ec69a84e924094b661879160a54711d40d982de9ba74624732476fa42e08be0d98ddd1cb2386c72a81af1b8e040c3b7819f1ba6032c36f87e30ee6394c117918905ae3944946c4bb24c148ce15082a314dd1af635e8e6308da39a2918ce55037a) (ReplayFast.packedGroup 6 0xa6c04781a300d2032c36f87e30ee600347108dff237649f68d28e1ea37715e491a4dfb838a141c7144d61a34a1af2367c2dd0d9d177614682971c05141e00683878906146a1a1c2dd24c107162ee81c50686462473092e501d6358472a927d1cde141c14a8475011e01a40f183870af246ec44d4d6181d6023c0d1830f1cde358430d8e369ac346246b08e6f1cc211d414a806901961b6c3f986c70dbe1f8c3b9930300ea1b843e58751261e4a8c2b58dfb04594c3e04c837d087e034c91553039cde398423a80691c2215e497fd23107954b960e28e24a37708dc71b4d61a3120fbc73044e38af231721a1c5dd038a39bc73283431caa38942f084e30a0f3844283922689c707141c38e37046e2aea1c3c00d0d164bfc1a943438bba071473791bd1c49071607591bb0bba07141c383431cb2138c371d2270c3638ba271c5dd243e023c0d291bb038a0e1c1a18e59052a01a406586df0fc61dcc36d87f30f16138c8c4868b18c24c6430ac60709cf0fbc04c80692605138e04781a5052a138c273831123124c641f786e30ae715dc2b986370d061a54303861519a245243268d611aae47fc26a867c8dc701a406586df0fc61dcc37187ab0f9a1a0c97291e11ac10d0e0d2808f061e03ac149921f00d2032c36d86df0fe61f8c3c58773261e0d0c3458c612312026490f80690c0e186c71883ef26074a8c1e7837d0a024c0c21e4343a43e0a4c03480cb0dc21f2c3a8868b1c760d0c1538a5ea61f487c03480cb0dc21f2c3a8834706860b5c1ac80750d321a5c15b80f3236647e614282b09abf03ac065438781d646ec2ee93110c6e07148c4863f0b42487c0d2808f261e47e490f808f034a396414a806901961b8c3d587cd0dbe1f8c38b877309c6139c341868b263a15e491d8c5f0c1208dc2f583111abe0e1a98ed20b1c1147e67288e0b23f238c2987c5dd243e46ec9888e590c6e07148c4863f0b421a2c987808f034a0a5403480cb09c6139c188931d263d4c86728835306d238fa98ed31d26314c7e006868b261738249858352a63b1b8c3d587cd0dbe1f8c38b8773052a003403486830d16078c2bc92e50446358498dc2d706ad4c668f08e50a623177431b81c5231218fc2d091bb034a023c345830f261e4c4298bc38b262b03cc230531181d638541498637231218fc2d0921f00d2032c37087cb0ea24c42979d2f3087d4c463458c5f068e086452f51bb8bba46ec70d91e1244d4c2e1b48e069cb3477c72c51bb838a1774075930b025637ac04c84e309ce0c3406991ba861b487c04781a500d237ac06586e10f961d44714830d262648ae6f5922b06850c3690f808f034a01a46f580cb0dc61eac3e686e10f961d4436f87e30ee638a46ae8683061a4b942b593112627186c70b531180ea4bae11682d725d54b969728608a61717749858e28a61f31843038c5ea61b0104052530b8bba487c04781a50666372403480cb0dbe1f8c3b98637038a462431f85a109c6139c341868b025635746ff85791aa6317c18692e58bd60e1e03483ef25460f3c1c392e4a60b051c72052cb81a60ada8fcc23723f1071627480eb0bba39a427184e7243e0694047800d00d21a2c9828e21052a032c36e86df0dc21fd43f187cb0e4e1bd438b8751038a01d49858e5306ae0b5c965530b9cd21a2c18788cf01be03e46b1c61b1c65071614a800d0d1638340e28e5306ae0d4c16b9308838b38340f182951ac606940478683061e094412b83470be2177c0e2530589d203ac2ee8e69243e0694047800d00d21a2c06984850786388414a80cb0dbe1b843f187cb0e2e1d4498285d506ae0d4c16b93091c1a0ba4720530980d2471c11b8e4106d238ca982c4e91cd20a540d2830f06860d6430d82b71c65177696f85dd0c1d48d62328069070a48d2951c069246b0fbc1e545dd8bba39942408e6125463954712923524fb49f490d52f5a38e479c35652358d1600341ab83ef0bba39941c2846500d24bd491a52ff86d2392297ac2d71cca1194075808f00d21dcc3ba87e30f961b7c37b80cb05223844965c2ef259637da951c5dd090239841f7838508ca03ac04780690346389414980cb0dbe1f8c3b992358796479e2b5860aa3b303a40718d96a37710ec21f844106fa479a6e9cdd30195177630785dd237613a4240847d1cbe48d495151bba5be46ec14992f509d206942ee808f00d237dc08180eb08d2032c36e86df0fea1f8c37f87270ee605bc307846901ae036c06984811cbe0fbc97791d904a146ee2748e212376026423e802f087d4bd603985dd23760a4c96f860f011e13a407581a500d211a406586df0fc61dcc36e87f50e4e1bfc36d87f30d8e01cc06b80d30902397c1f792ef04a247640b792f1800a01fa977c06903ba006c0f183cb25de38328ecc1830d2e09648ec80b50176017c22c51d98d2e1a2c22e8d9f013e31028ddc4e9237648122eec5dd25e239548ec8e48a5e700bc06f45dda5be1772900c25b23ad08be9028dc108e60fbc11745dd8bba13a472991d91c811776274830f240200a401780db0bb949f693e8e48a5e30c3c71252df88fa183a91ace5324fa3902900c30f02560c3c8ddc4e9001a1a5c710809908fa10ec21f844106fa0e2c23091bb23cf023c07583ef23cd46ee14680df01e6385a6e9c6df0d960202006c0eb00191dbe73784bb1ba1))) (q (q (ReplayFast.packedGroup 6 0x11ac232860f23710f5e1e3800d07ae146a208c09908750f5e0d183c7038a023c034847f090611ec6e480cb0dba1fd43be83d71c16383470a83851cd90f5e04781a300d2032c36e87f50efa1c9c23d847f038a0f5c1f785771cbe366c21985e11c3d0f5e241847b011e068c03480cb0dba1fd437f86db0fe61b1c0e28e4f237638a21e3c1c5011e01a41e3841105be0f5c72a8e091ca2069403b91891ca6183c6e48e5901961b6c36e87f30fea1b1c37f877d1b560df46de8d5a85bf11a423282de87af10441e381c50c1e37246f9808f034601a406581c50d1638741eb86e50dc21f2c3d486dd0fea1df40d181c5011e383a1ebc3e100ee0df41eb4e1d8dba1fd437f86db0fe61b1c0d181c5011e01a472d8e1d1c9f0c3c97881749c3b1b843e587a90dba1fd43be81a3038a023c712850b197a14849028e23085e10142218e1c9be718fc31b8e630b424934698474f80d2032c36d87f30d8e0204003889a88230f1c0e284111ca246242408e531cb21d3c70d4dab9c72386a6add1891ca6071404780690d2e0df40048019070202040b88e4f047608cc0c18e571be6101c2ae8065256e11741e0441188c60f1c0e2808f00d21a2c0d184111b92032c36e86e10fea1f2c3be87a91b5639746ad86e51c1f38942858487085e48126adc3c700d207142088463011e068c6e480cb1b561b743fa86ff0dc21f2c3d491891ab639741f086df0fc61c5c06d837d0032006c0ba830f07b615ac11183351c320dd464641738dba1fd439386ff0346023c8dc8e2905c205ca6adc1a308c6023c3418d5b1c22383470a8d350a16148425b8e0e9cbb071472d81731a6a32f41ea86071a6105ce36e87f50efa1bfc0d1846301a6035c0e2808f237238a4217830f0882110c22381731cba36940c1805f016d396e36d87f30d8e48c26d5c1c50d163676627830f1c3d10460d18463011e11f42408e5f1c160a5c06586dd0fea1bfc393877d1b3610442174d9b852e034c06b808f0882110c2238e5b1b3a017c70f92b1017110461708e1e878f071431f86370786366c30785a1078e38249708e58878f366c3078dc907de119c047800d00d2068c06586df0fc61dcc6d580f9078e026497943c78dbe1f8c3b986dd0fea1df431b83c30c7e168423381c5011e0f1c951841124aa15e4736ce391bfd104636f87e30ee6119c0e28637078618fc2d083c725461b743fa877d07de023c3458e6f1cd2385471484af085e15c41878e6d088639c461684111cb90f1e1e38d30a46301a49184dab87860f241e7837d070a139492a8e689b370f0c0e2863f0c6e366c72a8e09034a36ac72c85a125c315e46984dab88ce023c034847d1ca636ac6fed1e7246936ae3b987e30dbe4b840654d9b87de119c0478069034637f46e480cb0db61b7c3f987e30d8e1dcc6cd813f00fe002402192a31b7215e46d54d9b811e068c03480cb0dc21f2c3d481c51b3515ce03485729c1f36fc0a48e0e9bfb068c233808f00d237f406592e5852647fe14b8dfe9bfb11f423386dd0dbe1fd43f186ff0ee631748f392a298bb068c0e2808f00320e140ba830f1c41071607581c48dc7183c72c41e58196488409841c5838a00340f2851a8ae701fc00483c889d70bbc1ab44e5813210fa0f2c1e5038a11fc2418e5909ca13ac30d8e3089d7003434581e5038a11fc99084e583ca07142418e590dc607940e2847b18ba139472991ff1c81139627281e5038a120c72c8dfd25c913960e2847b03ca13948f08e5289cb118c04781e5038a120c72c92e5052a01a40b580cb0dbe1f8c3b9831118ba0fbc27584e50ae648d262ec1e5038a4b9423d800d0d164c0c62e8e5306a60da47204c5d838a120c31b847f0c7e16840f28e59001a1a2c2f08c5d0af24c2a981c1e5038a120c72c92e5052a11ec231808f001a01a4345816b01961b7c3f187730e2e4c7c0f18579246a088c98d8e52a5cb071424192e503ca4c4c72c52ef851e0a6470152e583ca00343458e1b06a60da470c4dfb8082111c05186d50fea1e346fd41e581d6079296cc2dd0bc22f4a93ec07501bd07960e2800d23d607928dec3fb0921358604c843f071600bc21d8697262a037a0f2c1c5001a0794231851a83cb35840e2800d03ca49f48de92e4a4fb07940e2800d0e27146c2bbc47f0906398a0f2c1c5001a146c6b08293011e068c03480cb0dba1fd4393927d237a079403a86df0fc61dcc18783ef25de094412c8d6303cf034c15941e5a4fa18141e18d610526023c0d1806901961b743fa877d0e4e1bfc187863f0c6e16840f292550e2507963028637078618fc2d0830f0526068c04786830d1613ac27282e10bc210c412b8c5d04aa17f40f181e703ca15dc6ad9148a4fb071493e930300ea3584149808f034601a406586df0fc61dcc36e87f50e4e1b6c3f9878b061e0714006868b246a37ec2b584410856111c96c88c904aa146c12c80d3090602e46d2527d838a49f4981d27f1cd149f66b08293011e068c03480cb0dba1fd439386db0fe61e2c18781c5001a37ec21582570a36078c2418e149bf70fbc95684909ac307146b0800d23d535860e2800d0a0e35846fd829b03460714047800d00d2032c36f86e10fc61f2c3b987512606388493e92eba61e4bac989530f801a146a975c0750536034c91a856b25d54c0e6fd91bb03894b968d28e5ea377) (ReplayFast.packedGroup 6 0x25404c8d9108ba36f46f1442d885a00142418d630902118c06d80d701d60034034868b1c3e37840488293042a06040658dcb01f61b7c3f186f5025e383c16e8e0a885b0014241847d085a36746f18e65042a22ec6e64d9d9b3a00142418d6308c6036c06b80eb001a01a43458e1d042a060401b80fb045215ac91a877d0eea0a4c3e58e251b821bdc1a04e1d800a120c6b1846301d6375c1498d2e9b3b00142418d6308fa118c06b80eb001a1a2c70e8e0d1c42378c73282970122367270ec0050906358c23192e51b8f03ac697442d81d60014006868b085a377404b818100563584002929b1bba4a046f7806908c611f424184811ca639546e38e509be7025c0c0802b1ac303e406f442d81d6183c00284831ac6120423e846301b6035c6b08293012201a406586df0fc61bd42168df31c1f001400680690d16378410a81811b9600dc07d8737025d37ce002800d00d21a2c6978de31cca08540c08dcd01f60d02216cd6101220a4c00284831ac6118c03480cb0dba1fd4357848108fa035c6f98091000a37bc00680690d1637847058e5f0302078c21680fb020e00740218db29be700142418d6308fa118c06b800d0d1634bc6f18e651c1a367610a81811b9a03ec16e928c9ac3001400680eb1b3a375c6b080971be637f607c927c9be700146eb82151b821a2c04b800d0302041c6d680431bde01a423e8483090238847128e1f1b8f10b46d5c3ef097601fc1e48da7a3d21b1a6cec60f01d6001423e8483090237fc70f8e211ac60a5c2318d2e9ac7069c0d58dcf042a379a697d1e70efb01a404986b92469001607580048a0f382472c863f0c6e168472885791a5d0f1e3b1876106c50c3626e852c85c34c0464642dfa31216820e2d22f1c290016002846708d6119416f8507237105ce18782dd179500160b98d63244e0f1c30d8d631b4e023c03481c5061a0f1c62e81a301961b743fa877d0e4e1bfc36d87f30d8e05948dc8e2925ae0b840028489085d0f1e0b981c5078d358e186800d0d1636741ab8d630c1e0ba46d54d6382e6358c307800d0d160d5c16b808f00d2120c2408e0b1cc208dc14581a5019649bc70f4d9d861a0714345860f090236726b1ce311abb1204307430d82e6358c913830d001a371c6b181c502e635726b1c60f061b05cc0e2830d244e0f1c6b181a318b9358e0e28173061a489c6aec3c71b4e0fbc047806901961b6c36e87f30fea1b1c37f87271bfa00141878c5d8c363962002c1c5011e01a40ba8005002e02041508250878f1a2c9688c4e861b0f1c006868b09060c346f984eb24350c3623e8483078e0fbc0b981c5001a01a43458c5d06ae0b5c17482ef1ac60c341448e031a0e0934621430d87de023c03480cb0dbe1f8c3b986f51aba392418692a09c0738dc25d8dc29ac70f0c7128e211b820e1490484bb0df61de41e44c5d88fa05cc04780691c1e11f40b9808f00d2386c70b828d18b90f1e1e18173038a18fc31b83c70b4238740d181a51cb2186c7018e371c2e15e423d8d2f0bc2358a70ec173078e388c047800d00d21a2c0658e1d0dbe1f8c38b8e3f06ae477c16b9271241538fe1e38e1d07de05cc71181c51c7e393c8b08e089c9f023c03480cb0dba1fd437f86db0fe61b1c0e28165046e1d3c0408579000a396496b81749c7f45847174e239b924bbc8ef4e1d82e60f1c6fed3131c510f1e1f78173001a01a43458483078e03140d28df31c2238dc1ab823705ae4bd471243c782e60f1c6fe922d0522380a6fec3c7001a1a2c6fe835705ae0d4c23e808f00d2032c36f87e30e2e0c349848e0c861b023c034830d01950f1e1f78173011e385c6ff828b078d37f61f78dfd08fa05cc04780691c1f4be462ecc5d019537f60b9808f1c2e386c6ff828d078f08dc8f3874e82e700341e381731ac3118c233846b08ca46e46fc8d611cbd371e28d8df282e705cc1e38075038a003407c892b01bd36f622388f482e747840b94dab890238fa6aec3c900320e1409b8dcc896f1a2c6274341897604c2186c6df0fc61dcc6fe4173861a05cc0d18df308fe39420b9c30d1b7a07140b98e1b1ca239648c492e882e736f46d3808f00d2032c37087cb0f521b743fa86ff061a0714345817306821b94712847f1c3d0d0604786830d16313c69a850b061e14849028d5d096e388c0a48dc0861b0f1c006830d034606847078dc6861b36f46d381c5011e01a4065830d0dba1fd43be83411caa396423d8e53070a36aa1a0c3c71b7a369c047806901961b843e587510dbe1f8c3b986dd0fea1c9c37f830d01a601d40e28e1d061e05d400c8017254609442b5825906813876712847b0dc21f2c3a886df0fc61dcc71492eb1c410c366de83c7038a00341868e1d1c1f383c71e4e1d9176371a186c08f00d2032c06981c50d161b9437087cb0f520f1c0e2850f0a1612d428f830c9c1f01d41768227006e04f26dec1c50d16120c2408df31b7a36766ce8e509be7068c0d28e549b7b023c0348df3019636f470782931c79383e6de8e189be711f462e4dbd81a6455a62ed1e70dbe1f8c3b986dd0fea1bfc91a92a318ba394a1e3d1e1078d088611080ca9b370a448e343d789fa45221e3c3c707ae118c98743d787ae38241e3800d0a360714047847f090611ec7288e591ca615e41c292351b561dc46adc7f50ef90f5e1eb846308ce)) (q (ReplayFast.packedGroup 6 0x380c6d78e170556010c04883ef04964b3c59580b31b2d185610a850b800a37a430d8dd8887747ac6b143438976300a1a0c0051bde0d0c11782150ea20d0c21d822f0d16025c006818101f600dc0e2842d042a37ac03483411b9a3884048850b0196118c90f851b1cc9142e03a84e780d21aca1a0c343087608bc3458097001a060408380fb007200dc0e2842d042a00146f7878b1bd60d04034809309ce032c231846f08e24712273c0051bde01d403486df0fc61bd427385e10e6e49aa273c6db0fe61b1c03a80691b72398c021807d00fe090c1f08e710b160f6a21dc34106860014006822f042a10ec0d38d63234a372a21dc1c506860d046e4822f085a0854273843b246d139e1a18dc9038a08bc04b8215085a1a2c006818101f6185437b930f0a150d061a181c5000a37bc1178215085a1d44117868b012e00340c081071bd60f0c35e80690682139c7108db50bbf024402192a689cf37ac034809301961b6c3f986c7000a37bc3458097001a060408391dd0306139c6fd85e10bbd0d06117868b012e00340c080fb042a0f0c35e80051bde01a43d4809301961b7c3f186f50a3e0d042f0876f02610d0603483411c49147e28f8dd08f5301a47108dcd1cca024425d81e48f1738cc70b85e11c751df61f786ac887738346e682370d9d10b600691f523b10d0e30781c5000a0034034868b01ae036c2318483090203ac6b1842d042a060401b80fb020e15dc1a18e311cbe372c6d9809301961b6c36f87f30fc61b1c37a9259025e1cdc7054343838a1a2c06b800d085a060401b8577020e00142418d6301b610ec114856b068515de97c8de51c2d139e07580691b5a010c97d443b8d16035c00681c5085a060408380fb042a00142418d6301d6118c03485dd09ce024406586db0fe61b1c21d8e331c1a49646da443b88c607142ee80050906358c6e3442d800a120c6b180eb0902118c6ec8de31bc20a3469741c5800a37bc00680690d1610b40e28ddd2536396404b8181250200e421d8091052a17847299189087e3944231847b01d639541f781a9237d10ee70d81c5885a003434b81c50efa15dc1178099087610fc98b927c8efb0714002800d0d161df43c58099231210fc6f0803903011e2e21681c5001a15dc11746f78d16025c006818101f608540028def00d2024c23885e11bfe370416e812f0dee1f2c37080cb01c647d46ca450b800a358c3458097001a060407d821500d238a4737850b0122487c37b87cb0dc21e2c065477d838a003428d8637085a18fc1e185a11b920714002800d00d2358c3be8425013210fc01c837d071646a46ef8de9249e0fa423a83cb12aa1dcc3f186df1abd1e2e07185de8efb10b40028d631b920714006857701d60f0c35e80051bd237546f185790ef915de3458df2845f00148db41c588c6036c06b842d000a0034034868b01d607142bb8d630f1637ac1178215030200dc07d810704521ea42129189240a372c04880cb0d67089c36f82d70d651ea66f580051ac603ac2318def00d212142c587a90122032c36d87f30d8e35642f086171ccd356607580691b7239c4021840300fd1ea671486171c4d1e2e00281c50aee358c2168dc90f1515de0028def001a15dc8d2847b1c3e178472f478b81d6118c06b800d00d21a2c1178215030203ec30a8425231248147058dcb01220b7435b461588c600146f7806909ce024406586df0fc61bd428585e11c1a18546e6450b80d2374430a8e1489cf118c0348e211bfe370404982dd01964884935422f800a37bc6f08de9231248a20e2c0db01ae10b40028def001a1a2c2858215030200dc0838deb038a08a42b5822f08f61d441a1c3ef01d6118c034877d1c4236d40488043237d08be216850b042a071406d868b01ae00340c080370452089c16b856b1bd60fbc0758463000a01a46b1822f1b1e024406586db0dbe1fcc3f186c70ee64bfa117c3c3090a00146b1868b01ae003428581811bd603ec10a80eb08c601a4117809101961b6c36f87f30fc61e2c3b986f509ce04bc6e7422f8d16035c006850b030237ac0758463000a358c3be821501f608bc71241c58d16035c006818101f608540028def0c8618dc17e834308f607143a8c1a71ba2373428fc5e11b8107166f580eb08c600146f780690a3e175c04880cb0dbe1f8c37a81c500d215e46e8861585ba04ba28fc3c30c6e18fc2d080eb08c61df4706850f8a1e37321a1c2150c8618dc17e83c30c7e168434580d7001a06046f580fb007247740c180eb08c600146f780691ac6121421e84410a3e0d0c6c7809101961b6c3f986d3096e092c0538d310c0e177e8fa8da48a3f0f0c31b863f0b4239bc7088dcf0af2143a1a1cdeb07de03ac0028def00d2147c2eb809101961b6c36f87f30fc61e2c3b984910c2a14046e883431c29175e71485791bfd147e1e186370c7e16846f580eb00d2147c0488d908a3f37fc6e0850f85ba3072285c0eb08c6034c0028def00d21a0c6ac8de90536485c6eb92290bbe175c23d8d631bce032c36d86df0dc21fcc3f187cb0f161dcc3a887a90c2a48ac285850f0616147c25c84b52291364606586db0dbe1fcc3f1878b0ee6139a216c005001a1a2c075842d1bba025c0c0802b1ac2001494d8ddd250201a4231847d090612047298e551ca20e146d5442d885a183a45dc697012e) (q (ReplayFast.packedGroup 6 0x4ae345830f025510b62168e4c887f11fc2d0443b800a056c6ba442d800a47220b9d277000a05cc1c3cd7f02b639021a2c6990d2a056c1bd40cb8dc2032a117c14b05f905ce0638173045e056c703422f818e05cc1c3822e8687119492f425188562baa117c06d0bba068c1178343061e078c1a2846501ea023c71b80ed01961b743fa86ff0e4e094412c92192426060c6db80ff02dd0d0e1a28e24845f1a6434b828308ba08bc18783431b460d16274815b0d32190c31b869505ea0dec17043438d16111c5758c3704ba13a471b422f9b2a3894274822e82e717740d1808f000a35c46b98d7500da03b4232830f03c6032c36e87f50dfe1c9c128825904ba096c6b28d6d012a017490980f11ace02d407f818302dd031e0b980c724ee46da063c0c70683001416c40c78c8618dc0638e0d06820bf46e682dd1c421a2c97b4341818e4c120e8c4090949031e0b981b3018d04ae2f092dc818f190c31b834105fa074406383c302560c3c1a28342825737fc6e082dd02550d0e3458bd3179617846fa4341835e05ca0e8d27702e5031e0b980dd0c1e031c7298e5924960374307850709d206cc72a40c78c6e05cc06e860f0c7e168432180c71c1a39a492a81af05fa143a063c173036605cc06e860f03a2031c71242ab8976039c930422f888e33a20e2d243014905ce00281c502e646dc11782ab05b2190c31b82fd0d160c3c1a08e0d1b9a0b745ea4341861e0f0c321863705fa1a2c1a0842d0686313428f85e105ba38521a1c3c30682146c1a1442d88fe0d168b0834389d237dc16e8e1086830c3c3458bcb17a613a42f087131cdd0aae00282ab05b335e40ad8e3c855718dc0b9863f0b4208bc8db8643038a0bf4345830f055638346e68e6924aa0b745e842ab845e05cc8db86430c6e071417e81d10a360c3c155868b06820b645e543418c6e18fc2d0868b068238542f092891c0e0dd461343418d160b746e58dd10a3e138a16cc0d301b618dc31f85a10d2e1a2c5e98bd10bc210ac70a8e63178e15c422e84591ce2014c8ad42ab800a1a2c6b88d6925b2361a117c173236e190c31b81c505fa386c6ff8dc105ba08bc1e191a5025704ac605422f8c7e18dc70f85a10bae30720b9c6430c6e071417e80050d2e05cc3788ddd1bc635ac6ea8dbb00e203dc16e822f0902037c04a82ab117508be6ea8dbb05ba49fc6f083431bcd05ce0e2822f05b201dc1e18481234a190c31b82fd0d2e05cc07b80df012a11741a08e530baa36f46cc43418d160c3c44b88c5119223046fb842b05ba383216cc6430c6e0bf493f817305b2456471e42d9a4fe1a2c18784b71bee0b647068e5f1cca0b7425d8bc885b31a2c6fb84e91c22398416e8bc90966057473541738c8618dc17e80050d1635c46b48d790a2a05ca117c6430c6e0bf400286971ae6386c7108dff1b8201c407b82dd045e120406f8095116a229c155c45d0856228a117cdc124fe387c71284bb09d22fea0e2c1c5045e46dc0a282aa83a30c3c345834503a239ba155c0050c7e18dc3458d711af235fc6c3830f0bc2313428a91a50b42138c6be422f8c1e001411781451ad508be2418005260a08bc0a28d82845f07140a284e9000a1a2c3728d7883a30c3c27484b6838b00140a28d72818f18fc31b8e1f0b42175c16c40c5818a0a4c1488e08818b47fc70d40c39c8200362748e48800b07148f08005085a0712002c1c5001a030c21f91f523da00148eb91d51b25001600281c5087e489c00680c3012e01d48ee868b06a60d5c0e880df09060bbc1a08dc3035238da061c1c5000a0034345835705de0d0490e927f045d00160e2850b000a375c15580051bb2375411b80c3231237842128341018e02fc06281c500d24b7c8ef924f0efa48ea061c43b018515de3e586ec81870aac0028dd51bb208dc0028de306820714006868b045e375c1ab82d701861c6c307860b0f5612042b58777246a37821a0c1c5068210fc216d2df244d0d0607581c5001a1a2c1a98341085a07348ee442d838a00146eb828925690d060e28341001a1a2c1a9807500d210b404b91dd030203ec0e880df08c615dc0658091012638822bbc1c5001a1a2c1ab82d700d21b7c3f186f5025e0714006868b06ae0ba40029294887f47840e2442d838a0d04006868b06ae0ba40028dda868307143218637068210fc10a842d25864a141b482f8887f03a40e2800525690d060e28341087e142e10a9256887f1a2c0e2800d06a600146ea828b251637621a0c3410877085492b81c486830aac0e28333000a37646f18dd50682118c23886e2868308dc0028de30126071400680690d16032c36f8dd70fc61c5c928835685570714002800d0c8618dc345835306ae0da494982f8838b0014006868b038a0aac6ee8e2f012e060401c83411ca610fc23e8c5c86830014155929b1bba1a2c04b800d030203ec0158037038a10b46f780930682382470d85770bc2396421d84e7035249fc72a44e780d2139c065443b88c611b46fc8e508683024c00282ab1bba1a2c04b800d0302041c6d891dd0306071421692811c5e496436487f50daa47d46cc844701450aae0e28005001a0d042bb92df0876109415591b90c3648da155c099001a1a2c30a850b23ba06042168039020e10fc21e846308f60aac30d80691c52177c6dc42ab830600146f78e371b86) (ReplayFast.packedGroup 6 0x461a3cbc08d26191e4e344916e8f231004792408180d2020203ec06900f9020e034808280ff01a403f408580d202122f3c6850bcd179634285e489db1a1c27645538c9e154a2aac64f0aa905be047816e843701b410d40a5811a0292129c09104a505c6047817082eb023c0ba43cd80de0f321e5c06f0795028604680a08863024c21843c980de0f221e8c06f07a10f3e03783ce843f01b410f422380da088a10ec06d043904de0358136826301ac098413380d604ca09ac06b026904be035812e885f024c2174433812610ca051c08d0145029e04680a685a7194416942d18ca20b4216ac65105a90b3e32882ce84af024412b4435812610d2334c64d0cd10c4e344831289e31a1c27844ef8d0e13ba18bc689062d0c5634483148cdb19343364255812209522abc64f0aad153e327854e8aa3193c2a8478b8fd61e7a3c4c7eb0f6d1c0e3fd87028e5f1fec39747078ff61c1a358c7e30d611e1e3f187968dd71f8c375477b8fe6470a355c7f30d551d8e3f9877a8ec31d8c3b047418ec61d0239ac7630e691c8e3b187228e1b1d8c38647858f621eba3bec7b10f491dce3d887888e171ec4385476f8fae1f223b6c7d70f811d9e3eb87868eab1f5c3dc46bb900a1aea3a9c8050f851d4640287bc8e6f1d543d647338eaa1e72396c7550f211cae3aa876c8e4f1eac3e644998f96126238dc7cb0f311abe3fa86ae8e2f1fd43b3470f8fea1c3a349c8030d251c4e40086928e071fe434947018ffe1a4a37fc7fd0d2518d63f086348d771f6c31a44998f26126200ec6bb00391ad635a801c8d631ac400e46af8d5e0072355c6ab00391bf60368d9a8def040c03591f68deb194494346f18d0e4b1a376c65f23451ba6293918a817b025405e40b9812a02e2113c075044d10e604c8438887b026421e422b80ea08aa114c075045108b603a822c863f1a2c18f43d980ee0f6209ec073027902de04a80b6816b025405a40bb812a02ea044c07101110c963458324863b1a2c18e46e5812e44d20bdc09702f505e604b817882ff025c0bf43db80ee0f6a1eec07707b9001600292628dc70e448b646e180ae457a36fc0051b0d1b760028d808db700146be46d5800a35d235ec0051ae51ace0028d708c2b00146b645df800a35922ebc0051ad5147e0028d788a2b00146c245078d921fd4374811e89c71cfc25bc7d70e6510ee0749258885b0de435085ff04210f7e301827e855702440d1830f055605ba1c3c32d22790d16301845885b3023c16c434380ee0f7a170c1b30a350b660ba82ab84ae1cac38042158f561d4a0e1d1e1001906063aa878482570d04006868b06d236a41a9403f8fe61bf2006c1c31c8200340e18e3c801b003410a81c3035a190c31b82f7007e1a2c04b8181018f00ac155403f801a05943218637042a070c17b817d0d2a00fc34c837b035a47d434b80c708ba04aa155c037044d094604680e504c6012c05041c3807e0034002815b1afe35e404981ad23ba06440c191f5042a00146ba8d6924d235946b3828d00d6069c02480c501421b543fa86dd06850316002825d1ae500fe01f8075001a085404b86430c6e1a2c0d68181006e4c1c113403f801a0854321863705fa001406282d90d16025c0d6818101f6477407c91f502ca05f410a8251039a031c155803f0d2e11740e18e211cd237346cf8091034e04bc23580e724490aae3458097030203ec015816502fa085434b80df08ba118c24184811ac604ac7108dcd1b3e399472f8091055504ae09582e0818f031c6e24341800a35da128c37502b60b8400286971ae235fc6b482dd085611745fc41c385c2147c2158bf905ba37fc2f08e14825710ac5fc40c785ba381a061c1fd228d00fe035806d1b7d00361a0800d1c7a10b4006c4b70c8618dc01f800d02b6051417b80c302563932061c6430c6e0bdc170927f0185003601f800d068900fe25b830f001a031c00286990d2e1a2c6ba825103860e1c52c8c25053e2bb46bb827f03d200fa1c3c00524fe14520e1c0c70d321a541bd803f004a070a128c0051aea186c6c341c384a203c404a80051aea01d434c86970d1600fc0f48d6d04fe096c05a8aed03863eb428a403f800a10ec6be80750d16089c176927f1ad2145401f8d8284a300146ba8d7f0d321a5c34582831aca09745778aed08ba0942006c6430c6e0e1c25b8507028a056c17b8e4d001a04ae0958e40801b141c0ad8e41018e01d425b85070c8618dc34c84e30d2e142c1428053028a03e40ad82f7044e07741168089012a07340e380b724fa110423183d50019142e07c82b28a0f03e428582b689c7056c2834387800a0e1c06384b70bae138a006c15b0526068c90b81d9039a144490c825925921cb43d587030f0600349578385085d17760d780de8baf19042eac15d0a1f0544253450780ea190c31b91b3028a0bda271c30f087611940028d7d09c60e1421d80051afa141c6c283ed00de0c3c14980f9242e18fc34b868b0a160abc93a82591ada158c0f092c90e521f8c3b983cb0ad6184c241851514b216a4625450b800a0dd46bb45078b12182a271c00501f21a5c3458d6508ba111c4608c370a2a06cc241927c896f00146b9815b1c3110ee2408df8818f031c1a0cddb000a056c6b540c7818e0d02216c00502b635e20b9c07100ae0222063c173018e10b430d843b1c59))))) (q (q (q (ReplayFast.packedGroup 6 0x1934381880f0fce04643358669097e39442dc8db510d520ce16887410fe219aa412c5ef10dd20862f486a0901f193437f919105a2216a1bbc8bd00660ddc4078e5b1aea20ca407c6570d12193447f85e90c06203c40d8e670e0621243f38db0903713f427b88f4901f195c3448821101e206c41285b11cca14cc3f387b50a9e112c73348ff865a0254010803304260a121bbc8ff06ee0cb471cc6010d4138ce2f58e6691ff0cb4455c095050609f43008e40912f133c25248898aa221ee3aa873e90c30c144b388970cae21843f38e65106d21861bc8861060a259c19680950f6a396c0fa887b06ea0a0a43dc5e90c02232471c88c6907f0aec1684833865a204e04a809703390de6182896706f2204c44b4815812a025c092819c902720dc32b887b03f20aec44482ce8853109c21491e2885b195c32988b086f339541828967039a1a2412c8e6906ea0dac0ad8813085a092c40a83791cb910b60198227012e3ecc7f78ffd20023ac416e842c902707340ec8812885b08dc4194379916a209432b837306f21a842f48021006610b447f884f09fa399a409c37306f20dac1ba8033044e204c4558e3d107d22ae344864d106622ac719887909f607e4440c73d0de920fe12c80210066083404a8e6311021a842ff883f013e3db47ac82dd1ee538f61258e3c9ce31f9c39d86f4902b025404b825f04b63d82409c259004200cc1068227012a2054407881303f23974731830f1eca097481748898e821fc47324881910207e41008848910320c40fd8888907f20fc0fc88809cdf195c733c64d1ccd39b629985509cd7092c4af4e6981aa02641ab800c9ccf4a64732c5bf0cd138f671e88249cc740947dd82dd202d39862da85509cbf10ac2764e5d812a025c7ad8fe904ba3faa72dc09506ea09f272bc5b510a1395606a8031027916062c0864a9ca71c043aa854e9ca321a426388629c9f39341414e398a6638e2726c0cd056d39060108033042538fe2f585f511fd38f60b489209c771a243814e398b62154271bcfa5030a3e32714c7411c5138ce2f888b49c630af43ef4e2f808201fc96687969c5b03341594e298fe219a2713c05f0171389604882892539388e0f4822898970e246254e2181f20dd41574e1f8206079270ec0f91c3706c406f4e1981f2385e0d980de9c2b0fec86b4e1189020f72707d0a9219a06c41b6834e9b9f17cc6e74e0d8b62155c705d1450cd1382629985549c07025c8c14dff888e110c7a44dfba53244ca6fcc2a322a937de31186c30fd937d639986d09b073f847f1856f1f89095e0208447014505be0d0810302dd003e23885e1052a039c22380a30da61c943b184310866003c00d8d8302d6095a6f9c7850e2537be028811e9bd703f40818f3a9bd33ab42f08ea683cb01ac0f24de78aba084a6f2c0650079378e0f0825f258137862a18ddf8cc6192a6eec5670bfe180405e4ddb8512078412d8252836b06d4086813c9b8311e46e04dd986660c7218dc35306362f2213bc27701e602e26ebd1910eb537561a482c30639374651e8a3f0b6a2eea51ec5bf0b6228f26e7c5310aa1373629891cc9b971a943504dc9875e12b26e3c5f30fed37162528dc38c8a15826e0c39107b136fe32887009b7b19e431c85629b770aec3a082ce9b7313cc2924d918bda36426dbc3b9095536d61d984ac9b671c043b785e69b6316c43344daf8fce19aa6d6c129095536ae2a0853f00793696959835c9b4704942534269854609a26cfc3290d41367634986250cd5366e3fb82bd24ba0c5a6ccc3270d41365e94c86669b270af418b4d91812602446c34d8fa53219aa6c3c5330bcd36160368777247e472c92080130439360e04984710ef5360604a80f101bd35fe011820c9afb0e24202917c8c6b15fc3b686349af3017c05b4d77861e0d1a6bac061042535ce6ba81a11ae535d66ba8fb5035240326bac1a7034606ac7db4d73834a068c7ee4d718796369c0404d6d9ada3bc414d8efc826f01ac25d879f22f604da6b6c28f051a3c5a6b5c04707d20f2c6d3807e9ad3014c05b4d6781a6183a6b2c0f71ac701648ae4d5f81ce013422680a4882f015c20b80888b2300e4084810b068616362c685910c950e561ca83930c953566048829323c934be8e8821c98bb03e41b682ae9897101c1ec4c2780820fec226807f184b4b340514bd183760da4175834e97930d4c1aa832b11352f1e27986fe8bbb01cc2ee4aed852a49024aac36d056d22ee18781a302dd228e1aa889b8586460a0dfc1bf1f5920161bf83c8820b041409e480389061842400c47f06851ffe23f917c8ffb00fc0b84313857a0c4a3fdc44d01451fe60c2811e8feb0b3c39d875906b51c660988719044509ee09891790d6909e613d82790d411fce1c4917c8fd700ec1e047e382621f8690886e68fb712ec09b47d78aee1ad23e6c38906851f2e0c1811e8f931aec39c42818902037a13ec2810d3e09f23e1c5f30e051f068b8855485f7028417d86d68f7b1b2c04247b98aba083a3dbc6d70dd6047a3d8c6930ec20d721c7c38f071a192a3d7c05d04f6115c05c42fb8d9601f2155c18501fe0aaa179c2f30c7a0bea273c07509cd071604681c48f5b01b444d422180da0882356c06f0d590aae14982aa8f57024496447a981d646f23d2c0931c711e7e23792388f3b023496747998b46) (ReplayFast.packedGroup 6 0x80416a915b90f6155a89ac291248944ae20090c2a24301dc0388f0307d63c1a88fc34f1e1d429690086bca1230f8c780508f8c520b42846c7e70e7620fa7ddc07700ea3eec842508788024122826c4010806446a422c23710893a4e1f58e92a03b14cc2f685509fc714f42b14edf9fc63b7a7ffc5d30ba214f42b34f738a62153a2cfc73b05a9166e2cf86390b353a3e2ae8f729c3f15741388210900f201c3bd4d718c0602cc230490f8342387a475c7e711d31cec167437786ee19b246cc2010bf6155a469c7b70145202e40581e491a32104781489d80ee01c478183ed1e15226600d80071ae10c6e26c831a90ff011c03f83a30e2e1b2242dc5fb10b521de03b887707de0fec7d4487780ee01c474883e31d1d21061f783fb21a520f633083011a5d20e603b80711e5e0fbc88c431b9ffe0c6c03b807500e2007c0168f2f211a44641f78839046608ec875904d224a0c0c46c8212907301dc038883910890c6e03b80710636211442084c1107320e420d83af091620f218dc07700ea01cc18d86a523320c147ff90710cfa43847ea865f11390c6e43b866101b201d4039830305e60be418d916290ef01dc038801f005a234c43f84210b9617241098877115a22640fe80cf056e01dc03990331f7a2276259890e8feb0aec3fa487f91a6033c03b8071003e00b4475821310fe0fac2008ec504620adc77a487f91d6234443f889d11d20aec0fe82cf0e763ee63ac892d854e0d8a475c07700e223643c8889d043223ac32f8fb691b3171446c848f125935ae2598fb891cb0dfc6b548d38cca033c03b807500e601c400f802d11ca10842e58213056e40748438e991da212cc4695087a03a119c7dd807500e603ac8438fb90966132c38d8572a10f01d4039823d008a3efc03f84b30d9a1c6c265501d80ee01d40388ed71f8f407411e905e91cb3eec06d80d900ee01d44728513210d239606d80d900ea01cc47284b30a263f1a7ddc07700ea01c41f584011dad23662e285cb1f75226644c8219054e236244cc2a7113122b64568219127d21de43b82191115416611882331ded409643d82cea02f0dfc1d0492d9152086449650018d921c5c1d048d3854e234a487c90f114a08644204fff81b6036428c4ffd9ffa423c843856d21213ff67fe911f0ade44827fec5710af2449a7fdc0db00ee01d432f8fe98c1e167a6cfc68b1b3d3f8e1188efa9fc3033c15b4fc9846e08cc8164fbb913a08644754fb780ee01d47d9c53d0b393eb603b80711e063e9611b90a89ee7007c01682128ae71b343ba83ef0ae51ab6356821c8eaf1d5c1ae4f6d8c8a19240f94f6586520c7a7b0c37f07ca0f227adc9ef098627fa792c29904391da63b4877e87b312041ec4f1788aa3bf61c584389d5b03fc0c281709cd707c41134e6386561a820bac4e902e9397603581a92539396e1cc864a9ca30a441114e3d822204f2709c0ef011137561938dd49be701d4114803301bd1c16382818c9b331a2c6cc48af8bf222ba48cc6a722fd244626a919c916b18c416948b18a66153a457c39f0b6e153a446c5b1111a1d542a886270c6219a48cf82d2911b1cfc3f682d30c5219a2440c60b23bd217e29e885e90f31a6c230483b8c0e14e42f2466f8662180c0598282874f0e9c1db803c885b017c05e42cd90ae20ec21682cd116219bc45788811b9e07f443c4881907610b4166866f115e17cc45888b50d4a1ed43e88825065a0dcc06a835706f60a74311466f904a1a941968e691c7115663288880859b255c46782c106e6209441d842d0d4a00cc1138689065a39a406b80cd012a00d4018865b04322234300860d0cde0a141668d2f0cfa157420b85cb0ab20f6432584931222181c29c8e130c6924464778ed320d20fa4835488d84320dcc216888d0cdf035c3068373119e20ec2168033044e395406a803506860d5c6f9866f1222257c48c860720b524467e1908120ee41ec30384b31221246604b830f20de24647d884b31fe937ce04b90591ff60c3c83f488d8d4a34bc33e84d50b9d10b641d88cf104a0cb41b980d7012a37cc2e686010c1a0a0c142829d03ea10b2418d04f20da178483a442d8066089c2168951116e21444ac82190c0e41d2216c42d0cd21f9c3f6873b0e421bd443c888d225620c26f9c83b06e637cc42680d7109e183430390f49be720ec1b980d7013237cc84d90e90c1a253c2f090f49be720ec1b980d70c1a00cc1138df3116a43d23e9c7890fa522d630388b49be7086483948ed92a216bc428483b907623b42df85ab109923b641d88570b460dcc2e085af12a223b42709166907720ec32f89671b6316fc42b483b8b4620946f985b10b7e16f44248db1107537ce1b985a31a5e209442885b50b82251c4788db18c0214f495e4d758cbe34be352867a91ff0464169486f8dfe464416748698d4a219e26c867c883f0ecc20f48659a5e0202430cfc920ba0b748524825919e209443a81d310560dcc49581691cd6025c7ff485f8b8e158242dc1fb0aad209648c81cd06e6035c06a80970a262094803892b02d220aa412c92b0a0224f2408c033044d203e6f9852486f310ac89643778fce1cec94843739cd20c144b3837910c20ddc42f81cd10220dcc41782c10cae1a2440788690d4e208443384f71ccd203e04c809509f6203c2f4882508ba2192407c51d0cae)) (q (ReplayFast.packedGroup 6 0x6a409b4d77852635da2c8c4810b2138962f98e249d1f191c192419581fe0652704c04b230d1fe603687f882eb06940ba47fb81ce1fea613c0e7184d1eae14987aa8f4b11c43d2479f80de1e7a3cec0410f3921162328844837306e40bd48698bda3822275c30510d106ee0dd84ea907717ac41d4dcf8b4a373a3cbc0e30f2d2296345817f0072476c06e84e5036e0032403c1b91149160e2c188069c27014c7094e698d1639a273ec5790d59364e04780911b25398608c84aa9ca3194434487009c6f046416a4e2583fa3982710c69b1c3f129431d867c9c1f18ec33c4de78fa2188a6b4c1e90455332e323859c94f303a435648998c920be2356c8990d5929de0f18e50932343a487a85e1213525ae2f585f50be633d24b4ce37201522a62d988a892ab333c3038cd0926b198c29e859691af16ac2df8a788f33235c3cc479191ae1e4479848d787de4132461c8a9199616fc53b48a98b8216f455842fb80820bea3e9c5f30aae1f4c31148a5822a469a077c0ef1ad12276325838f10ef151401e48458702110c217483986ae0d5440ec3272305202e2c383d885f7038c17d47e39f8e08dc3f148099012202c4c281fd1321202e0fc81fb134920264b4897b040225aa403c6390c7e19140f8c1f1045110ee15d914882f315e479240678876019c0bc83ef00e601c41f58ea88f97064c05b47378e2a0872033c0670877134c21d452ba5824b6c712406782f20fbc033450d8976143415a406780ce05e41b0c4b31229019e1b081790e6e01c41f184671e3620242958807101603f40388067025e1adc379808d0126000c8e78e831e5211543e5480780e203b4403480b81b603640d4851b107114ae038817906c21cdc07e84670a5601d476d80d905ae0b741aa8f12901301d40388edb0516201e8ac8ef68a5701d40388edb00ce0dd41b58ef71e260a2c07682dd034e1adc17f880886c305e439b807300e2007c01683611d3e03f41f18467113a3c0429581a90976202c77788070092013c73e8e1f1d85201e03883610e6e01cc74f80fd224205e4233852b035212ec4058eef100e1bcc8e7807100e63a7c07e80751da60364067811f0306134c0ed836d05e63bfc16e88a4901701c40398e9f00ea3b4c14580ed101514ae1b080710a564482403c36100e205e4890873700e63a7c07e82b50a573c24293843b891e24e21b0c3ef02f10c660398162856b06a425d813082f301dc18c887710820c6403b887702f2100c871417980ee21dc18c807520d6007c01680eb02f21b1c97e8de7207d05e643b83190e6e01cc03b8fd101fa0f8446180eb06c2149c87081a908d22114199852b00e21b6c067801f242200fc09782d7087642a4707836d06120ad4350817906560ca480280b502de06147c2443b80ee01d48358067046e0a2c4034361863221dc03b873700e63f44075807520d6019c1b090e1035211a445490a9103a0a2c21d88070d8d22a643b83190e6e01cc03b8fd101fa03ac1b090e1035211a442280cf12a9211603980771fa201d4835806705e6433414b82dd10121ada1b0c87700ee01cc7e888c30b4612fc03a906b09fe0c6c2478935108a0d8419982dd05e622a21b0c077215243341b688d706c24acc3364845863201dc43b848f00ea211483548c38e6e01cc43b80710232058a43bc31900ee21dc0af912b02be0f8446187370632010c03b8e2101fa3a4c7d68fbb046e0a2c21d86c70d9247c48e78e8f210e077c10e856b0f960ee42e747cb819e007c3e580b69f5b01dc8264e9380ee4134074804307c201dc7dd823708761b24929870f1d1e421c74984011f213a4e0ef802f003e3a4c1318441040e151c1e04e9380ee02948c3825d204d388603b807308023f7a461c31900ee057c461490585460d8a15ac0cf005e007c15a86030c020f02461c40107f6443a43bc3751fc1207603b80751f5a41aa3f1c23320650c6603880770e6e3c0c18c87e28ff302440f186ae8fc701dc0388e9300e201dc06c802b0fc63a043fc8eb5032605ea3fcc07100ee01cc75281190fc63a0425f80fd0db6036c067801f034204c437991ef0ff202dc05a8603103a241425681691e2e230c78f832902ea1a84791852922d11fe6038807700e63a9407e81a102621bcc8e791ef0fc63a0406d8183023e05c4028804f1e323b1478b8f1f09d23c8c06787af00e201dc36d80db01b2066c35085290a251f8e038807700e63a9407e87f91d6a06843f181948ff30124038807700e63a9407e80d9005605ec0c1811f0dce1bac90886d7026202fc0508ee904b209747108ef4863301c403b80731d4a21dc79084b123663c8a0cac0490ff105e606c802b032a0c640bc51b381b6036428d487789a621da8d4c63b094d468e2b08fa98c8a12aa43bc07100ee3c0c0398ea510ee3a4e0af8f2090ef12c426084c5063624d239bcfa90e6e01dc038887721223c0a43bc7371d2621da7d4c3fb1f513a4e0ac8e92a30f098c0524fa980ee1cdc1f790d31d2605647d4517f8a7a15828b7c7ed0cd91cde749815f0e6d45b6125912e9f430cac0bd4e8d8e820b5239bce9300ee01c42518e8d07de3e82286c6fb0e6e14328b1c6550cd54586334919f05a13a4e8b080771d260fbc2008faa9d2701dc0388e931d2145860a9912180ee44841f7840121bd457e0f187ac9bc70a446f1515d8bf6) (ReplayFast.packedGroup 6 0xe6415d85610ace168c0fa925a83db07b410643998c8a0e62904cb3d19264ba490486850ca217c434987410656493c9aa934f18254d56342868b0d521a842ff843d072e0e2c8478d44a4130cac345934719264ba4904535385860cac18e5209805e0a8c9a7935326aa0464094879906660a8c2f8832b084a1cc43e3826d1076026c18e82c924124c0c69f85ff22fd4d562f893552322493c609535585461cc49a5826d0c920b2404d84ab077e48229a9c7f518254d4626c931aa69f0b0c195831d05464624212833325be470c1af87590f8a4d3641d8d3ea6970a8c195875b26930c74199835ea68f1aa435093458bfe4c0a9a1c6871a694d062709164a67f07e4927533d8cae48c299dc7030eb20d8a99cc5f716914cde3249182a2e708048b951218766448299ac4fb09f227a2999c5f716954cc61c5843ca65b17d42fb8b18a64f350c69a9327169617dc3438651084a4cb2997c657183d4cb6389877d225a346a995c4ab094a046425f9026a653130c68d532789e634d2984c65524610e661dc84ab0bfe00bc32385410732460c272810701ba4c240bd5325872e0e641c584ab094a046425f93250bd2409e81386250c5a20ca992c5670ac207d42d193209a1f451c3f3863111d1223659c8d3b040216c42fb888d02324c941cd8d0ea64b08042d885f71c1a23648eac6292049343e25684bf1a1e475432a8631228d4c8e02d80b4a643167c336531f89f213cc672531d89f613cc4fc531b824a12b298ccb4b0bf6353a65ac4c3098e32d298bc49509d94bce10092f29a4b08040fe8a2099cf339c27a84f319e1339e69284f919cd22d68c888b4a62b0494255531388aa12b2988c20125414c3e33185450c95281610081fd145127ee4fd8d2509ee28124fdc4f309f627ea986cb8f09ea2e9a97bc6450c764bda985cbad09e62ed2984c0991b5a00f41c58461032e12aa983d307134613dc5d3530789e613ec4d050278c9a409a981d30309e613e46744c07981a13cc60353058c9a363a981ccf309ea349a980d30118f213d4643530189e613e463b52ff8caa342297ec63305a54bee27989769967131c65952f98ca6195468c49cb939213cc4e552f7844a1682904c32b241248626cbc64d1b2d4bd61998320a11f193437f9191094a12ac25f8119211e48c2979c6ff05a746443c482d31cc21552978c39b1c154bbe8a28666a5d7046441f52e9967a07e455552e589f22802813d2310dfe18a481352e18ca633f296ec4c51a154b660fc8aa2a5af13145ce52d183f628ea93ac5ed24e939861cd8e60a59f0aec8ea52cd89ae129a961d2c309f213ec4f252c989f213ec4e252c789fa25e2961cceb09fa27fa44ec66311394af62f78cd8a5674acc67992b589fa281a959c4f909f627aa958cd3d255f13e467c52a7a54e2e3c27e89a2a54f13e427d899ca547019403084aaa54319446dd529b8d160b0c330864aa52b18f42ce522f89e648ba360c6c10cd14a4e16183249c1717b470588b0a51b07f43fa4a1b840207f450d5225a44a199a945d17111614a063a09280a5131e243ad52878be21c4a6d7c2bb0fba36ba942c1fb228d4a0631482cea4ff0614228527d840248aa93ac5f115f1228e0bd88a3064149c6328886ea4df07f4515526b8ea21f922d3c5310ca6169a934c2bb0cb61aea8cdc3332335498e43d82d4a4bf0b0c33182f8a4b30804913d2272265495e10082bb11d619aa731c68b1cc5495602e80bca4a30804927c2bb059d396e1cb8e5a9d1b3a34349524b8bda492a926c5f10bde2b1a6ddcdbb0d2533d667a85fb0bf22c6267acb410bfa33d2925c5f10bde2c5a922c05d016d490e43d82d2a47719544f952398e1a1d841948323063a0594199818d06be026c14e8282a46f17bc2f68cea99ef17bc2f68cf6a46b07d4142519fa33e199a918c6511b1d378634582c31bc1228e0bd88a2a45f0aec24a9148a45b06b40d88320a4571a1429985ed245345c42a85227857623aa912c7e70f4244b2910c0d309c9487e94882d105762f3a90ecd232437130c6835219813244c425284a70716482e091803ca41302641c584a3007a05dc0ce52058cae300a900c0dd06a936b61dd8daca3ff0cb46e551f78c9a193c5dd48f3898e1314687406780ce23ca7ffcfff0ad147d626b919ca3d7195474f51c98be647228f3c11905a1036e19982e2805f00bc06d51e58d461a828f0c5f31a29477e14e83629b0f17b46c351dd8382037a06dc0db09c9476e34285390ca61f748e64e318d12194471851d98762217a8eac8eb0cd947462d88622a39b1f9c33451c98b623eb26d9c7030dfe1f9c8c8908f0cd118be3178db2a387171429e91c2a38f14c42d285f31ca545fe2e2917ea38b171441e82270b35470e32f85968f33464416a47398e720b3a2cfc59f0fcd1e463cc8790818716e406151bf86c64acc3344e159c2a3c1a8dec2d523221e8a8ddc027042546e62d89146a36f0ab4143457d878a15f28c3c667225719545d25121891e3342870c3b10acd426e0328460a11b42348994da59b4a44ca843c3bd209b082c2b35027a3220b42802c1ad01bd36ce3428db29fc317cc3494fc78fce199a384c70905a9366e3448d9a9f7717cc6a64fada53219b27c2c65716bd3c963428bc29d3f130c6c74e938be617ac5dc4d59834635622b9c0eb0ae522362f9888c826f))) (q (q (ReplayFast.packedGroup 6 0x4d0c37f87f72322465493e8bad0de22e9293ec64f0402493c9d586f11a36300c93e86610606168c2d9867f09c232da9d5c64f1a6a302c93e86610606168c2d9867f09c232f29d4cc8d190a4e5e279939686bf00bc98c835f005e4d0c64c8bbd168a34b4279865127431c0c44dc75912090d7e01793a10c9e0cac1af889b06660c7c32493a7824a4bd626c84a691370cac44d934325ea4e9c15d93a90eb20d729d4c64f0e761c0c16784f304022cca9d3c64f18162ba42798df8a5eb193c9a18bdf191a321464f82bb0cba13cc24a853322910d7e9a1832b16f62b5498582a30e061d6497a835ea74b07f49cf53198bd64c629d1c1f915594e862f69318a5171a14945539fa49e21ec736539d8d0e1a14597539ba04a39b29ccc6870d0a34a29a5c78926954e5e8a586f08aff14e432d8607043215fa925c3af23cd396e23e8e5b09c90a0603b828090df08044374cf5a49633d29cac395068548ae327922aa50f1a1494353938d861d729c8c5bf14894e3e212845894cb0a8c1508a64a71b473c3b8538b8d0e1a14672516789c20c148b3538980be06729c3c1f915414e161d38560a7070c0c33f538185d20c729bfc1530cf94df6215883aa6f70d5418f47cf8546188a3a8c7510f9d299e5338af7054e2882533c2a30542299a9bcc6851aad493623d84388e530aec3ef46b183c21ac439492c0972b14f42b2462f88561144290825f0c5e13b2568d24d172a2b429bbc6870d0a348a6efc53d1bbd4d0e3429342a6eb36743a082cf0c5a18a46c75373a6e617bc2f88b14a6e733bc2fe8b38a6e318b416743bd8bfe02bc1de8460a6df0a84133536d8576195c171536b853e0d6a9b4c095013211729b3d32d0639065e32b8653183900be017819707660ee49b2cbb526c7122c2478b7ca6c304949afc1cb1c4e06729aed35d098e13045d1535d970e2dfe2618b7ea6b72eac2618b9aa6b3048c25553578cae365a0cbd351032d370e252869b1b854d3e5d685011749065e0928196a30f2e9c5c7913b1761065e0cb91e7095a12fc0178bb526722f14792920b0c9a1c0c3f39187269b16f42df8a32a68f19347d64197832e4d160e686a8972b17f45ca533989f213cc5c65337812e0c82999c32b265a00f40bb9182a65b0b24165803ca657473c96947df8ca21f7a993c32b2305322e343868519154c963438685181136763f88d9ca59f13e42798bee97fb195432b8bfca2431fdc8ca913a91d713641828680805f00bc335c5eb266500be475802f07720ecc981866b19d2121c65e466b8ca2448496783b3077219ac28084950982453c65852cf876633442608d1aa2431944407866b89160ee466e402f8cd600bc981912126a234da890d2090ca24b3c407c6870a02203a017c02f231d19ae890866b07724c0c32886850dfe1fa41d98e9f0772122c65885bd0cd93a7e26184c7196d19ae890866b2606482474f92cf8916337274fc685261119ae2ff802f08be19940cb86a9259e448434286510dfe1fa474f86550cd53a7e33281970d52245405780950bfe482474f8dd50ac2168c9028d96a59f02bc04a85ff241213cc4938e9f1baa4a3c2b08c0b03ea168c9675121a24234d427993430ca21bfc3f4932509163402992c6650bfe065c3548dd5265e19aa98dc5eb26714ba62e2867ea4331a94376520b8bd64cb2904c4bf2635479e09284d70959476625f84aca38b124c31991e691d723ac1dc912d8766423e6798489198d23ae6a18b3d0be21a14693802f0ca20cac4758d451a2212548c7930319e61c0434987f708561dbc3a0919509e220ec0b28d3f0a7a17142b281f523060ae416748eb9a4e00bc19588eb260633cc59e8d430d0a19442f887f7232a4cac2498649227605948c148eb8cca24e449e85ff032e117c35480af1baa3a7c609928f0576195c0fa88eb0cd53a7e32285410a7e482c2554de783f20b3a6e2c493094919ae3358669097e168c6e24de1844a372e2ce8599082312048be43998bfe47620cbc5ff1cc500be0178399032e10f401d802709b248621ccc4111b9600bc195868b084a2d3459984f31bc237545748657073210f401d8027243212fc6f3866a87332ccc21285ff07720e642b085a30cd2379e3f387a1225a2caa6f0cb4d0d521a842ff9325087910466e59189264e1a1432884250be237840cb841108fa470c981908e832f0cac34585ff07720e6435085610ce212942568461032e4cda6f0d3271b9637842f8832b0d0a19442128de70d261fdc3a09195238a44b469b8c0b0cae3a7a8e2d1c5087a0e5c1c584ab023220fc60151c5865617fc1dc83990ace07d49278c029bcf13cc9818d3725d2302a6f0c5f123120cac3428651084a37546f092df2386379c847c7010fee1dbc8ca883b1a6244b468c4de7a312470c2f8842509e64c0c6468d310bfe0ee41cc82a30c0e20ec2b087c50b46379a6f0cdd50be20cac34286510d16109435486a10bfe10f41cb838b1bc24d1c380876f211e20ec6aa4dcb967a4c9c9048dd523120cac34286510d1610942f893450e021dbc9a78dcb0bfe104421e847d007647149a6534f8ca21a1437f87e90d261d046a28c130cae0aec6c782d10cd212fc08c85bd1b6a331a8f3d1e709554d16993920906561a2c9a793451b954d5660284f517e14d3e99392091baa0cac6a2930318264ba632b85ff0772) (ReplayFast.packedGroup 6 0x42b411b906e917703fc45d92d51aed47566318335184147260bb8149022d468633182c70c95461e021807ea2df17f41364fc994aa297c19a8a6e997f32fc7618fc92035456e0fc86f4858f0b141634bb380ea2eca8a5c64d23b5418e59e8b330a022caa65fd14b197d0b1e163803c9dbb456c83182431db9456e11c823b1df1453e837904104663c1a8a5c23d04623b4a890c939124e140448a4dad9e1642c411b90729b3b44c401e8123094d366e0ce81c1234d350632482f49a6719446cd4cbfa0ba3f2477741098212042c3254c09839647725fdc1b106a52e865d0905d04763bba5dcc2bd05762f325d9c07301b20d4c1794bb18caa2a5a3fac3350fe92e8611c82431da52d3e10c8b4e970f33442628d1a8aab124c2aa4b31a2b60b3a457c533115d06661d7919d095a126c598869b03321182598c52d033245ac22d42fb84c60bea590c63b09492c46856861b21dd24ce24d893187521292491c1cf005d22360a8841a90df03441aa47c98a661792347c6550d8115f6331859886bf181c2be42cb8cbe1a8c26d91a08187342c262835e805f030c01782cb1a790d7e9258cbe8597030c1af802f059635343e4868f09e634a23e4c4c31a291a3e01780c305963454017835f01860b2c6a6865517724e6498c92308597030c01782cb09e634b2165c0c3005e0b2c2f88b4485970b2c34280c3005e0b4c68b45b785761a3c99e45558232129a169c64d23d50b2e01780c306be3542061c35f0186192415c82c905960b0c16987c91762350459c8c1104020b3c3a087f10cae24cc49892270cd212fc2db84a7094a155466147c9818619243e4888d10de14cc34282d301860b0c327892315be2cb46d784951641248e10092271825223643782d3176521be1af8d4505a7030c32482d30f9312fc6d142d385a6030c16187c910de22342798c0924b22cba446c0c305a61f2443782c3057200bc98c864f1b3a1d041678201273a4822437c7c905a6030c324835f27522d249bc8d3309e64c2a3e4c2d317851a3e25f8bfb094d155609483a500790b4e0e682d30a6617b434280c305860ae4324864f0aaa1a3c27987c9174212fc26184c716211f2632792f28aab0b4c06182c306be1f242aa84f326b62dcc5ac91330fe220ce15183c68f932b2c56484c322dd155616980c305860d7c41985550f9121a6327886e85a70d7c43485330bda1a1406182c30c9e0b4c5738b290cba48bc59842d386be21a429985ed0d0a030c16582c905721924327820105a61bfc27989251246339c6d6803d07524c52434c35f170e2eaa317c4f519dd030e434862f01860d7c6a0802f1119371634284f522412fee08c87de944347542a848778c8a126c6e540c397f621a431785ed0a6621dc59086550186288243bcbfb0a6617b4434862f0402472468845438a8621da5fdc62f06be35125d3c39b1b8921a63178bb117f621a4317864f0d0a17b45ce8ba7092a13145c1924b261a4c9c0b2914b230d203e32b880e97f718bc5d888690c5e2ece5668b9d0caa4b425c5c3a9095521a6317835f176518be317914f26522e2a317c5ed229e2e2c26384c3097e18bc5fd84f30d0e193c4348b118d0e0cac58191e7024a492c9b084a716220594249912090d317b425f864f04021bfc8c8878905aa21a48dcc11917812e2e5c5862f17f6453c01791b8a4134cf457251b989e61a1c8dc8b2726324c228dcc64f0bf64d4a5c5c62f17f6453c2f684f30d0e46e42f68b8aa3734c245954ba18d0e4c2499e8ada9717193c9a9480f8a6617b4942462fa29e203c2618ac91742453c4078bfb06be155629985ed098613cc343864f26ba4824925839b250e1bfc5c587730efa1e243178554901f2f0c5fd85ed09e6193c4078ba4a2df13cc5648abf0a0244cc3f787850a491f267c285ed09e61a1c3e44dfba2de15425fdd14f005e4c645d68add9a6a3424299865501862a82419d35b1bf51a3e5fd868f2756193c8dc8b2f15ba2c7c29982bb098636bc4198493023216c497884aaa3734eac100921d0a6646e2812d02510d148769d58c09243a495a5fdd3ab17f64e7458f84c324612fee6fd84c3243a2fec3429310a617193c10086ff0f12464416a82cf023218c498584aaa29f4eb4993816506be13cc34393a90c9e1fdc8ca86f11a392f061cd84ac970f0d7c3278bc11746140424a914f172e492c2478b86a75b0d7c69b4e6d8bda39b29d5c6550cae2fea942c5b925094ea62fd85ed169137ee2fd864f1bf64d4e10093749bf73c946fd8b58a2df1d548b74d8f9b1e19b2295c2890a554b462f68a3b25a216e47364daf8cae36ba8e4c5b10caa451a8a2c64f239139b63338d8fa28a39b23e4c64f1b1d0d7e3e4835f005e34f23e4c35f0f92350a968c20125a11f269a98dd50a661a141af864f1a4e1f2459e5289a5120d6a9a9c35f27524d4c1998c93167a2ed4151853306b61d643da8e2515554ea659e8d270a661a1432787c9982634445da82010576125432e87c9249d4e5e54184f5153149f63c48dcea4df0804937435fa4fa0d7a9a5c2bb0cba1e2a93ec4eb0c764e9a937d26f15a90d7e017931924fa00bc9a1835f02ca345c69686f109e61df4389865117794c2e1cd8554a4fb193c1af816526864ea493e8b2b272e2cca93ed27d09e64c2c69a820126a24e9c299839b0c924d2c2aa527d8c9e)) (q (ReplayFast.packedGroup 6 0xcc1098097129a233c42b889503fa3abc1878ebe918f025c4634e57812e0ca419048c7864e0c82435c103026e3bb241bc09504fa20dc2da894310d6092c4634837909e4ebc12588369093395c4a3482f9cf23afc1318ee2903b212440e882f1bc7035c06a851a914b0c3c787482f812e3ad404c93f8903b025c75a8ee901323c7c06b80d50b46197c40e867b0d46183c28c8f27114a4fda40ec095019a008401985a3103a20f41098ec5105e213615b827c905f02547408ee904be48bc417823f1de9207632f856b0066025c2d182270b3a191c426881d06e5213601982271dae00849f98ee9046a21349249134909b3ba40f180971d6a025474080d504be378c3d58309223d212642685a58b4a16bc42453f9914a24929fbc5e112414fd6793856f1dad21364268021006608a476b823527e7084c76253f181ae183a9f7c4d51b914fb62ff85609f530ee47d4928ea7d71a142f784fd0e054e962f693a4a5df4bbc458505f8d2231262dc905e937f26fc62484fb137926fe27b84f3137d321e4fe84fb1a4d272e4e584fb09ee321a98fc68b1899348e27c84fd137d18be98f862f1a45413630083bf209903ce14280f3016d4fa62a08209251d4c7698e8a0309ee348a9f3c6850bd64c129f2c2bf02360b429f1c4fb0e0547462f991d0a7c3052417b53df8f6a23a647486310aa54f7607e8132843f077c119821ea7b7195c714924ea5b328ec5d781fb1599349669292d9166938362f98e0ca7b318c416753718be6155c3dd874126e245d29ebc5f31441369e6d39360a11317ec84453d5851608723b2d1e90ec94f4e0d39208a7a303ac984535d8be617d466c528b8bda4a2a028c05126b90bf633182fc862f0af41258316a3f70cd48fd835a872f0e5c2725089840228823f5c0250fd5417e0fe8a20a04314f47b8c5ff0772158276fc6010ac522761dc84a48b5b120c70c42c7858e22721afc5ad06bd3b367b88edf1d993dc67b88237046640ea7b8d021047a419212ad08920be09547b84ea580d201ac0378ea4a79b00ec019802d004a0cac9b34769870210c43b483a2a22f018c2524e5f892a397a29ac6571cc9006e13180e50036002438a92530e1e0284704820709fa17cc29a839d1ca543362ff8568a11743342b890669a8318ec6a04e7d88ea39f232dc65b04320b8a841d083208a42c41189072a107420c11f823520b9420e8168239203535266a490830ada422a6a4c5710ade445a55bd3cd1a922ac42d28ab6947f2ac451f820114514f3e0fc81fb17754f362df85b10b562ab29e5d3cb16ba07e457053cb83fa07ec55f41ed80ae07b26a4c5b50b5e35229e4c81101bd4f1e1218084a78b011403f53c3806a0f02098c1030261229679184e91e3d175e45285d6a78312cc26453bf870a11b41e553bd808201fa584c5f70be62c220dec1bd1c794eee01193ba862b0b0418a473785221cda9ddc03907814706048828904b647029dcd24311b14ede83582dd21991b6639586d8a76b015c109820d276718042b047478a7a1d1a1c8c47907220d0a6c2cd850796005400d87aca763113c1364d0fa59618422c1c5831c46159a3fcc38b2499182623b860885cf01ac03682e68e6f1fe439b4a219a1e189c5104d0f9a1e19a26dcc5011b7136be3288dae9f5b44c425241ff83fe1bd267bc4f70e052a2632684fd1f59136e35184db0cf11d363a684ee94f30a2c53c47838bd617d4544443399ee35342fc8cfe814f0e14236806f0126068416d92d30302491c929842f258205a405342558bc20a3c238844704aa097400480070862094c96d878284ab111c12e85e1051e03b4238800f014a1b4c392876304aa05a42194dd380d2374a9d7c09504fa20ba625c58b18954eb60d484b124113d862398f60a757119c2598f60a6c311b41c283c886e304340dc436786e20d9c35047db83521f6a9aec37f07ca0e82890d35d0eb124e6074808090bf0ecc300885e924f1dd48bc81308637249c4b191210635249e48a89390986458c3f78785224236e4493535d8e924d72378c1690de14b3609292cca5d74bac254535d857a0c529adc07500e6191c31c82f8a6a71a2415e86baa6731cec34482bd238a1aea994ced30af23c0a171c2c1066a0b8a993c07700ea01cc33192870c8e0bf2988c6011f52159a986c3b310bd4c2e2ca82288ae7119c2b947c98bda1f22475c6a511d5421e3019086916317b4458528f8bfe4a3a704c0e51c11495e3009256a3ef19448fb51398cc244e221dc651087510a60498428a5db0a6c97646b780d61ada984c3fb008e01fa487c08f121d4bce27a86fe8a4b13ec29251b78bd617d467f40a9815246da22fc0950132117a978cd1b1a86140469a4bc98656025c06a8bc9266d4b5699c930ca5a314fc1d685608b27164c32552878cc61672942c5ef24b313e416952578a8208242b151d5835a469a852d1d5194105de01e81770641177e0d8937a84cf092c13340c58daa03142ef509784b60d6a814c6870d12313a7bfc3ad093612aa7bbcf77189213d461c4f7789e613e461b4f679ece425c7bf825f206d3d9e7b3825b04c63dda7b3cf6704ba40a230ac6d5001a429430a522f819a0aba8ebc33516bd031606291d68ff701343fd4d7f806e35fa90ec43d0a7e0e2c2b3520981fa04c28f5c3970871477626984aca3b719142b34d779e0e) (q (ReplayFast.packedGroup 6 0x3d0a453c15b1e8922961f783eb109e39ca44ac1451e7121d61768f44872f11ec1cb487185d23d12435c38507023d2c7a488658812016242bc09122bd213e7a7884382c23d1241cc0ed053208dc1f78e7c906f000c0098864905f18847a946cf8d9e3ce2415c1471e8916167a2814f8296053c73983f31e9d16062c285809017101c4054827a6d6375c6f3482587c60fbc78d481d993a317c19a8c1c9023306c64c833518b5203657f8ae9066a2bc23b4c5950459184e19486128e23110c3b445778aee1c423eac0e31c5d1dfe24083428d7300641e44235846a411483982331e1508d635c823b046a3b0a35cd01b04823b4a309c323036e0c72237cba11b5909365ad8adf0402303211fcecd047e09342378ecd047e0934760460d988e300c19a8c848b4b28c450d8a68847f3b3411f8241046a3b42237c2391d790f9e07b805980b202221b9c5ef1b8900a66d8802886d7183c49a42cd8d121a144644255a266464c897424f8496026404a8097013e3dd47af842b02d223220e8c4cf1b69022e04588f709e623d2045c4f509f2246a01ac4cf094d00a6014824f006a24042458936806b00a404c809508b6463c1d789470b6623c2014c08b01ae00d4014834281cb025434d869d050900a606b8035011645f490c80d50dda025434d85a309aa4fc432f867f0d3a022c06b8029019a00840198303056e4f241418599041a215c43a864506d60744072424f8116035c01a896722fa0b2c1a1409d8bee37e2045c09d019a259c127837301160adc455408b90ae095412780cd055e090412180690132025404580210066025c10682cd205a40d47f590331ec6408c11482ed05d211b41c283f501c615ac7de902f0796068414986b886e7095433085a30d3a1f5212ac25510ad0dae06682b704990b36066802100660b3212ac02901aa035c06693c9049e0084019835504aa395c166c2af041a093212acde3049e00a406a80d7019a4f2411d825506aa026404b82cd1fde415482884e9118a235419a88a6859b093c01480d501ae03349e4823b04aa395404b83551ae601a404c809501160b347fb8ff51eba3ec47f9846f07ea038c25d82930d724d82166ce55049e03541aa823b0052035c06693c90132204483c8fc320ee13a425d890684ab03541aa809720ae41f44088ff8849f168c41e824f06e635d4166424f81aa168c41e8097118e20e431e881c849b08ec1218241203108463008918813b0934127809d0422168c4768661231a168c41b80d70c1a0954190c5ff26d10956019822904aa24bc24588fc84ab09541908ee084ab0dac04c8d49012a025c2b7856d04aa3fd21b5c36b0ade15b4829436ba14215c482d43218ae23c9a127c24d049e027214fc09705860c8a127c0cd0b460adc41e88ec849b027410885a327e224d204ec5a30b4a0274716809d049a025c2d1824f059a395c191836907ce18f46978950849f393404e424d819a008404482b70b46459c476409d8b46027412680d5019a0084044835522ce259a126c24d013a035404b85a306aa20e41f3863d12a20dac697424d813a00cc2d1822701aa025c421883881cb0254053c82f014e39dc12d8e7a814f097412f8ec0813b084404c80950116025c2d18825053e184c40688b712b2236c41383211caa232c41583351d663b9c73f8f111de23a84126824b049e039423683850342040c05380cb23c610ac903809d02e10c8604b83210efe1a7c3c948278422256434288db116e00cc04b85a312a208ac427886b11960c941908e571122191c34f832b10e2158c41385f1124a07d427b8dba90d720ac19a85711da9213e6bd85711add184e108829f1092255c1f3c0d70c2600cc11583e727e9212606b860f238520ae04b8ee9114a3ad21f3c57107cd1e4e8da8fe2853f2124435884f012a22f419a829f10ea180413e8283112a07d4198882b0f2605a4495429f866a257c1259095053e215a427c5a3119e025c1908e570d3e1a74427486b904a2382427c0cd004200cc04484e1041a36f2424c8251092236a412c095118e2094300832d0505212642888b70b460d6442788cb066a2122427c02901aa035c06693c91cd2025c1928e57060e192431e81ed210521261ac802901aa035c06693c90b4616944a8830721151696066802901aa035c9e4860f0b35084610885a51091210e31e8cca8eff025c1928e8f2529169606b80d5005203349e488430b461dfc2d248438cbe1692108c2110b46212441bc661019a008404484e12705084610885a58b4a255a40ec3051a5d0f9e06b861107cd204618788ce87cf00cc11580991db20f9c770856d129d1e066f48e9a87cf3b3c2f08ee08423035404b821107ce18f4331883887cf378c1f382110ad6207406a8099012e168c9f885970c8e20e416b878110223cac25d88430b6a2432408c0971022178479b879f1d75204604b886b1d611e0642785b512851dfe06b8fe887cf378c1f3821101ae035401885a3027a198c1778fe887cf15ac40e8099012a025c74a8e751d563a9c2748473034a0e14408842f0efe1e0491f920707a20f2c75684af07ce3a1475484a31d45204604c8ea7012a111c73a42119092168c108865f01ae20447f4479f8342040c25d89270f3d084632f80cd012a008401980970b4620f494983030cf61a6c34e82b70506084441b8ee70042) (ReplayFast.packedGroup 6 0x53c7a180391b1a0d0c2c688b6825f031c79c80fb025d053e0158031002a3582087c0371235043604283e122f9031e0bc80c71e9a00e427240c783023d2c0d28f5508e2043c018802b002a05e406f80e1029e3d1c0638f3f021a3cec06480fb00720d0c2b581750df506060d28f55018e3cfc2bc8180834b05e43074181821e00c4015801502f2037c07080c71e7e032423688a7114a1ab4739417580da023c0d2822101960b5c9038357061205d2087c031005600540bc80df029e3d1c0878f550c363d0c7a282eb06d221ba087c031018e3cfc0bc82391ea604440878d8d0b0218420bcc14f1e8e031c79f806d021a3cec047810f019203ec6c48d8b01a6118c1e68f4102f23d2c14d8f55090611f47a88f4d034a13a445283850196490416d9207247e06040ba817103764d8421a842f062215d42bd81c68537186c7a18f4517a20da419182ae82f305e40638f3f079a3d040f1846301a6053c7a3806d021a3cec04780c901f611fc23c84811ea23d347aa81a509d2178416d82d903020c243d2886b1ce608dc7a28bd11e8505e67a0810d1e7605e47a5847f08f212047a88f4d241a3d520bcc0c71e7e0f347a081e308c601b40868f3b011e032407d8d891b1605e47aa848308fa3d447a681a509d222941c280cb24820b6c3d69207247e06042ba857b02ea05c49b08435085e0c440e3c4b50bb60f5a0bcc1e308c6043479d80c902f215e438e88570ef206940dd8f51070a11ec7a641bb88c616141e5414f821a3cec07d814f0376481c0e3848308fa3d447a68175061e3d020e3c14f079a043479d80c71e7e044408780311b1a071c2b5858d0b023d2c7a982391e82068c064803910ae11b42728f4c8473005411c823b1e86238473941c78c22053a0ddc14f079a043479d81a3018e3cfc036808f0222043c0648d8d0196119c2328f4b1e9a16341c8414f879a3d540e3810d1e76023c06481a3018e3cfc036829b05b6060401c814f1ea206ec2bc856f1e963d4c1c883db1e9a101c27488451e91053e14d803910023d2c7a280c71e7e15e4036810d1e76023c06481a324821b2c91f814b029e0bb4739429b88ea11c447841c79eaa15ac0ddc10d1e76068c0638f3f00da03247a081e303761eac7a28259029639cc2358857046635fc79e41bb811e032492392d308ea11c47a591891e99031e43a80c6826f00e448640c986ea00dc113837501923d5414d81c681930dd407d80370b261204241847d1e963d447a680c904560b5c45281371e7212ec3ed917b26c104de01b8375019208ac177892f1e8d03262c984811e9611f47a6838509063d441ba80c901f600e4011802b006236342b585891ea60fb41e5877123de04dc184932d02ea163c08a8f3a826f164c2b5847d1e9a120c7a884811e960dd407d80151e820a4c7a3835703760b5c09b8f388b270dd40158031006e005406f88fd0451163e2c785928df7146c7a8437586ea3cfa23bc1a910563ce21fac03b06860e443bf83db1e9a3d5423f8f5108c623dc205840f080e3d3c7398f491bfe14841c087a90f1a356c21885e11e810fc616292f7261d0f46235829b2481090611b8938833f3d1c46792ba802b005423483f4802b0f3400a8f3f033e06bc0d681b104823ce21e6c0eb03dd0dd61488f4085db01fc00483ca84c30f8c40242419e8e3cec6f5829705ba24da10ac6fb0e661322074c0e903df229c7394015835e229c00a41c790e23d1a09ac58b0451005679c80151ce501ee20180eb08d2374a00ac1b11e8e06cc7a881ad1e76005403d8227079a0b5c7aa86f708ee0a6c37c8927042a03a44a3407b83623d1c0d68f3b002a037406c80d51b12362c0f781e91e7a3d04192830f039230240e38a5b12de295c27d818f0e1a1c2c349875f04c228648ef827c802b229c0cf8e73002a388c1168f3d04823d0416b82ed1eaa024414a8f3911ea03ac0d68deb0d6d005600a81af1e7100561f88f530b123d542c58f4b08ea39cc03d801507e901ee73980d1044e07a479e823d1e860adc7398f45047a0dd47a140159e9612ec7aa856b033e0b5c09a86fb0ef2250c1e8807b002a006449286b687e339cc06882431e8a455c7a143cd845216249858f4b07e2089c09d8f39079a12ec1fac1b31ea10f36113813b1e723d4c16b82290ad6067c09a86fb22f21de436688431ce60fd4041800907990fc611485891ea64c2c7a5822705ae15ac0cf8f4f07e204ec79c84b3026a1bec3bc8467079d090679e824123a63d4a4a3d2ed1e85250e25d83ce926f023c35b492f85263d02493c103011e067c2734925852a3d0248dc2d7044d24362ca877e920f12cc0af8f4e8e3311941c084308027069c03582dd00224904930926d002e088a008c01100261c62480c2ef1e8d23f62c48f5301f222aa47bc6171ea523d6232846711e33d341c88f4a918f12ec46348ed83523ce40a28045808a39ca417c0f71e86103c41748e180e203dc06f48db81223d0244ac4af11b50bb61198f4505da3cfa1c7c38f1bc9213e14580ed090611f47a88f4d0126119c03788a5109e48fc92081a9112901164528f4301da08f402280810d8e47a446a8f55090611f47a88f4d26c212ec2578f3911b705247a748d58c363d0a467c3691e89231e09e8f38918b11ac7aa48bda2fa034c04448b78c363d52427d361112a12cc42748ab8c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac4124137826e0fdc2008f18826f04dc887459389a21a8c296458f8cda1f9c3da87e90c9a409c730825a8b1b135c6da4585a71e13b22c0c4d91c1e4e9a2bfc575005d15ee26c87448aeb180c73145138cbe1e4c7d944e789f61bfa111c2990445138621187cd084112e61818204896b049c1da84a888ef08940f9447589a244e4082ce3d020a129a238c3a5094910d62698da2885f37dc33444178a7a4a3a15fc6031b3d098e2fb86fe84a30cd46d242058b924d02036c5f726dd012e6aa86071aad006e11881df00da098c025808d0e2a006c929870f0d5e09447048205057e13f42fa811b0fbd0fd62f685fb15f50f6604f84fd228209b21ebc09124e50f362d7857e8797498c6e743c983fa498c712437589f626221b4c1f105f10d5e15383c68623078c39b430b8ab6173a17bc65705df193495442ed83fa0b6a051c68905821f72026c04d07421b6405142db8ca21c0434987550e820b6a175c5fb04021ed439d82dba7b2154216cc2bd16610abe1ca917c817703c405d429b8d4e3662144c33518e5097e06680d503b5096e37f862b0a9d09062fc85ef1a9d08ee083817a8473041c0d6c1ad02f5088602d80b6843b19448aa421b89c2198433f41ef877612aa0f2c62b228d071e0fe8aa08377118422e838b09c906967d0831c833f026423d8e16808b01147c08f6b04b63dea0c0c69b0d3e0dea0bcc6170c3643220bac5f31a79053e31d864905ed04de41283fb1e41004e03a8012826b18042b341158c7646aa089c73d267d04361dc908e81d307f455540c98c0600ba063c6470c720bd2060c46903561dea041c45526610116022909904be40ea022c26304ba40aa001c10d1e86000c30d8d671ea90056293810e802707a41c74003808a3d2c009800308fe11dc7a84003802601147a580770226000c79c81a7034206a47a38f3b1ea2025c0df88b68007044c0638f3f114e39cc11b8003002a04f416b80830d8e47c437e8f40810701147a588a71ce6044c0638f3f046e03a404180851e920f843f9401380263d02034c3e10dc5004e00980451e96044c0638f3f0516229c739823701d201a40488857248215ac36580831e920e2406083d9116d03064538e730226031c79f83e10181020e02383fb0105004e2348f510226031c79f828b01d2229c73982371056004c7a380451e9601dc23584651eaa3d3404c81be808b031c79f88a71ce6044c11b828b08ce03a41f786ad0ad620e47aa83c3008a1842063c113053a031c4558f52818f044c0638589116d031e0638f4b02260a7400a88d5045203246f940c78b16031a089cf43021b45647a240818c0e2aea022cf4b1e7e020479e8045116d0206145806f079a118c0698003002a186c7aa847d09063d347a88093070a22940868d85253a1dec920857123961b1c91f8f530792231c25782d71e9e020420b8e72821b06a479c88a7112a39cc9b087790da20212022c29d109e0112064c29d1eaa11f47a684831ea222941c2809303ba01bc1e68463000600546c48d8b042e07a479e8f410512096c476929d248214ac31092db247e376c1e483cb0bc6231c25c84b5097618d479c830b1201031e1fa8134818308dc07487bc80273ce40d386ce80230e24405400381823d2c23380c11e96000c79f88a5006200ac0098f5500223d442d68f43018e229c7398a790ad6200a063c0131eaa000c79f80111ea200ac01888a70b5a39cc11b8f428027186c7a1810d018e3ce40018f3f079a03240608f4b0af2004a086c0c11e96031c79c89071e89000e0f780c71e720f3406480fb006e000c27381a71e8e00dc086410f88f645a2001c0c11e960fbc0088f510072005404980031e9a01fc23d84390da2144c220872d0a3a1242008c3cd01823d2c07d80c71e7200440d484bb0192245c93040118022043c79f4011818e3ce400882dd022a3d1a008c0c11e96044c7aa8579018e3ce40d484bb019203ec1e6801124c1045608a8f43002a0b5c0ba8f448027004c0cf4113818e3ce40d480c11e9612ec06480fb079a079401c8112822b031c79c81a901823d2c25d80c901f603a446d81e48227024c7a6847d09c904364388226818304dc73981150ad6044c0638f39019200e40158031029e3cfc16e8f47018202fc0d48f5108fe38747a08f4303c608dc10e91f10d8e0432060c0c71e72044c0a78f3f1e8a0b747a382d7002a03047a1817586d20d52060c1371ce6030408a856b019200e40748237116e12048be83e1106e1d3a0a7c10f022504de09b8115005600c400a83d5105e037a09bc039004622f2060c1ef0182045408982d7006e089c79f823b1ea6161c46240c1826e03042318039021904de08a86c723e211ac7aa81370b0e3cfc7a9823b022a15ac89a8f40822b00e41a180c71e72032407d846308fe11e47a88f4d0352024c1e681e5079a031c79c806b08c611fc7a881a9019211e47a680930ef61b1c01c84b107b63d3c202840d1e924c247394113822611fc7a880c71e72118c0d483cd01f6032423c8f4d01261ada089c039022645f2003c07f000e088a089c3e1022645e436688a71ce6045479f814f1e8603a498493c71e92312c7a9413788d604dc7aa4115914e39cc08991790d9a1be48e583e1019204bc0a78f4281030454040412f846e090408ac0070435044e0638f39025e068479d8113022a) (ReplayFast.packedGroup 6 0xbca50ec39b12c747146d7495f840228721e0c95f0781256e5bf8b8285e7477c179495389e62e024a4cb8309f22df24a2c3310166366a425c3311095210e3228649108523b632a82ee803f007c476490d803e243208bc01f022d235600f88d480c3007c0304715803e1c52163c01f058d226600f88988e9b007c3a6419f803e067a1c7c01f071d24fe00f8e1a9263007c8d0491d803e36aa48ac01f1f59242e00f936691f7007c9e445ad803e16b20bbc01f02ed23e600f933291bb007c6ce48db803e4cb21d3c01f074d22e600f8e18915b007c70e488f803e36020dfc01f037d037e00f80de807b007c01e488b803e44c23c9c5b50f2522161ad829d0cdd220e19a835c8e7307f429882bb24d21ce2430d0891609214e82f87929097180c0598284908f1a1466840bd817a10b402d84aa906b027c6d0482d85462872411c90527261c3a40fc687229915f600f8095007a44c44984539844a15f21afc53906bd201615d868f823245822d0d0df20de15e487743618bf2136a18dc5eb268d007e00f831a85fb12348f142dd9f363a2c1198f96803f076400f40cf84663efa03bd18d09a246a203ac6070e1d019e2d5806680e718048a94071a21a42042b8910080570cd484b912e803f214c01588dd054e16fc00f895300ce256a015c2dd00560c0c4b140678ca6201200fc0670056198c00f85c71f6d007e16e802b00e60c0c46e801f128a211c2df82a70d821954485401f91ba214c153885305ba00ac039830311ba007c44781fd06b61d64016c7b50e764f64712401f80ea01c406782b7005a007c1098853047e168c46e885300e617cc624868f110501ce42988dd054e01d4015866300ee01cc19982fd0c8e16843028067264e171c2d182dd06060d844478885110617cc40f4361805601dc0398333005a007c03393270b8e084c06782b7063613744a481fd20663ef41b09036903f1954217402b8056019a402c5eb0c0e10ba26dc68725e5107e46d8fdc8633135c20f40d985762012015c2dd10c2245416e815301b2033c0ed815f1b920744015882311f624fc425891d09fa16d43438793111500ae48a82dd02a6036406781db254a192445c815f1b920744478839b0c7600ac0bd830709b6168c06782b700ea20b43ac87b5106a3dcc40f8319110a23e442388ad09fa19447008702906b17cc2fa88f8905b2374482836306ba0a9c1998335105a3d9441a4915839e0c6a430c3070b923fea18cc8dd054e211a179c3310166180c14340bf817e01fa16ec2dd00ce036406784d7063204940ed42dd922a295c32a806709ba21848d982dd00ee01cc7e88fd3095e3f5216ec07300ea0bcc16e88b890c32374033886101b201d4039833306aa0d4c1ae85db24be1d6c25287e907662adc3344a5790c2258a16eca5700ee01d49db82dd096641ba52bc07314ae3f3c25990ce90c301d403988610bb64d6c94d8bb294af01dc03a807314ad296e32f867c90c3033c15b88dd01b201d403983551172214c153886094af4edc7ec4a1989763f9a4e8c23d1db5262646d8fda92bf018c9c449578c9e471a4a8c6530cae293a18cc0710631253e247848b185525368168677206d251e2ff83b92345250e2e583b309aa370c33c457b8cc215ea3a8c3cd0ea2188a49cc0f502ba016425649378c7613548d541e98a8207a42b14797888e1e5a497c0550111249e69292d8924b05a4699491b8bc242aa486c0972009241e9a78bb49187241c2d888c2920f22a446185b514f5240602b817291fb11ec8f548f786520c7247ac655240923c626784ac91db44c425548e1a17212cc85a48db91b612ec25890fa91b743f4259910680af015c71148c78c8a12a202bc8c703d2015c11448d58e2a12a202bc05711a9231e46381e900ae084c29e93b4822f191408b48d583d247ca467ca29054629b2463c05703d20ecc10948c5836614b245ec4f9258d0c963448c62834b069419248bb896204c239bc737138122de2808cb6915739c433348a7a22a427c2f09110914b49bc52081fb241d22661a8932d26f52256932824890eb12bc2588fd890e3180c230486ba7522d0c2f88d4c90af07d437a484f88fa3bf2421c2af0b4120e644e8645251d1eb60b287ac906f135c6e442ed8b6a0bb2417c6870d122d8a415c1690e891d5e32785f31c75196e3ab865a904b193c94541bb8d3e06ea405c2a72519201632b91608fb719346d947cf871212920b9c0f502e51f2e01093c28f7b171c7f147ada2420d723d5c5eb17851e962f68c488f2717cc176474da4ae4e1218ac74d06291cde39b89d08ebf068c0d08fda8a87475c5b54117822e150a3a7cc3909f626ea3a2c33506291cf62d88a208e6f0cd44db43698c8e0da214bc2bd03fa1b62149c2970526413a38ec4c716a51c6632e8c208e2b0484093803c858f04e4163470f8bee1f3a133c5f104cd1c3627a8e5e81530cbc0544199899e06620c6c4fb03191c2e2218718896b135c25a421b8606086a130c46704c103168f680c48dfb038c9de4239895e3d820c8c191047116766ae859c82ef0cac0bb46fb865a0a1236cc5ed27351b3e32893748d6f068c45d46af8bda4e7a356c651269518d6162930e8c571b8c22e461181e235e22f1c0f10f950186030919682630684098436f80be0e2c22a83c086cb0d941b786a08bb718ec44c4137826e)) (q (ReplayFast.packedGroup 6 0x8a41b542d38d361a7413f41398aca04e41b586650b460b4c6e845658aca168c09c836b0ee616fc2d882d31ba51dce26783af03d237222d5c9e509fa32922b2c1390b7e0dac6d885b1022a19342d182d3149a30bc557897b0e5216dc6e187f70e2604642498a85232a1dcc4788a9b073610ac93f913a85a7133c0e883b303d30544211413982722f0c2f58685150e366495385bf14760b4c51b41398b7e16ac1b581150b4607a46548d9912fa04e44bb41e99952168c1b583b30a7a15940fa839910be482c2df8dbd06d60ecc2df81150b4629fc52581e9154d29fe1b585bf0b1a046432686cf05aa130c8c88a7f1a5e2a3a654c11506d616c455a85bf1952376c9cc8dc31499376e2d885eb1a9d32a608a836b0b622ad42df896b155e2a8c3428ca89b3317fc6cc4dbd873225ca55acdbd258525de1d98a4f156a07a634281e892e7376c4bb89729bc313cc4f1497789ea25da6edc4fd09ee2a020f4c64d0d264cf415d8741097e07a41674dd78cae4f9a6decdbd134a13ec5d74dbd9366135c6e48119211a36f47ad49b3981a13ec4d94dc3a67a12fc6e187289ba725ec27e8a84950f16c42df8a870b6216fc6e989f71545374e08a88f50b6237169f38d4e9b8704646e44dbd89f6347e27b8d1e93ef13cc27d89f688e3135c25384d708e21c526d6d2371a7536963229359123926d68b68c54935b26b42f789b49b432c7427c8b3c9b3b489c5ba4cc998fe0cd46204c09981213ec27e8bf0917b22f454184fb12e532e665c8ae10bda2b9265cc5f10bf6305a1fac3f524ea325262fc5f11a9d30264d684f91361280e99a8a02950f3324551497d92fa13f454348d789fa4b921b5c36b11ad01861dc806094e713d427c8d208f9f367413f436b805216f41b587cf0c02168c92b853d1dbe4b44826888b1b4207d49a68a7318bd03c6078828294e7489c2df8a7286d730242de85a3184640841b58da49813073c6d6436b86d6302465c4da59b4a195c2de8a75108e16fc53993049b5b168c2de8c232042274c6d64db382324a926d6c5bd1b4a2c3c2de8b890b7a211c3268a750d261d0499f8a7c9b4b16f462f4cfb99f62c042f78b0c99f717c42fe8cac99c305a418b49e593ee13d44f24ca589ee338258bcb1709f22cd261dcc5109f230ea62fc115272129d62f585f716191f3e33288c28ad3092c12a455f8d121a1457743ab87564fb21b5c4f909e616f465242f9875a36920f4c1f51b7501862d185ff128e43340918060827317ac2fa8cfa82571a146a941159996168c095813911ae07441d984cf112e36ec08a8649084624040a0815505f104e6665812b09a614f401485a303d20dac2c683b3112e049c09c888a86d7180429e85a314ea1f3c2af9279095907a601485a3261a4b442b4836b03d207b64458da08273089462f412b9b5a04ac46b8ccb027205542c641399b5a36cc09588d7199624041d984d7027204548d681ed0b1a05042ed4dbb8aca1914252474d8c021d326d6cccb0256235c1d985a31b5936ce66585a30256235c1d985650c8a135c25241398b46180410581390ac136c63428aba9b57194c5a348d78b7a235a095cccb02560ecc2d18dab1b5b135c2114dab8b4614f42b28663120235ce7d98c5b0b31015e02b85648257332c29e86630052168c095860124ae3b7c2b092d10772372c6d28901087a35ca53ac53d0cc600a42d18563172a1a5c1df83ad1bc21072095cdab0b46332c53a8dad01ba157c0fa85ff0d3e17a429e86631afe46bc6e5822524f2083402e84ad097e4d0c0958d9b1b6636c49a64db38b7a2d4a6d8c64d0dfe1fa42ac9163188d36b68d7836a825737540954dab9996168c5ca83ad199629d42d18b950d2e14f433180291b9608946d2c53d077e10721b5d17d06d507a629e866303d214e42408fb294eb332c2d18fe30a7a15840328663041a46bc53a4da18e2a4a922b4c023077e01842b44a7583d2372a030c5a325a200a42b086450c7e18e403042298766479a09cc0290b4608a409c891c94e729cc2618a749b3b491414142298c8e08a22b4c0290b4615a42b183bf123908a631c822905f1366601485a325a20ee44a385610a821c52114c1e90451363606980dd03b5362e1d288dc996b32d46614d89830a40526c2c80909f6249a095c02f1145031609580c49b0305a41b94d7b89f22ed220ec88b1261015e02b841c845f08bc17a40b1816211826b9c00d05d20d026b7cd61094e12941d487149ac3126c4458715077612b23e7c6631b964a1c24d87ce9abb445c253406180c212aa665c5b11995041e083817e9a93120c06f43d98bfa0f62697c5f509b5349627c924b1509332e2df8ab29993130c5484ca985a62a4262fc6630b324a1c62dc3d50c1d30be2df85eb155d2df627d8b8293a72df44e989d49857334c611cccd171217cc6248a7c97af30bc27c8c2a87830f040598a7a8513312c5eb8c4b0512308a625cc33066a2faa604c4f5194d2f4627d82ee8e0b1c142784bb3873604648ec4ba19116129a5bec4f709fa32924e9c4f513a526e64dc84fb185d2d4e5a984fd09f6329a5a9c9d709f2274a598c5f30bd63322582c5f50be632a2578c1850f3929ee253849d1b3529e630d8f0c879314c41e44a339466111c2218f82946743542268f8692bf257c51943c1894e12b424e849b23aa0f0252bd24f03ea) (ReplayFast.packedGroup 6 0x18bc17740a389ce028c0e786570a9b2f4c9f344e78146134c32b8101027219a43f3873b0f6a1f9434286650c9a17b429992ef1cda0fd42aa839b05721294256849b024a271c1bc82f7060e0ac440490ad09ee0a8c5654379824a0ca470188af0e29028e08081390d0a139c98c82f701460de455a8c230cae19a43f88761091e241459a437981461a1408084e7263204e417b802f06f2492c6118a87091e2cd2051c4e70272272c09c802f0145139e32b81390cd21fa4342864d0a9a27fc7498baf173e25dc27389a492ef195c33487e70f4225dc64449ff8cae040409c86690fce1cec41f81190a9a1a1450e8de9106e308c2f586572462123c19ecd1f13fd04b619e812d05c9287632b86690fce1cec3f887610d0a295c2f592b12461153632b86690fce1cec34292ef0a9a28749839144943b195c73681f50d0a19a43f3873b25de15341cd87b51096479c611848f1bed272e34286570bda39b46c282f681471a142f680a305ed271e34282f70cae19a43f387b50fca19341fa8a1d0582265c27b8b628aab20fc2aa8dae93372df44cd47fd9386007498387fc9387270c6598d0a9387131466649718cae19a43f38971003a4a9c3fe49718c9a3d6c5c88dc319d6130c66c47fd8d0a17b417b4379987615a458b40a38cae19a43f3864d0a664bbc50e839b262a124c0518b6509e62d8a080c10113960de4332830702722bbc26986850cae193433487e70fd21cec4e189c70bd60bbc4b884c50ff925c615890ad12e217fc1dc846124f638524b8c5eb12e22dcc15084f715e9271e57784d30cae19a43f389c3174e2db42628b71138e370c63a4ba786424fa46b0889c96db195c33487e90fce19342f58b6d16e64fac27b8c7696e7271426d89c896db17ac342935695df163408c86850cae19a43f3873b0bd62dcc1774adf8856114243ec93910f9270e39d8b6d1386493c6e181f510723192517c391083521f626984a702c612740e4813c8d770ca4457410193960de408043f58d0a14cc2a78ba70d75040609c83f50cae134c0808119095a0e6c7058c8318da2b7c26293e68203195c33487e70e761a143268101107e17b44cc8aef0e050fd632b81390cd21f9c39d84d30d0a1934517811910fa0fd43818b73907e2664577c4f716e528be33487e7106e12b41cd8e0b16ee27346e18c7a90fb195c33487e70e76046443e810106522bbc517487d8cae19a43f3873b09a6046409381011c1628bc1cd82bb15de129443e88af1115319e3428dd296c317ac38149cb86f204e44e5865715ef1a14579c5eb05dd22be16491830c2608ea3fecb7115e64cfc5314379839e0de22c2c7fd0dcd0de632b81390b0a32041bc91cc8b0b04e432b8b61115e04942c28c6b15ee3ea40fa8d9c95ef122463c45858272195c33387e70f42049457b83b90bfe3ea498a81f50926489c5b98b710a02161257bc48f0d0a319c9428c64915f04e432b86670fce1cec3da8b611ba231ac647901d115e07d463c884b15ed374609c865716c232262478c2296c33f1c1bcd1e707361ed43d088b1249608a463d8c8f19060de464446b58d0a29fa24cc97b23721f6a1c1c6570d0a0bba080c83f16ed007632b86690fce1cec41f93db009e1f943a182bb05ce1f14342864d0bda14cc6c88e0b03ee040417b87dd27ca370c27b83830d6a007424c872b098a0e823ebc5eb05ed040602786690fce1f14342864d0a66364470581f70fba04041c187d71bdd036e3248dd1042e036c47b4aef85762d82517c6690fce1a1432685331c161f741cd8a2e8057493c09c802b0d824cfc577402b944e00ac52e4aaf8be62aba6ffc1fd249d32e65268a17211228b24d9c66d0fd21a143268ddb268e26cc6ff8a4b197225b26ffc5330bda07f46fd4df983ea04647d446c18cae493c360823126d908ae01d822a94c30a84579497192e24fac5304a2f8926225a094ca1522da28ba091c129024624726fbcb83115e2e3a65cc4fb268d286e50d85a503f62b0a542c1390c9a32e438189b3150a42246ed4df39672121c58c4ca9a4a232a26f5c4f709ea27aa5bac48f162926d601789b516792d861608b6095ef2dd49288af69bd304e4961896b05ed2e464d293eb172120ee9538702888b111441d4de58be217bc56c4de383ea212a6f0c4f905ed376e4ca84e716b5374e2f893e29ba33db444549e197fe422456d49639bc227822a6d227073615344b1439387b60e4c2524dc38ca24faa6dec65126a51c6632a871883cb18940f245398a8a14e21d5c53f07552e2e24d8b8a8b0b13cc2c24d998ca24ce212dc64f04b5349627d92388a27171428941e58d1a0792097c28b025d332e32892688ab31a242ac490ba66e242a1afc65906bd2b5e3da864d211214cc4588adb15ae0e6c32a9338995300ac62b4c178be617ac60b4aef866a2bba50ec66d0fce1cec3da86850a6628744584b8d89ee2e32652c63b1085321e37184588c5f18bc45892b098a304e41774c2f97f213f44db4bd3941a13dc69649c1938213dc6274a07990e13cc27b8a0695bf273427b8c88951f13dc17b4a878ad2123c6284a85930e13ec56f4a7f91ea0bba4f2c4f709fa33924bed335140613f4677497b8c9a1bfc17787890c4e195432b854f17fd25de9258b9106f22ea209cc13919951dce344868517a5159627e8a0c86d7349455141398272))) (q (q (ReplayFast.packedGroup 6 0x248c12d412d803a036c1288bc3057604e432b9161023219a43f88761025a0b9c4828b4085cf04e48448b39106e123c586425b8cae04e433487e70e761d243f287430fe21d84015412d803a036c5e1825119ea096c017812c84b733d409c93db0cae19a43f887610fce1d2439d8ca902722ce458c855f1bc1094600e82511929095633487e70fd21ed412d4251803a036c57d813921122f0a0c3c0951c9d036e173801d1786036c15d865702722e9c25f91611bf2489a06dc01d04aa0b9c24b8657027219a43f287430fce1d243da8bc30576458408c87e927b607d4332864d106e187c2c784d3254a12b4249839b07761ac43ee80db1856061c17e854b1a2a315c2628250830f13dc0c387451899036e32483291c06036a2c7c6650b1e30ac4798251091e314a2c7c65702722f0c98e85f102720bdc42388f30b1e123c69d458f82724f6c0fa82bf01ca0aec32b86690fca1d0c3f387b50fd2180c12d858f073602c406d461f8272195c33487e70e7628246ff897e892f2f0c64a8657027219a43f3873b1bfe29aa173c2e70cae125c09c86690fce1cec00e8bc3107e04649ed81f5057609543f287430e921fa432684d3254a12b41cd861f077e18bc4f286b105ee38fc2fa80db19ca20ac61e46b18d0e40a449080da8c5f27a469789f88c3f195c09c86690fce1ed43f4864d0c3e27944b582fd82720bf44bd461f93d228241b089f885cf0b9c24b8657027217c630f91be85cf04e400e8bc327b607d432b86690fce1cec41f811905ce180428285f119de123c65645f1827200745e193db03ea195c33487e70e7620fc08c82e70c02141412a8a1109fa0bdc19d8d428a0b135c1d988c70acd0cee243884685fb096c9cc42e784aa007424b896b025b195c09c86690fde1e140968cef19b6130c6dc8ce4825b04b427e8a02825b195c09c86690fd2193426d8bc313f2195c09c86690fce1cec9f282f70fd2193426d883f27b6013c3f2874305760b9c3f887610fde1e143da8d0726ee34a448f84c3025a0d74292825b03ee0cec282839d05f9125e12a801d139e31f427e85f50cae04e464582ee84ab007432b8139092e19a43f387f10e761d8412a8a57178509560e78497003a17c43008657027219a43f887610fd20cc45e193db03ea47ec68085f50cca193426d931f04a917c600e8d01003a195c09c86690fd2193412084db1a69125e00e8497039e324224bc01d0916125c63e45d99f520ee49f4853b8416007a24bc01d2496123c63843118cd21f9c3da82e39bc64072160c5f1268d074627e84f51391028e21580a28203125c051cd910f92361c14a86b0803b007405184bf0aaa0404051801d0cae04e40e881cf0581074609c868503a2256c11492a70fad074626392d68203028c25f801d02724f6c0fa883902720074051810105c6195c33487e70e7620fc08c81d10cca0c1c43e42e38cae19a43f3873b107e0464188858d05c50c4632b86690fd21f9c342864d0bde4fac26d82f709f227d2171c2e3098e131466b42e39946130c653410182724f6c0fa80a3097e007441c8101014600740e784bf02721a142ec920b005e0bdc32b86690fce1cec41f93db009e0aec3f287430e921a143268da309263ddc8a587dd066a1d1489782e30a761b0407f83108bb304e425f86570cd21f9c9ed81f50c021fc43b0833123f61cec41f811905761f943a186851b4612b440a83bf01b63ddc57945778cca17422b4cf051e1a178477244e78bde2a22094ce131aca0a1a051c01d0272028c09484d3039e139c2aac5ff077212b45d3921308c1139e32b82c18cd20b043f342e5933a13d44d042c18c9a26a49f58b988253028c00e8657020204a498393e682530b041dc85ff0cae04e433487f10ec21f9c3a4872f024a3ea40fa84611ae2026c0178129054e17ac1ad826d066a2b02160c5eb0cae04e434292d505dd040e2e892568147007432b8101027219a43f887610fca1d0c3f3873b0d0a199432682bb27b620fc0fa81191f52028c26981cf254a07442aa84ad1efe10f41df81032462274c10393eb09ee206c4418c37120a036c5894207891227aa081c5d9060e439a051c01d0146375c32b81390cd21f9c39d883f02324f6c0fa8fa92565028e32b8101027219a43f3873b107e046400e93db03ea3ea42a386650306028c6eb820702061a2c01782558c021aa48a942078202195c09c86690fce1cec41f811927b607d47d485470306028c6eb869104521d243428207005e095492c89b484ab253c61c42078cae04e433487e70e7620fc08c93db03ea3ea42a381830146375c33286011eee1aa47314103986a13e462240a3a7b6195c33487e70e7620fc02782bb0fca1d0c3a48569066a1d1412a86c105ca040c0f082070aee047a00ec657027219a43f486850c9a028c27381cf003a0b0474989a50dfe13dc5d442c18cae04e433487e70e761a1441f811915e616ac41b8c23098a27bc27b8d04803b04e408080a309ce073c25f86570cd21f9c3da87e50d0a19342f68e0b003a0fd41cd82b905821294256849b0c5e0de417b87fd09ee2b2c4078a388ffb195c33487f10ec224144c2462f932e2a3c5b144e7897e195c09c86690fce1cec3f486850c9a139c4b887fd1b92046441f8e93260e1bfa273c4bf0cae04e433487e70f6a1a1409284ad0736382c4e183af0bd6) (ReplayFast.packedGroup 6 0x348c3a7495b8bee17d4575400f9f1a442484e9103201625a400748cf92b6233a4c5c5eb155d07ce0f9864a909b0254066884c92f74da444541f383e6222a4bbc7e31dae08c477a495b854e256a4b8c5b516851f5e3eb939692b70a8457e41178c8e045a490c119003d247e29a926b0799246e1c884188faf13cc27c8a80867b27dc19e40b99b3602e49af45258fae1492484c5eb1f7523be93e86fe8f83193c3e045e58c2e1792473c4c5098e2422471c6550ca6344a468c6271031231e51784588173017c05c48bf898e2c52457d183036e08ea450c31d06aa06de18e81b7230505e60bc912690ef129c31d88768c3f187c741489f835e04121cac39522ee4e5205ccd9b017203448d348838ade15b483b487d98aa324c19a8c128fdf1fbc69f48639e2a0fbc87e40f381e609fa3a2d1290e892106351867c9057440c84e85e12211206e27b84fb19bd206632792288097012c879480fa58a34b23fec6071a951fbe69885011a311f766a28d370a0234722b4c5691061027e04f916e8f3f13a479644038f3e0ffc20147d787f60fbc85f47c99d0e08c4744479f88060fdc2008f1c8f0b123c2448a828807100c1fc83fb1e611d16657848b1989187e20083ef1f21125e24b861e8be317c476947078a7a377c34b85608d831294190888a8d6b1a9452d45718d6a15bc2b890e48d6b41ac2b690748d63436c2268f8a8c5f009c1ed461fa1be0fbc78345f187de41aa201d11308063c6a2f7c5ef20b23b2411b90368bdf41844e8901e8b1f3b241f79048849f23bc47188bf10c6206412788e68ad3163c11b85688b1f424c48d90b28b0b3a5c7578ec51d8e1e7c7654555997a22dc663454b80860104001453b9dd63ccc2f08f288a4b3bcc1f18ef48933449c85185e122450d1e1a388d0892f10041f58f02868f2104848433b8132116a18dc3210772369218bccd509ee277a00fc01f1f510c4e5398ce309e633b2188c4f92569007e19083b90bfe3dfc230805d003e4fa405a80d309ca463a172c2e509fa2e3217ec2fd09fa13d44c642fd931613dc58942f385e613f427a89bc85e730dc27b89ba849b195497f84f709ea277a0e8c1d118ee13dc4e2424b935213dc5d641ff940213dc690412d92f213dc54c40db8caa130c6cb402b8bea2fd200ec01d0056307a060c1cf005600740608bf51822492c2478be881830074015848b182100ae060801d0056073c2698555185e04e447a8af68183030400e8c1a8183007409c80c101b61f9c3da812d2039030647a8139003a030401584d3039e1a4432686691c161f9c3f2839b0f6a12b425283f50c92126c1bc89c1057a2d7a060c01d027200ac2698685182e0bbc32a849916ad00ae060802b003a0bcc0ff80c100561a1409c801d0cda1f9c39d86910c9a092c12682e7862213ec27989ae854b0c847d4928f0242049c48e424d824a00bc7d481f5049a13cc5ad86f5179909365ac86f51795092e19083b90fce1cec3f493e9038a0a9438a81190a7e4a3c0fa82d51bb507fe060802b003a0bcc17380c1003a1a1409c866d0fce1f943f48a85005e092c0c181ff05f9092e34884f3180e09346c741ff8e921cec18d8b5d15c22f3c90f831703fe092c07f8313023e0ce42c2431b95ae2d6217ecbdd15ae2d42173c0c10056007409c82e705e70bcc17e8311936213dc60242fd89e613ec4d782f3a4962f8a173c69113660b9c33687f10ec21a441798311180d0bce32a82f31f0a2ffc0fa8a2085cf1a445ed8bdd09f614cc6fd8de31355063615082668183007401580c10d0a04e40c68be30732065c57942a58a764c420e2c3b91ae1030600e8685027203040e28c0d0bda2ff417741c589861ad42f68bfe818300743428139182e4d1a015c01d005603046048229038a2fc4132c48917c9071627c818f891e2f820c6c13901971a1418d40c18272007434280c11bca29fa060c139003a03040658bf109862fb2065c6850bde29fa060c2590272007401582650d0a4d1c33685ef135a1f9c3f787f117b22fc4450889f16aa1c1c3c287610a4a0d741b18469148e06ac14682a50196030497386d3031e04740e2818d17de05a41a3418f8cda1f9c38393211c12063a132c68504522f8c18d402b803a00ac12dd2cf26a904b69e58cb88057007401586850272193437f87e90cd24d1c7c284bf0931036e334865513c23e12015c5ed0bde2fca00ec12d003a195c09c8bc30cd20aec8b087e702321cec92781f51f52007409c80db0cae19a43f4802b0c9a073c4f2862e81b7036c015812d04a3134c2aa40db81b6482c09c934305ed00ae128801d01b62f0c32b81390cd21f9c39d87f10ec21f943a1874900562bec99f8a6a84a3007406d8bc30cae04e433487e70e76493c0fa82bb22c20464096802f04a23ea44be4251803a036c0968bc30cae04e433482bb22c204643f3873b249e07d4128825b05ce099409c91be85cf17a47d485051be633ea12dc657003a04e433487e70e762f0c06d812d0576458408c924f03ea0bdc12d933f0d0e2a7212dcb391f522c642c6833a84a332447d48c7d0b1a121c638412d8cae094409c80db003a2f0c15d93db22c20464096825b05ce282426984ad273234a41cd84f7263225ea173c2bb0272195c8b081190cd21f9c32690891326134c95284ad165e4e74249839b09ee1f742a5897a84b7)) (q (ReplayFast.packedGroup 6 0x1c0a081c103005d0e560e7819682072f244d983bf075a040c2af432f8d0a2e1a188c6870d0a486c9bb425b8c9a1fa446b84db1349065e09c864d032e096c97c86690fce0e549a182ef06220cba1cac0450bd2482c22283b308ed096e0cb804502724be433487f10ec2126412d83b3112e19149a1813505de0d7e1ca82fc84b7065c24c813925f20d7c12d868513560bba1afd2f90cd21fb43b687e70c9a2e1c34293eb05de274c4f9835f141d12662f484450766476c44b44458bea17ac12dccdb098a32b20cbc1390cda1f9c12d8197088a126495989a089330ecc02285e9241611de2b3884d0c8a150429f88d4888b096c09c866d0fce1f1497c85f508ee1a14222934688ef25f49a1930484b7011409c866d0fe21d840cb83b3112e191497c9343026a482c6cb825b072b24140e84197827219b43f6876d032e340466e8cfd06be32c20cbc1390cda1f9c32686bf27d6065a1b4c8f319690cbe40d896284b70bf49ce825a855b1a1468d42658bd617d466d424f892a36f2063c7e312ee3b12022c0450452031a091c645024612aa063c04512a2011405480c70692076409c82ff04ca180497c824f2399099626b91ad076614142b381270242191c31c854104ca0e540a0841a84cb191431f8368818f011405480c7097e0ecc17f858d094a04fc0a7424fa0521934959824e818f01141d9898d03b202a409c82ff09ae36ec6ea80c72566160a063c601018e04d2127d20b0e05011613284bf01521994022832f049e18047ff83bf075a0ab404a88dd006e11da022c0450cca1dcc127c265040e01143538265097e38b40f388b90a5901160e685630089081e74f8207198d01160548265097e07646ea80450a7a0b141278499094a126c38a84ac893325a430a40458cca12fc09c860b0ba236ec21680450a224cc45a590630931093e473824e88ef261c01e8edf058a1742156c601050909960e6871d04ca14f423b82ad026a35e430086fa84cb1c7433282650ee7180419682ad1ffe35e41424583a052482c6cb865325c2122c69f40c78b06031a38ec1cd0e39185629e93310c2a1d0e16282f88e3b158c23bc0a90272375481481d924164acc9a342c5858a11da2b1c601065a09fa25ac48919f909960ec920b015204e46ea92b304c9121e2b1863f0d41099681492f91b2d096e6d58d96840f13146884197840e2772054c265090e02a40e79325005604e4326825b0e060bbc3f3819710be12d2243c0a904ca00ac09c8487005e1dcc12d9347097e1c743ed81191b6a2f8a38ecb5b04521c7225acbe30cd902a605484870cae04e432686690fce1f5c25a455f91b62374445803d0946472225ac7831b621c0a072c5eb12f103064ca84f909e62c4a054c65704ca04e425a80c1090e157c40286010152487433487e50e86263c03980e513660ecc4d78657268626d2402c4bf0cae482c4d188051b69268e32b864d1cca1f9c3f4873b267e265426184c71605157e24386572686157c24589a3136b4c0c733455f84ca12d406084870272157c300921d0cae199c3f287430152263c03980e5225a26ce09a81232621157e32b86670fd2271c326920b005e157c4ca89b3162613cc73349b389f2399a4d1c5eb1a01265659684db1629263e31f800d026a3b7c1998d6326da0d04933929f0da9261e300891d015a1bea4bcc5f5187925461d9898c896b04e432b8487173235ec4a84487839e0992015c5eb0055099613283b3003a12d44d98265076625e44c693251812121c90581971ccd25e632b848704ca0ecc4c384bf136604e433487e70e7625e44d186570cd21f9c39d933f24160bf49ce82ee92f3195c09c92a712a32f0c7928af2890f261c25f8265076626344d9813912a219a43f38487131e265439d83b3027225e44d1c1350c8a4baa4c3c265076600744c384b5865a180409a86450969032e0658bc2932b291c4b68dc314a112d625a80f2931f122c51a4987827226cc4c386570cce1f9c4bc873b241626ec4de82fd273a4d1a4c6c5c71729261e905864d0cda1f9c39d898f131a26544de8ae5130e370c56c4995957e26546338bc2931f285c525896d18ce294246ac4d711a9263639d864d131a26f459c898f1b862c524c6c9a3171e4fac5e149798cae482c45e8db105dd121e51d897913922a0a132c9b3031e2f8c0c789b30272193432b86690fce09944d78487098e211c5a98702890f04e432b86690fce193440d89e284cb26d44d985f50622195c24488471ccd063e4d98265090e063c5f8448784ca26cc4c684871396123c4e249cb891e17ac65644878cae09944d98cef25664f9a132c1391366272c2438264939717d44c689b3091227164238b53267926369b189c4890f17d4243898c938b26cc4e28b8e936b26cc09c8785117a211c53885f5136927266e18aa6938f195c8cf933e938b12249b18b82937b07e499f8c090d9d26ee56892a71e4a4d1a4dad34705ee292c2638a449367076400e49b1971212245cc49af8bd617d465684c719dd26b67c282ee93570c5c26289d2934b275426289ec91af1fa43f3864d09b64fac65d84c51a0d206e9c5881b0e05111622288d6934319349c58702917f17d42fb88bf1601264e4c984c716fd265e3068289078a20724c9cb9d098a2e0a4c6c84716a64d1a228c4fd08a104f60b181af027925a607a80588e9f) (q (ReplayFast.packedGroup 6 0xa8457c460f9d8240cc1f9903684bf193c17a85570f761e243b080d518ca34bc63440d5925a20b41b140cd80421364019c49b0c7619142b185c51b96127432486410cf212b434d80130e8d008632486410c76035c0108563055e2122010c0d701aa0334320863b00420b2c35184d10cfa183c652830311f50086010803304be20549a8869f0d3a1bb44bd87ca92b303d46b1494797121bd461949438416082401e46398a9601fa118d08509623f120efc06f012611b4920401b83be006c11893d48b4b18e42d28b7703f22be249cd0b920f608dc78949378d3a1a6c8fc491b8b8a3b7a05cc4a7095a127405c42f585ea257a16fce5b05bd203e4078d16922b130c91248ef8be623ba489cdb30fbd02be057821291e717fc87048e783f6294a471c6511d19238610082bd204923762678dc891b3161c70848b983ea1f8e94780448d73119422187a888e748448f484bb08e61ae415a40cf819e1f8c45c823112ee12cc74c48b99d8a12cc74b47e38fc608f411b8d6a819f22e42598fbd019e3a7243ac8e11f95107e43a841e91af09cc15848d591aa287c1518a6291ab0a9c53045df8bbe3d92468c1b702f6460a254c88b095122e64bb90329083198442048b58fe6437a451c48916e921ee1dc90cc90a738a416a404b8c1614443ee804a887f120c21f48439322256233dc5c50cf5206e15382a3144520662a087cf112d201626a91988acf12941d68714877f180410583bf1ffd150630085410412159a3e7c645209a222a078c0f10f9d07b626981ed11160eb425247db824a0ee48ee4525990e14923d2c661071d1e0e27b8d2a8ee71dcc2a08f708ee70eac38a89468eaf0a9402247438caa2e7a39ecab70b9a40ea39cc2b11186174c81d45b9a4f6231a275d24b19cd0e3e351913685eb07f40fd8ac4850f07f4915413b8af61364330867f0b9e1a7434a869b09d64bd42568649093a16e409d8287044a1fac17a83531146072c15b866e850f1274324888b071e017c95d82868e3b2f0c0fe8bc30402289a382c19305050d26161834927c11bee7b684a48d83193c6e646478402191c8dc84868d7f0804243c64f090d191e2fd91728c73151c50d46159c2611822dcc96902c5160e48d83448acb362c48a40af815e426a24cc39d0039121e37f88b510310e760e6817c872f00ec8dd4341841e036a186d0ff0af241fa14dc4d71ac211c20bec01d0b6205f2125c3af061a225c47883972426116a0bec24b02fa0a6c2f68685140e191a125c24d02fa17b434286a7073a0afc12585ed0d0a191c4e083410cae4bfc27b89b684973e14125439d873a0a6e0be8f850bda1a14125c24b05dd05f612684870c0628440be829b1a8617cc27d858282fb4cbc630817d1a8619a427d861482fb24640be81691a69121e2a38bc3263242246248a26873b0e7493793da873b4224574412d825a13ec97d424d8a8e16c412680a303ea4f5a126c24d073a09345aa8657014607d433487e70f6a40745e1439d8b7228d2126c0a303ea17e439e8a3d0bf2028c0fa824d065d028e022839d014633e223bc8e305dd0e7605180450aca01140518639022a17d468b865527320bba1afc3b50959028e05185f308ee2e62051c0a309ea13f44fe424d89fa26a2051c639049a04541af8639022a17e4184864d211228842be825504060e749a182ef0fee19543a989f31226346c684811b01450d7e2fc835e868319a47058533093109361a08639022a121c27e82f3049a284491d8e0a868318e408a85f916d60b941a0439f84aa0e6c8ec9346849b0e6c1cf92b3057a274c126868f11e1121e2fc8c49022a40a424343418d120d02323c2550afa2ecc9a3463981b6007212ac64d04aa189c3128e528c2b1d5c3f3458391ea4d0c177457d8fb6189431691608a8b0ee436042c58a8a0b122b1c93712850f0619883c08a7f13dc382405b80b615f2282c6510e71136e0a8893883cb079442943d989862b221bbc2bb057a290a120c2a107b1036e09c8377008a076406d8241151a1e9468042418482136c2458aaa89b707f426d8533228e19542458d1089b7122c6a140db99f24e6469e92b10482036a24cc7e70fca0e6c6cc448797620bba23bcc491519036e06d8d1686ef2e641bb848b17690dde0e98376883b036c5d24377973226a427e8045177a17e452085b906bf3c941a0d12b05dd0cbe0f288d105dd096e2d885bf144504a62458b98820721ec46c40c182aa12b2054ca2b1566494452040458cca011408180c10a7a04d430087bd1dbe02a409283310252073c35480730c824a5c1a040a9808a02a408180c1109a14f482681350c0203cc34c87428183040c4a8813924160304197835f040e073c4d5824d04b619a21afc64d0dfe0bbc8c886290caa2a5c5958de71749030690581390cda1f9c3f4873b06be40a49a3841d0182134c0e784ad05e60ddc172441d827202a402281030a7a482c1af9029268e19b43f3873b0fd20ac41df83ad0182134c20e8e4702b61b7220ec4d3058a107404a8f67039e0bf21afc139008a482c33687f10ec24d0c9a3892306bd0dde08c8376872b034c6b38842832f17d458e4103820608a40cb40c18c9a4d1c7bb92d50182456c3eb41038cca01140cb83950d52040c30083310ba2121a081c665072a011409c819725f219a43f38103205219349058445a606) (ReplayFast.packedGroup 6 0x41bc1e1906b081e3b4c9e886cd0e360e8426443c389460dfc1e1888c894707a41f0837f20de02941d784a1074a10542038ed320d609347b792cd04410936126844f89660fe609f8fc0849b1bf4366871b052613248368521249a41c20f4c37f03d2054421041e986fe07a42b1867f049a2c820f4c1250242049c839802906fe04640528e0503d21dcc1d9891d044210dc9598423094a1d3409c920b146605042ed8b970e522fda0f4c37f03d20936092907306fe02941d784a1074a35e42048f6f07f20f8476986fd0da21cb4366871b01ce00a4238906f1c0a381c1ea863522d241c42348521099a1244126861d089e30342db8bae874314848c5907086ff135c1d0844106fd0e8625190690a2a055c769804727a21b2438b9017074241ac1c0851f8dc641b228ac3fb02ae3b4a1bfc4a320d20dfc83581570dc63b4c83683fb008e138e9e88443070240021bfc4a320d202941f1837f024a055c1108ed31ede011c9e8844d2001115e3ee8499101d0a4e1f98da70df909de1ac8ed301d6381c13b836720ce3564827427780be02943d78457203609dc82e8cbf2382413a03dc29300f50fe63bf861720e90ec623e85dc81f305247e040e188d611a483a85ad20e10136226804c814b034c068888f01f23dbc82e825d07621b5c06880d3111e3dbc07a8ed3008203846af8797014a41a41fc906c87630344069888f1ede03d41d88ed288a71194836443f896605047e0441f89220fe62208efc87630ec436586fc87db110421b43c18882111c21b906c8763034c1f083b120de0fdc1f590690fe641aa1d8c0d307620f0483983f907d90f061d883e111b20ec4069907507820fb66be906887830fec76980f70c3641721d8c0f50be105360a68fc0875706e47f8437b8faa097612e904e866b193c6e340ab81561fc2133c1152111067619a819c845f19dc86141c38b3a16620d1c20f056240ea062c7d901571d8495f40838cbe19e2002c63f038a180404183ab1dbe15841d88005256e384c36a86210a29001634c800507ce0a0a002c63f0c6e1454055842523121394002847d07da165c4aa86de8157031400640838c7e421c34c81c50c0202ac1428ddd07be020c0e140ab8c02157423080ab038a4adc300855d08be1a6412c845904ce107c0d18e1302b60e64440837b045d068e8c4923d084a175c35e86d5000a03b435986df08ce078c23e893f0a3e0c3c0d1852a84cf071495b86410782099a117c6430c6e1a2c709822f0732172c00e860b214a396220fd2df12021b7a1e0d1fd1c2506760ce811925221cec3ac8884833b02cc19887ad03390dde852849910210d262f585f51959033e06785ee85eb107c4c442e181222bb20cbc6690fd219341778263032d0abe1578a3e851b281414642af851a4f3c5028ad2851b2ac49e78b428513317c5a242678c361b52121c65f25d1086e349928105dd06ee3308301069246620d2c65f0cf504f629e85c50cbe46d46e540a78542029a09dc68b05f1035609c93da819b07f4036873123221e246f386311c49029e0fc826709c6456a010c4af09763f92009c4d90376004c06680210dda17249f782050d361a74256821b02b629ec1cd92bb256603c4814851119ea035432786930e82029c48387931f920ddc3d885a5059d029e32787010eaa083c1a880a7101a3f240fd885b1d96090c81c40a7841e411c3d885a48043004c288849d0376475426c80cd00421924320863b014e0f046c682af17f604ec09e814702b60694407881110c633320d2d2bb04b206940fa827c834b4aec8148511034a241c2aa85b30be604dc16d839b05b226fa0d2cbfb034a05cc14488631f4e3c547c78af120190a26144873710fa18342608f931b12187a09dc3030275097e1f78638834b3e6481c8f69208e3fb482580ed011a068c146819500de119c99540a7802614440dd80cd041e0b841a880d5014e0bd41448555208d03561a882b10a22203c40885852175029e170813d02b6033410784d90562004c28881bb0ad6029c34f84ad04be18ac0d288a5087d029e0a3815b06a2083c1588511093a475426c86490c8218ec53d8d8d055e1e4409b85a30ce60e6c12f86a11042114c06a80a685c303340dd801309b21924320863b060615ec2c7869d09b629ec6c682af092d06ee00980cd0042127432481bb060615ec102869d02760b822c7c20f056214442aa90af20860bd42c242e1805e23420ddc64903760ca445041bb80261364324802f1b1a228434e86ed095a06ec00984d9019a136c12fc2b10a220e6c12f82e1087f203c21f858590362052170ccf505c2241c2d9858503fa155c9b887bb06ae4c022c2c5b3120e36c43eb864720c50b861588511087e0b843c2443f9df2100486342e18542228a12fc20f056233d42888555199a0bd412f8621207104f626c849d09b604f20d2c58f08020fac76240a7841e1f842c280a72796285a009c021019a47742c9863b09b21a8c33e918d12b20e6c0e4849d2272051c2d182cb0c92191432082e1234a10fc9659201002609f40d2860f183e2ba460d8b5f11c22f52307c27d2632035606a85a5114a183a06ac84901aa1eec2ab860f9036204443a8d1681ab1d843a080d50c1e02a2424cb7b19320b64614482d8be620423f0c40107de187c8098fdf1f5606543f086f68c1f0a9c307481594d2))))) (q (q (q (ReplayFast.packedGroup 6 0x352483a4015821600e407c803900a20054834804d1da64f443639211014a0ad40cf907080a300247ce80fd01f101360ae8038802b00e4004804d1ede05bc83580e702ba3b4c2f886390d8e05247e08473002a41c2026c03909ae029422a8e2700be02dc703838b06de01cc0048f9d009a3b4c0218183007205bc835809907de03ac03f86c9239e047c07d803d24ae19c40e79344809b017c05280390826022201cc0651ede014401c906908aa10da01cc0530306013401c8ff101de41c40048f9d01fe41bc6f786e724224eb4110405380ca3dbc034804c80a301947b7804d00a603bc838906f00123e74052906b095e038405b844108aa41a4130876500a10386077907120de41ac257804d00123e7401c8ff101fe01947b7818301c241a422a82150a4232dc20a9073109e15c42cd81cf1a1901360779071084a0132077c00900ca3dbc98988fd01c70024253403981c641c40778183007103be83780651ede038c838847b1e2e41a40048f9d01de3f0407e8def0dce47a49d5810ba31241aa077c0651ede038c838819306e1038e0328f6f032601947b78425009a01a6004931301dd013676980eb009901960048f9d00ca3fc40c2800a80cb1094071806520e201a4835847b0016060c1b8916902163f02034c42501c601948388ed3001201a47f8800b03060dc40b1406980123e740c280690321038e8c480e2827f0294432410fa75a45ec11c40e3a0d641bc0048f9d0016060c0c28ff1028a3f04085810f20e21484071410b80123e7428e80e320e200e60dc803922d5038e23381a90215019676980e3009b41bc83680091f3a3b4c02184010a4211a403f86c70d9a1b448f4871b0e5a12442208065009a41a411c843720d50196290906d08f241ac25784c8809b41bc2908ed3080211a40048f9d008601fc368872d083d0126769906f080200247ce804300fe1b1c90893ad1f8206bc3d3852108d2012483584af0a11012603183a08017002c82e82351da6013409f80091f3a053407f8ff101fa3f04024825d0f3901267698065012e381c1f085f108020e2483783db036a127c163400b846a01340f4825900160f842f8838903ce45f2005c23503d20964769804d00123e740a680ff1fe2025c07e8fc10016039c02480a5089a1bf422084470d9641b41c5924d20e2413c23483b118ba41d483381ab05c108d600482351f3904fe0048f9d027e08d60a680fd044305147e0413f827e07a676980091f3a053407e8fc10f3a10040a4906e829b00247ce8049029a41bc0f4821504423b4c28386fc827f096405282b3027d088602680a510ca01340a6906f03d208540048f9d009241ac1108441023e1bbc39987f920e212bc29084c88443039c0048f9d0092234a10ac3eb00d241aa0f4c0e700123e74024906d088e234a0a6c0e700123e74024815d1da6053483687b704ad05360ae8ed3009a039c0048f9d0092026c0b7906b0a0e097a026c0091f3a01248348c270ff63b4c36b86eb029a0fdc837804d023d0536834800900323e72026c0091f3a03f40a640198ff61b5c37580e71bde0064026419180123e7402483ed089905be20286e2827f3b4c80d905d197e0bea085c0fd0a19038611c938d1bdd018e01480a50c2e0a0483a4011a7a212f435c400987f20544769801100c641ac00490691c0e0cfc235859120e90046004906906fe41bc052801107c20ff40f44011801241a41bf81250316029470380e120e214a41c881511da600447b79323044209e437d805a81c306447f8837f20de062c28e84b1042a22ea031c00920d20dfc8378125031614741f284a5021604fc7e084b327821e54908847302620eac838400980120dfc09280a501c20e2c499906d1af23dbc223801100c63b4a070d06b06fe41bc1f581250316147405280631da603ac070878f0d961e1c11a86fd278a13347b7901b0cca08842ae83af0ba50386075837f20de0fac233818b0a3a05bc2488f6f08820932031d06b06fe41bc1f584670316147421f8cb7099210541d7879520e647a49b083cf20da213c2b8400986fe41bc1c480091da610240a08fc109460f0c65b400980123dbc1e0801186fe41bc20086fd0da21cb4071818b0a3a1244232906d01320dec070905c80130dfc8378125014a088422a844120da11940318ed301d610040b7878f0f1a1b2c6ad93c500fe021480d8009256e10c423780110ad1018e03180a5081202220b7c125014a08841bf906f03161474075840102dd0cfe092818b0a3a0e449e884bd0f5105be220845508a6124201fc1a1242200fc3bd86f702de0cfc16b8309069e419a226c6fd01c630921d0c40720e508d676986cb0dfa02147b7823508dd0e460528441089a08847b74235a55608d20f4c92f1da5062e08c837f20de07a41c8906b027e3f041e1844f1da603ac1d083890a2a04945c189d7094613243ca871b24221b3409886fd278a1c240c544a38962128a28ac39120d60e841c4837f20de07a429084a38ffe41c21d0c44f1da60dfc83781e9072241ac83483a127a21b4439686b90a3d113e0f480a5125d0f0e05283f7080241a4769806301110e461bf906f07d607a42278cb683d30dfc83781e9094641a41c8906b083610fc1e14391881e3b4c9e886d10e5a0e8435c906d072210dc2c3844120ea11ac3d443c386fe128c83481e907c2) (ReplayFast.packedGroup 6 0x18e15182a11461014e02880390be6002c00a820f0562014c0328063205a1cf481d830705ae01a46fd90370c4e14dc0b08e0d085e00fc76040698be631241ec8acc80c717cc03140658016005401c85f300a24f5c0e78985159613dc1974063854e2884561405394422852028c8a50071012e51b81fb1591012633487e70f6a40b481d8557228e0c1c29b82d7007e3b040b0840f029640dc021d03309663ef201fc56b08d603ac47293d120661b1c2c591f10446406201cc00b002a47dc10782b10b0a00e401f85d300920c1c16b804b02a6051c0ad8f971f7a3b040218655098612cc33490330fe2101c3b0836311e2323a021c04307c24f748bc86cd01d601fa025d1f70016005401f85d30b0a16941b187590eb61fa433486250c521954028804b124e0a241b187590e06073c5e940518e760142024c585041e0ac481685a506c61d643ad873b0fd219a431486550092014608c82d1173d0126715820f205a12fc0248927009720dc67a92af0e05012610781cf1b92028a01fc2b1002a1614858830705ae083c81d85a500160d8c3ad8153028e056c3f48f9f1f9a3bec334804f01fa195409991790d9a00fc075807c807f005415885852162051c7e683070016083c81d85a5007e15ac16b815b1df60d8c3ad87e90cd219540a98f9f01fa04cc37c91cb043e419417490bd034e488c0358b2303f2208c44380eb07a100fe107903b06c61d6c3f486690ca62cfc9d18bb68073161400580150cda1fc43b0803906c6169201cc585041e0ac439c84d7206d005600591f711860454183825b056216c42c28e2b0b6204542df8a4d0bee0054349874101510056107902d002a0dac107902d039e005640484f71535002e00a800b12e228a2005c2b1119e083c1578739002a37b4435800b007e00e2005d1f70d2620cc005403f809216d401f81cf130100fe27b8a9e802b0ac410788cf055e1ce439e886b23ee005402588cf056237b402880531bda0b6c01f8b7880a72b4c1768a2880a32d3446782b1205a0c1c16b83e10ad601445368b7905d6014c38f91f104921b1c07593d1230e4572028cabd09ba40dc28e82d707c215ac02884f7099a1e6c8e58bab00a70bac066871f14ee0912028c04d039e269a026c2eb1135012e467820f055e0ac400a886b23ee2d0c64b803f00931e0c0e78a0a807f37b49d040158562083c46782af0e7237b443591f700721a4c00580150ec224145a1403989d627ea00ac2b1041e233c1578ded10d647dc34982db00161d844828ad2801729b45bc8793192d00264988e6a80030024000907080130134834803f002a41b400484471ede017c22085e31fe2002c76980eb009613a40244001809a41a4000803f080e41cc0d980628013002c769803f07c200247ce80430002013483480eb00fe1b44396801520da11942039073009641bc248852120e206cc01c404d807e0f840048f9d00163b4c021801509c641b2025c03f07c200247ce800b1da6010c000801520da024c052840b080a41cc83480eb27a200442218029070221fc3638763108a185c2da90750dd2120449f907120ce140c03d403f802a41b401f906900163b4c1fd93d100221b1c28e87630a22211445b9070807f002c7698001071245f4208846308fe41d4838803f20de1004290804d0c36073495d905c807f00041c4917d082246c40a4800108fe41c4231856b1f82002c76980eb20ea00548368093209e20c414a8e5d0e4e1822005c001027e057400484ac8003002c00081450be1002e000800b01d60142005c01520da002c83593610ef21b4400080091f3a461c028400b807e000400481af001638f4253400ba0d600fc83780010016014c0a28ed307e6005483680091f3a010c075807f0d8e47a49df856b08da013426180a5035e076c8cc804a80a741ac01f906f0016000400a906d08da14741f5804d00a30514769404d802a41b40048f9d008603ac008807f20d21b4439684910882111c3088f6e807f0524000400b8002052401f8ed3030641ac83784af20e201340e7906b00163dbc02f805120d10136835906f095e41c401f8ed3039e41ac83783f301c6000408880091f3a010c0c1801520da41ac1c2806f0126002c7b7809503263fc407f80eb00a201fc83486c7071a1aac0ee803c807f0514000d06b1f8200fc00084b302ba41ba000c03f00023f0400a906d20d601349b0815d07d641ba026c0091f3a03f400a906d070a11b405287710eea356c8bc8431056a04c49e990711fe2419c04b81bf106100fe7e0906b002a41b40048f9d1da6010c02685f1007e4d82026ced300023f0483584bb096641c483785f10a4e06cc0048f9d00860054836906b070a11b4075807f0d8e47a43b193bf009a10c2028c1b3002a41b423693d101d61b1c47287630e160136303851720e900060008fc0807f1dd43bc91790da202fc9044001888200247ce80fd002a41b4835838500de024c052844708863dbc834805f0c22389c2f181831fe2068401f80eb01da3b4c82e815d04e241bc827901b096600040f0827a807f06840048f9d01fa41ac00a906d007e1bcc91191ef03be05c427490710366223c241804c807f06840048f9d01fa0054836906b08da01bc0499209056a12cc838906f0366057476985f1008601fc13b803f0d8d013683a8295209d00e601480a50c2e)) (q (ReplayFast.packedGroup 6 0x168c31d84a723fe14443f78313024e07d4139856922ea351a093c18b208608cc784406f8d4a19f431b832d227a1a0435a81d90a224cc42e7860b00dd027e150809e81371ad45df4069845a0002032c6a50cfa04648d440398136076404d8069097e04e401c82ad00ca06ac0fa80fb04ca07ea07dcba70fb6018a032c0650bd64782032c069097e04e468d8d17104a0e6c0f8403980d201949a1803880cb131400e809b097e19940328b3101870d245d38a7480cb01944b58e3f0312482a032c199233a0ebc32480650445026e04d849901f6130c0938d3b0d0a1954061806918a1049e25f81ab03ea026c07d84c3182603545da40639266007c1dc85ff024e018a07dc0c3013601a425f813901f60c440c889ac81f7030c04d849900d204e45ff83831a29030e06184c7098632dc07d85eb04362f0a07dc83704c9030e04d8499097e04e45da8c1301b24f6c08c81f50356270c41b80fa813701a425f8139013604640928207178615f410d84c30caa030c8b081f505720af40d580a318aa34ec49983790bf62ce210dc069023204e42be868d097e17cc68a8265152a2e9c0898b26840f026c08c806902721a1410385ed05de15f48954207840e1a1404d811900d204e42f582ef0afa1d0a103c6850136046403484bf027206ac0fa80c30bd607ee09f8ba48187130c32a88531769026e25f8069027208d404d80c303ea086c1b481fb17822092061c09b046a2ed425f831100d204e409f80fb1b920da491581fa813708d45da84bf013637541888069027206ac11081f5018604fc9b9820b04120ca410f8206846b131c2618cb70b1a130c2638cb7106e0c440348139043607d411b421b906e026c25f831100d204e4051802f095a0a7c1cd83b50aca08d4162839f08ed026e18880690272026c10d84c7098632dc41b80a303ea163411bc245027e08dc91592bc848b2f0c9158b9e8437026c188806902722ed462a80c3014607d409f86f50e821fc4334865504c9030e03484bf02723724256801f06d20e6c41281fa813712fc256839b062201a409c82210136086c67a8dc906d22c2441284c70185086e09c8039073e086c5cf8a91047307e4591409b844212fc6d1849d095a0e6c1888069027219344a2833114f6026c11a870100720e7c3b38d151a0a2b7c66c423580d204e411a84c301f508d611a82379a2a17e466d4235904a4af2110c4bf1b4612b41888069027206ac11483b903ea264c09f88bf0662204c11a40c380d2030c1108d0a846b127424d8943035508866d68038843f18041d98187095106460c881aa843704fc3a182ee83e312b408c857d174901a60f881cf043e05f42a381f1097e04e4332864d0436195426286690fce1f943da8221142201a40a6901d07360ae40fa80a313ba088e252849d0c8218ec25680ef068a21c48c48e5b00b610641f885cc844313dc69a84f70272195433487e70f6a40740fa80a3097e01a41cd84ad098a088407788611701088625f865500d20e6c25681390cd21f9c3da84a5093619343f2814d057214cc1bc8bad20be366452c421b843e12fc09c821b0a66088427e84f719aa4bfc49980690cd20e6c3f387e5094a12b43248b9b2112366458f83791885088610f899f20be25d210fc1f1043e08844f689ef09ea019418b422189fa13dc66a80651a09087e0f884bf098a195410f80a313a616ac0fa8db5023225cc172859f1cc9087e0328bd2843727c427b8d06842b1a4451041f183e2281a0fdd2dd199907c6103924b260507a650393430272418c16092f083cf0a9c4e641e385ba1f2411e82371f29078637a8c5483bf2f0c09c901c806300dc0188d6e837f193c3e141b9822a19a20dac1390cd106be2988dff03fa16a444440158bd616bc00a413382661d1a0d5c839008906a63da81fd11d1069e2e2918c833f07d408c8fa9008906460fa813e83130ecc40c41718a7a246a0b7c3210bb105861908772829b17b41fa414b8bee09a20a4c2ff21d904fe326821a8267171409e91af0c024b42002c695000904c600283868227194413181f90f31042e153933a81ff4c1c06540fb8be636b207cc0f90bf60804151826d0ca203ec16a8189274103ee39d889a81f312dc3ae890481df0ebc125921310f1039e15081f9112a379a071c5f30b6a07f4921855681c316bc85840cd9dde19dc77d40bf83fa0a9c124802d0e3d01ee03d8ae6816f14cc3e040a9a34a04da041c5c5010502962f9864f0dfd026627e85fd0dfd025e9e58a2d142e08045264095914a2acc5a281f9177901f6157904480f7239c60c407385e207c2037c407090901b62458bf880d73dc41dc8321024501a609c8e0a80cb007c1dc85ff09a6049c4998ba700c7118405a922108b1014e32a8139122a10948c740519e1a08dc8594049a6523c3201fc651022500e609c88ec802b181c15387508017101c8d840078562083c02880530016005401c908900c640b418382d70e720f8481d873d0be6169c01f8557206238343e987bb080e105432a846b0e4640cc7608a37079e03ac12287770ef20a648e586d1000d00fe84480630be600fc29b91470aa219543dd87230e6a28dc12281e300d900fe816830705ae40ec2f980490c4e19542a887bb0f6a1c8c3e891d1007e0192024d02d060e0b5c81d85f30cd210bc3f68049007e1c84032c249146d) (q (ReplayFast.packedGroup 6 0x171c87483990a7a158486d869b088626440d28cfe801314f42e385991c96459421183b7108600241d381110212058a023c0470a7a171c94383b300ad011e2e381c70c0a14f41cc83d507a61654000803907c2151c16b90ed080a10342b090db1e1617a421c804721d20e04221866d07461fb43b5872b0d86472c368812f0c45071e29e80930b8e0e641f085470cc643d42cc893512020f541e98f0b08d600e4876840521b610e402389910e2243a20d6d23315fe0a9c515419783fa29f20cac3bb11150036362800c82fb05641a341778f9e159c253415d8b9a086c2e74145892a1b0204fc1f9013d03d611790c4804f4f340bb40239542008c69b8027197a158c6968bad00aa302c15d81fd0b6a1b6469a4055804634dc0138cbd00aa20146464055975a015469880f51a5a14c45508e25054e0f1c3dd40f5804634dc0138563197901560138cbd004612e469b4023975a03d4599802300aa34b4133817c80ab008c4fe80f51666009c65e81390766015408c88f109ae20dc6938a071a124bfc3ab8ce924aa130c41a819680ab051409c82d50e821fc402a414581ea4e1c5994023804634b40138229197903d607a85bf154103d607a8d2d004e32f449581891a4e05142458ce8828b009c65e892b076615043e791f481eb071c0f28aa080ab4bfc334402780aa2a840138d370b8619b43f387b501ea34b45d681fd203a34d207acaa1004e34dc2e180550cda1f9c39d80f5028a07d49278bac828b009c3ab8d3681eb302c0138d37028a03d43ab4145991a2a840138d370b860154110866c81eb07d455080271a6e170c02a866d0fce1cec5d686f51baa313a013c4d901ea2a840328c8d054e057460581450d46020c6968bad004e07f43fa8489189e0afc674415da27205162478d26819b033477b410f8656479207acaa11a62123c69384df2272019460580f51919039e02283bd06361f8a02ac0551a6e13146844055897e2a840738d2d0b76019464680551759039e55084bf00ca32340738c0b1a12130469386a3010634c407ac0151a69039e89c8d270982342202ac401017d009e5d682d7004e136415d83590a8e2ccc1008aa10562083c2d98a6501ce100481b4027893234da011c5f315b9006607a808900b2015486d8fa3003243c401190e3004e05748764027821e05147eb4023803243c404480550046384c0ae80271f4643b47c581451fae4eb437991cf032a06b480440278112009c0f7917c8033384c044802300aa00647d18f8b030606140d9817b201100660448027044600648be90e2844711fc11141ef8306016470981ef0447438c00cc05921b6022402a8fa31c263e2c1f1801883df118c86d8f8b08f2120487486b107021fec3698763132210c20dcc5b51999024e4798044812319849c1408f8c920ae41688119171607bc46d408d92ba023c09c808d0f8e1fa40a5408d811e02341ac801d012602442f585e70c4e21540dc822186ae1fc20dac68516c10236047808d036a023c32a8916811b237c111808d0fce2574196808f073a1f1404980910d0a17ac2f381390c4e252c11086a71276122c48181c517a220a2110c2211c710236047839d0fce08d44a587c50122024c2f585e70a5e023c45c873b0e5e0234119885c811b0234048826a846b023c1ce87e70e761cbc04680911166250443685f7178620fc0cf826a8467493c42c422391be1f9c3a488931b263754466414b807219b2047c14b1052023c049808d125214fc24a8916843f193c7f0414b843e073c111802f0446023404888df10e623340a588928447023411180910a223de448b893b0a0224a2111c93b0166122c4814221811a02446ca9283242d052e6c9874b096e052a10fc21312c9086e26a80648427136403242078a8e199400341fb8bf6126408a9089176a07ec2798bac83f72eb4343841c83e317dc56741ab85aa1eaa0ccc8db064506469518212825724248db81c52635049e38c8d1c82071ffc23f88010b923eba071c10324a101be5a78b66809701bc0258b9e80df07f411c40698f2246c42014065860a01948cc8b5f00de0194520821923321ad40344065824e01bc35a91990256019407181d915560ebc0c5c48b1519019603286a50cfa18ec287406583b204ac15d8127073601bc03286a50cfa18ec0e6818b0d6a049c8d884968317211c4ee8cc709f61f7c4ab85f5199a2274658403180624eea095c1d90d4a4664340812b0b962fac2478c128257466460d806f233201941e48a54824f1a9470f40e3843201a2037c6a50cfa18ec03784a4813717dc01f406f80de076404d80650d4a1a042d186b52332062c2e5820f073604ac0938b3f15c6289415d80e2824f0e6c0c88a4f024e2ab20c8c5f7073607e40c8915d1829064615d8df10fbe148c820418b80de076404d86a50d02168c35a91992362173c2ae818b181e2a946608191166d062e35286810d6a173c18586a50d6a46c4037809b00ca19f431b863b233206644238b0b17d617dc15d87df0916062a0ccc6a50d021574037809b0b461ad48cc819909822ae45a381f9208106666008a93164a064615d81f901ce40fc1f99040831713ec8a8889d13cd04ae6078d39166e049e15d8201277101be352832d0cfa18dc71c86b515721a9434086b50c1601bc33e8637065a44f477e812b12b24664116839b03b2) (ReplayFast.packedGroup 6 0x1a5c0268ccd0d3638e458782a30bfe32c466886510bd2211c5f58a7d03f2035412082c3037218cc01184f522860dcc47186b7013901360918b0f013e31cc0cf804c83731a7c6ec8826833f16d453e41238c06211c6588a7d0f26030e27a8022813f334404f80c31999027e04f808b11d6168c0cf8a7c813f075453e81e10b5e30c4091809f0c0206e2091c5ff0371027e585812317ce2e1499f873f096e022c0328cab013e2764268802e83c3075404585a3060a35d20eac1d5018717fc04580651962122c06141d594fa048c6668b89274a2faa091ca7d02461804666860303b20754656848b19850756045883d0b4606ec619819f852e2e22091ca7d011606ec06accd1171230cc0538b0e81871344663408b99a61934423813901aa07bc045870305ee1f9c0978c1e8117334c04580d50246333426980c28247211c088c499025e06fc3f340d59712334c06a81e11999035606a8cd3171204e4088801d18e604bc3f8835714f9044606c8beb025e29f43f3873b022207d40fc8045038a2c3a088cdd5128d03564ee80cb89ee008a045c111199a0794091808b133607144a4408b8222333409181e519a604e406a81c5077e01140458cb7007207d4104865511564c843e78bd70232032a06accd30272044466681e516a6007c08c803901aa4c82091c111199a0794669819f025e1f9c3f4873b03e2048c5a981d5003e04640e882d482471a44326802f041a0c841dc81fb02460264947885718a90836022885717ad07ee19083b902464a3c0fa86f5185907c60f289531769067e0888ccd19a604e45f58b8901b34f6c0cf80d883cb334c0f881390c9a211c53a870303c907c60888ccd19a6193442381ef03e22fa409787e70e761c0c1a4816f023203540d541f1978604e442382f727b603646fc834883df04e432688470bd606d40f2c2ef0fce195c0978bea8223334c4238499025e1f9c0df81e519a6044424c812f0fce1ed409c8cc719a213ec17189dc83cb334c24c812f0fce151c3268847160a11120f0d05f14f907561ba8b0683a307e453e406b8ba201aa079c20901e5071e25a8cce83631c0c346868501562f0a072c7ab0dea03920d2c531087501f6107807c831b1a1c67b41818c9a4a64097417d80121742084c5f50211024e2578a18807f300c01f8ba480e30bd468c809300e1058e0d8835482b31cec34486f5107504c60f08bb481ff0ca46c6890d03b6177c1a6831e81ab07d415240cb89563dfc2af40b58576195c06a81f5008a04e43478fa88157045408440998d0e2f1a049c883061901762fb81f90ab1015e0be8136808f17cc0f8400980ae375433280090bfe02d409787e70e76011c29e87e303ea0b5408c801f0013015c29e87e303ea002412c8dd5008e04bc08a89230bee04244b980ab03a1002602b868b0a7a198c161864b00120a7c04987ce801314f43f181f5008e0454004805d039e482c17e810880bb002402b80470a7a1f8c0fa8115013200bc95940098012015c345853d0cc60b0c32587e30bfe0ee402e40b59cc6073c354405d8d16198c230805d041a08941ca8923016902669058108812708241624005800a084202bc0470a7a04bc3f3873b0fc607d402b809305aa046400f812f0fce1cec0fa86f5022a256c04c4093808e04bc3f3873b0a7a1f8c0fa86f500ae024c08a8321059a232446088170072139a049c53d0fc6082402b81f5008e04bc3f3873b0f9e024c3418005025e1f9c39d86f505e6039408a813e80af002406581c50a7a1f8c023812f0fce1cec0fa86f500ad024e29e866305f2024c3254057839e015a065c0cb0642011c09787e70e7614f43f181f501960ee48d78d7f01260ef401e8e37044a0ee4331853d0956190416f918e819700e4023812f0fce1cec29e87e303ea1bd44ad86cf039e3dda049c649057223fc2554009808e14f409787e70e7604541cc930d0bd20024114809303ea1bd404cc2f302110026986869f0a7a0ecc00485c70cc60b0c9c087072306166411492770dc9011e07f839910be482c01c811517861a140238ac7151208a44c240478a7a03fc42f85c70fc60e640238039076604bc08a80cb01320bfc004409997861a141cc812f0fd219345b7809904522662065cbc30fda1b0c387860501962e6422588a681ff14f43f1813101fe26c42ff83b90c2a05641588b89035a14920acc53d209a0824269854481ff04bc5da87e90c9a4d9407f85f71e4a123c4a986fe826305643538163026226c20b1c53d0fc607d409787e70e5e2f0c6ea8a4115aa06345b54159976a4d8c5da853d0bfe0ee430a8163209a4fa40b7854502b24d3c28890d91e120fec5c44163976a04bc3f3864d1baa052c41785f70e0613cc2478b8081ff2ed44c980ff02972b240298aca81ff04540e280fe80ab04bc3f3864d0e061a1c02a412f822a052a088c1fb161d042609f86250c5a496a046c08d25a5037e046877a80af253c62a4047886e24d423e91af087100264a8853d0b8e0ecc9d985610d360694004811500520e64023822500ae0f5421b8595242a0424088834b03aa037a088c18125c637f202bc5c70a7a015a084c8cf11ae429c84990ab21663df422485e119fd011e2e3853d0cc635ca004c9510a7a171c004928712020c62004cc5b008e171c33189350a720f4c1cc84370212101420480088213)))) (q (q (ReplayFast.packedGroup 6 0x4de24c812f0fce1ed40ef81f5178604b4425864d0bda26a40c68022825b081c1ce812f0fce1ed408a812d114a4072096c207073a0bfc38e8207073a151c3328115041e41142e98113808e0d02083c655049d03be076890e81b3008c407870c81ab0eec2af40a98c020ca41048dd52571027e02686a309be164c46284db0151025e24a8659034901f609b841b009901ee30085c502e245fc92b813b01a901be0be816080d7378c37a405b80d6011e02d804709aa244431d93ef0d464dfa02dc047075e4d4402384d500ca244424d864909264fbc2b1807d075e016c710820500de0de40a0406f812e008c3438119020e01bc483880f0fde194419a853111de332c0fe8a5480df025c288802300f6027c116806e813f0d44288809f1f92434204fc35121a2410c0fe8810812f008c34382e709e64c1c19e812d0a0a07fa03dc1f506a21a1c03d90d1105a238a03dcd6900df0d44868900700021cdc7e4816900dd016e023815327dd014e4718729012d011e04f924b00b6008c03e83af09ae20dc25281190926011c2f485ff0c06014c4fd91f70d0e1c4c3fb86930dfe1df492e874101b2044c07782d500f608042a486ad165103be24386bf01de01ec32e8b2882272ed44d38b690de22e8a077c6ff0f121fdc24386bf00f62d2415d814c81b335345dd8a0b18b233845a1405380461a1c0b94047906e046404f805b00fa03bc023805317722ff409c916080a7011c03e809f01de12641d7883708b2109402d84d7094a124c08c802309e6014c22b84ed0f46464490f405381de008c2798047106e053c08c868700fa04e406c805315b6044c524404781de027c5da924b260e19341d7814f08b2109426b84a50926008c483881f008e17dc0a540ef978a03bc925809f13f60ebc41b814f08b2109426b84a509260464011828d02a246f42764151813e1f72077d24b01dd053e1d7845f0536150426b84a5092620dc08c809f2496016c011868700fa053c24c88f5007204e419e8c1b1b2e42343d5414fa3ee008c343812713f6355c4848d510a6645240a4cbc5057a318a04fc3af099e23740a4814f0a82027a0a7c3af11ba016c267851d00fa0f840ec8351060e0ddc86590cf003a133438d86cd27a2054477f405ba4960ebc0a784cf11ba027c44b88710d76127402d414f80461a1c03e814f0bd217fc0ae8173893200e409c833d268d05764fd807d029e17fc2f480230d0e0ebc26b84a523ee124c37f8d51178a34746ab8c210a661ab20a7c0230d0e0ebc22f814f13f61f7407784d7106e0a6c25286bb0926116421284ed0efa21ac8fb8712829f01f447a84990c9a0ebc22f80230d0e00e409c86670fd203bc19e883705361aec98c86fe81df135c031407d89ae0ebc8f3806301de083c41b807d058a052649981210e2a016c19d407d81de135c1d791e700c6050434d857b000e2adc2e682ff00fa00e40a4414189ae0ebc8f385b908c103be26b83af23ce018c2528933106e180c0778459118e13940aa814101ba053c41b83af09ae160c49984a50c920de40ae835281df0ebc26b860308be35bc25286490c8a190431d822505be116200fc1a702e6007a031cba700c5007e05180ef0372007c02bc3b9009a463c371805681df00e40dc818e805704e433687e70e76489c0779325181200ac17741b9839a00720d3c0a3008a105c2bb887a81df18a432b82cf16bd028e00e839d0cca028c0d388c3183602549ed40a3839a0e7402680a3098e306c506865709f63712051c0a3073a34f2051c1d30d4e0cb40d3839d0272306c15d865727b645840fa811901de028a0d3c39d1779067e1a3804c817f16d405f413d8bf621a2099c4890099042627e81390211048e1948e38821f0a9405140f98416082430089191cd207b2077d13f2549027e07788dc813b0fdc02640918ab23152045c6071a9d01d63fe8d46809b01d4667809f009a022c099808b1712027c53e80910d4601344238ccd17d613440328c731016312c04e8d9f13ba03e4587409f813e02443d2808a813f01d4667808b060229f45c4809f199a31cc016c1fd0059027e04580910cc2069a048cb8900ea0244045810f042631ba048c09f0116024434a857a8123027c0458091107a048a048c0910247043c6394091998e022c53e85a30122333404f804d108e1a940dd91510f2613ec4dc829713b502460458091013d043e03a8ccf013e022c08780918b8a1364048410f821e29f4666802d805a3ee2087c04d011607d43a38122813f022c109809e81ab0eb409e409f813e31ca062c0c51259027e5c48beb0576331c42380d513ba043c04f9271032f13cc011409f998e2e2406a89dd021e027c091c1971999027e5f582bb198e027c026808b108e1d1c2e2853d03ea49c427c8f711961043e2f985f514ea33340e28cb081ab03542f58cd081ab194442393e30eb224b453e409f999e01d65c48cd10bd601d45f5809f108e36fc3b683cd14f901d66688075013e15ac026808b108e2e243288a7d12aa16bc2f581b50d261f443a08623053a0a9c639832d037609fc0fa8946818b06fc3ac407580ea31cc109808a813f008c27b84f313ba073c663407594fa16bc5878cd1018a01d204ec68b021d01365c4809f18e61a7c34b804d199a1a6c71c8b0f03a202740268ccd0bfe32c4328924f232234bc011409d8d3e) (ReplayFast.packedGroup 6 0x7440c68eb48283054446185d32089042624980230a0213cc40f408b80da042404581df0ab1043e087806d0212029c045412785461d849a440d5839e07e2033c055035e039a030c05b03f2074c06c81fb0046028c24a80d500ce0014299833302ca193c1958373016a180c059866f00c2117414e84612512050206ac02303e207e40e981fb004605945e48067000a0cac18e93cd05720b0c09380d500b61a1c32785330f161e8c89d80b483ff1a1c09381f10f1507ee0fc84350c920c8a0fcc1ef268a15fa0f8c4950145019e0338023038a016c0f880b509ea1a1401c86510d261d8406c892d01cd07c60e981c503df02d40f6c48b013102be301884b038a02bc2ba86a50c064da4059833105064f3496588ac83d30cc4141919b279907961e680e683c33cd43cf8eb88067128424f803283bf00140fe803883ab026428080a2820f13cc27a810680ff0f8403f408587c20212089c3e1022504461f08110809b0f8c02641d187d601320dfc3e9009906ee1f7804c83730fcc02641b187f601320d5c3fd0099069e1ff804c834b123c026418f87ca01320c6c401009906061e2804c82fb130402641778b820132039c0730459058e1b6816282e7149402641718652177a096c4f901f10186023804d00c222a2072c02309ee01ba049c5b300990086049802101ca360a010c56d0041024e0498d8309624472072c231096215bc88d4075a16e400c27490ba805300a403a805b000a0394096406980d201320aec46708ca3c7a072c29701c903ee2f6884b013207d40cb855881e70ca430084d301f605dc6ae80f2800b00146a84149800a0522093c005024d05660028d5482a30014157414f800a339a0a6c0050e89052e0028324827f00144674139800a10ca09bc00526f104c6002931a825f0014484412d800a2242095c00512cd04560028960822700142654111800a1332087c005163504260028b96820f001467840f9800a2aa2073c00515790396002885081b7001459d40d9800a328205ac0051a0502ae0028c628147001468e4099800a3512045c005187d01d600288ca80df0014509406d800a2a2a035c005236d019e002812a80b700146ab4055800a3082022c005169900e60028bc48057403c88584e92209007e0458074803b0a9c5ef40099c261b84141400580aa00140048023000a015400e80e703ea01ac00f866500b604bc3f3873b02621fa432680e50131007600f934300d6281c002812f0fce1cec02a8139021e00e49a381f50039007e0338004803b028c49081aa800b00740358055000a007c023804503ea01bc0368039039a00aa037c055003e01ac09c885f0b8e00e40dc81e90a22135c892406d976a2f0c2458b93123e01b2033cdd5003b1994035801d00aa1aa403380ab016a01bc300804503ea04bc3f3864d02b206c46cf874e816b180433286a9003a04bc3f3873b0fd219340e28023008a07d47318099026102ae05585eb193d02ae00e812f0fe21d844968004814701140fa80e480cf01ac00e8055000a06b4037866b003a04bc3f3864d008a07d40d8804503ea19ac00e8da125aa02ac033406b80d6028a055c12f0fce1cbc9d880aa80cf01140fa800900cd028e02a804503ea00140119343016a00740e98deb01b217d40518e6f16bd028e2fa80a281b32fe468086571c6502d602a8023008a07d4002812f0fce1f140048067016a2f0c9be8bbe816b008c2fa934309ea028e09c813e80cf04bc3f3873b1a022e6467e86f500ce31041538dd518fd01ae02a804700de007a02ac055007201ac68b86550a9a353a02ac0b5000a01ac6a781d300aa028c60d85350fce1e84023806b01b233e202ac06b03a634f401184f31a9e17ac02a40d981b2345a05ac01d025e1fc43b0806b000a24b464c4005816a01342478004816b2aec09c80050c9a011c01c866d0fce2a3427c81b4800b001408980b500df011c332806e816b001409787e90c9a008c6978a8c800b00140e78aaa800b001400e8a41021203e402380b501b503e602681a70b7a0442002c01d020e044c00280f901b5044e0358ab28213044c05140b583ea045405a810912d9045651a80b5148d041e0358bb5020e2a8a088c1f527b62952083c0b5149501ae326806b093204bc3f48361004501ae083839d025e1f9c3da85b100d6036c0fa901d1a0100d608c8034820f01ac00e8c7f025e1fc43b0892d151901ae24c8115025e1f9c09b806b073606a4088854713160952035c12d00d6180c24c84610166041a088c49900d604b41948137022a1a4451081f507be044409b8499022a1a4451081f5025a01ac09787f10ec21f9c3da829d1096041c1cd83a90776153c7b9852f05860ca414f868b1baa0c8c47b81b706661b941ad89311935041e161810681ab35c41d480d48223126409787e70d2204b409b8115144207d43da88b10736212c03582c3025a041e19488af064606dc37284aa80d701ac814811080d704dc24c812f0fce1cec0a586f503fa04b403580230fca13dc0a68107093204bc3f381370e7604b403589f2829b008c27b853312fd052e09b814d03fa04b424c8115025e1f9c0a5902902a229742f6814e82a3008c27b896e829f060424c414d8932045409b8039205208548a2414b8c060cc4059846107360a140fa93de8283180c1cd8455246a154a09dce411099)) (q (ReplayFast.packedGroup 6 0x136c03740558d160ca402a805b834a012a02ac039000a197c351805d227a016c0e78054811700544d4408391b623da037c039041e02540d682b103a6013a036c4d9000900c60188aab031600c4555806b808e0692033c039041e02540d682b11bd9013e01c820f012a06b415890368063019c5598031151a17e452081cf009d019e0028563006204cc546405789a20012018c2511566011c0498039000a290489c8a5509be1a8c5378abb0d5e229415f8a5f0062067408c8067130500c68ee800500720e6c520913914aa1a8c02381d7039e0ee454b803100b2260c559805701c628ac15f8a5f06a23f24035811900cf019c41f406b800a1a8c9528023118a124c27b816902fe11d418a900b09623ed2033c0cb0e82008c343821e80af168c003404f800a260c22086a30af629540278ab90596015a027ca97009e008a025cbb500964ddc03381751a7a024c035806d19e601bc06182da80df019c69e80e9176901b61cd83a9077601b40fa820110962cf2036c039192624f42ab82d927be1eec62a87590e820cac04788f90192049c59e80b303d101ae00293510095019e025810d00cb4d44002404b8072324c5da804b0072324c555875d1259018e8d883928097018c0258aaa80c7001426c813300c633ca025c1770eaa05d469e80bf03fa012a00ac03916f6001400a806509b229040d28bb50d46020c5de864f0be6032c792810a80cb001402382cb02522ed2030c13908e100560028061177a158c00a81a5176900560028039177e2dec89c8b5f148200545e1406180722dec011868709ee0314520405d871e001202dc15323b9015e01c80050cbe0e3c04f80558c22054c00992a4809f1a1c27b8096809706c42ab4045857a0aec5ea403984260012014c8110b523f2200bc005041e019415880c70bde033c46a804b206a3d8c1498ec0800f001433c865f00d1001600b8099000a01140728007005202a403780ab0072134c5d380b50bea00a400380a90296194403384930046360402d4045802e001c00281c5016a04ac04c8005000e06240994017802e011c02a4017800a001c300848b016a0ee40b7861500ad001e03580230262017400380450d0e02d427a93a0800f00a400280470bfe0ee409f82b10c2a05ca002c061016a07b400b806f005203940028061016a17e408a806b0c9e001c02280a9029602ac01c81490fee1c0c3ef855900ce1ec408e811b232a1d640fb849300460cdc02781351249001e12c8006802f008c06a806d00c2005c04c8149007202ac0a58005016a17e427a8e510fbe1dbc08c88f10736016c29981b51049005e06a808b015601ac19b8339029600143278061016a17e427c87f7232a028c08a806d259a008c0848039002e109c246808c811703540a5806b000a193c03080b50bf213e43d8406d80c204cc05a4061814a00e40e780d50296001405581490132016c07d8061008901ae01480d880cf0af44894061832e04f2003c007005307640308047004600a4035805b020e07540a580390ca21fdc05a919508564c5c0514061834a0262014c1f901ca00a40f7806700c207d48c78345000a04bc1cd80b680cf019c0fc802903de011c09b805b007209640728309084a1b8c036837d093624cc5c580230232055c0a181d51d4a022c20b81f50bd6238a045c05b0ca20014097808b0fee207c1018753020101b6212802903de180c9b4813700720c9c345806d09ca008c0ea809b12160d941ef409b83f203940fa81b722ee222c04581211b6d022e02d8651000a04bc29986ff25fa207a036c603077602c202ac48b016900a60fc80e5005200e4022805501ce04dc04d405d8ca200e2014cdd50052022c30080390bfe016c02e810f00da13e45da8c55014e036a045c02901f2011c301820f011503e60a780e7007200140a5879280db04b4036408b85fe0502014c06702c2060c17f814d01f2022c0148139044a0d9c6a0413989ae126c445871506bd03e601181d50a223922045c16105fe060c09c80670c6a008c0ea8511020e0644045904303be122c07c418382c2019c986814c82c3011c0b083b9190e185417f819e82c300e402381cd01ca230c002805b050e039a033c06703b2058402381ee82c317440b0814c82db01a42ae807c82b3126c252406782b20014298803901ce38940ef85f30f761d0437a80ab1baa019a02ec04501ce0174055404f85520d8a00bd1cf248e13e47188559009e135c15e86890306368c114811f0926001400b816d227604f41298d32826b13d419c830f026906d621585e4826b10a427840f3845a32fa006c2130d2a197c433868b0c82172433b84a5094e055407986e3001a1fca079c6770dba17240e886da80c301840ec80a880c300e40548dd50ca20184072809900aa03cc09a80050c021ef40d2413580c2039409b879301cd03ce02d81b50f7e07940ac40a981520184052c137000a02943c4805b0a6600e471280e6815300e402d85eb026e018403780d9025618040728651026a1a4c16180a90f9e34940798098826b018401c865101ca01bc02a82bb0146016c09b87010dfe07ac9508767023207d40b780b5004607fc24a842b0a5e0dcc09a818507361142052c0e5014907ae3948054816f016c09b80b6836f00dc16481eb036e05ea0e9c18d1d8106be0c68f0282cb07440c68e8082a3) (q (ReplayFast.packedGroup 6 0x42417a8097008e024c0b08ac926ba0872010c0010bee008c27986870a3a026c285851100420a8c018803f09e61a1c2808e352675008628e806d0046144428580930a02053c04990c702fa025c107810d2071007681c812b037a040c021400180da000200dc329020d004634e869b236a022a004c18300b20132000c0090022006c085850b028604fc0ab8001015603cc31d80db018608b428c803900c23574082803b00410006004801b006202c40008bbf00920292000c009000200c4019801d176a011c0944033800200240588082803b07f46e787bb0ec224b40404001801202c42d1801b0062038c09b80a9045a18ec000801d04322d7c60d81fd006a0f2a00ecd4b183a354c9d28bbe80130074008800901c604dc05480d9045a04fc0a1810b01860f7486785a10066044a00ec05b01e60074008809d03a2063c07b83e7011218bc869401d81b202a400cc0e300b5004600880d901d202cc05480e3003100460188011014a007402782a7215a07448548dc10316384c04c845b038d013e00e8011177e029401880b1009300b46a5401d802202945df803101e6006401680971a950046008804f045a388c06d81370156053c816809501620062008c0310002086400880ab01b6007407040118062000410c801100f201240588051026e00242078081054e42a42bc90b30146200c5da8521215d028e01880bf010734f4245804719f10206051848b008e032a028cb5f183602fc05340498062000410c8019026e300c00e818100c642a2008c60b006235dc65f846f00020144024861b1dde062c0588407072e429c1a1847f08f242bc8558521002101260008051009215e47d2404f845a388c06d82d30151006e05980e88033002400d81a700322564027407395060a9c064404f803600240d3801903a2027486990a711b2186c0c8401b8036063c034401b81d2002400d85870316063453c401b831200260048b11009e03a405980d90152050c00d86e11c26053200dc163116a05d2004c04f01d202cc2c390df0012031407b81628013013c074858900020364054869d0d3602cc2d181390ad642b40048d77006100267228e431c2600247c4801b2081013e02790eb2302200c0628b10809f1fbc305808121be1684877808321da04f4027869b0152036c116404f809e00c48778e47032e02a431d863d01b601cc6b490cf11ee007c82081fd016d04f605881810279065e34e804f1c46022a040c08321da020406d80a90d361a740cb83dd068602c41cb808b009d0206877808321da08b4040819782862c42040c3dd068602c42078397229e0202041c5a30156036c041860b21de15b42b790df000208ac1a14083828642b430c860b21dd00860418020832343bc04e90dc831f05d40b1800b035e437a0bac175013a06347804175a1ae06c4783416383a206ec783412d824a04b209ec6071a3504260c1817502e604ba07fd2030212058c09e870501fd00869018020831706347774183830606340e88f0e830f06ec861823d209102de2a180b683073c4c0dd90fa809b060c87d804d21f1060e04e81d121ed01c64158a10804301c4089812f00423ff207ac183030e03d40664189831a074478140f5837e03d20b7c16f17f1061e0c781ab1de9060e77990bf037243020bbc1d700b505d60ba8f2303a23cba0bac18d037644620b9c501009505c6901813105ea34420acc47f00730d0c3e68158803b00e400e40298072299a006c039005100160068004827700e409d416f807233220b4c039132d03fe01c80fe82cb160400240cd819a00120b0c03911a9055e01c8e4c81eb03d40024103820600120a8c03903cd053e01c81ac829b00e449b4013800a00e4009414b8072068a0a4c03911ad050e01c92ca828300e47e4413f807236a209ec03902e104e61218004826f210400241358072061a099c039240104c601c887c825f00e4306412d8072363203bc077000904ae4a68004824f00e439b41218072226208ec5130009046e23a8004822b00e4408411380722072087c0391019043601c85a4821700e46874109807221ba083c03926f5040601c92c881f7479400240f980724aea079d185000903a68b2800481cf19e400240e58ce60012071c6a30009036e330800481b3197c00240d589aa0012065c03918fd032601c8c78818f00e40ed40c580720ada061c03906a902de01c8b7a816b171400240b38b920012058c5cb000902be33b8004815719fc00240a98cfa0012053c03917bd029601c8c9c814700e4649409f8cea001204dc303000902666b180d30fe5025e2b18004812700e4642408f80fe37d4089408b80724ae2004c009041d017601c8031011619441168693019e1d8464292bf165500ce019805d00f6136c046c5cf000a00e4018808d039e134403186a3013e23140b683b90c22051c0a9851b094e4b2c372822d0bde078c067816502a206144f9408d800a00e426880630392146c0b692cb01e501ee2c9800480ab0154002405d800a0694025805589a201dc0a991848067001401180310cbe01548c6804b0a2200cc04584d900ba05f428081772249017601c8c85005a04cc68b902119b900ce0028039179200cc05784d9000a01ec9a881250fd6089c43b40338072001401881ad05624e9c9a88033012a083c0bb903a80ab01b400285c500aa) (ReplayFast.packedGroup 6 0x78001000603640024003801217540018001001e01b4003400380120004001800f01aa039c2528d5d094e036c1d284e101ae037409980270476000406a800f01ce036c06e863d0006006c00540098002003c31d800580da039a000c0170012000c002800b02760184012803700760b240cc861302f600040324005801200142e7400980061a2c00781230015000e0148009000a000c28e920300da00d40088023095a00040318013012634646018c470cb600c2004c0030012005408a40098006147405b8045025e0014004816f008e05a40be806d00c6008c288800c801317e4004400d82e64462004c547016e04bc00281130cb200340a0802303fa1a1c0a24003801204c402b8003000a0024098805700c6227c097801901f200d40a085cf045a05b40674019800a015c034802100ed0026901801d0012001402b801880130024688401d81aa000a009c51102e63c5488381b921f90026901800f000a004c02b852d02b2075c01a8009000201f2009d20300da001444f80130002006603180350305004e00284ad025a144401c82f4801f00640098003800200442564001874a011c0088023094e18ec00583b5093a0ecc09d803d0082077412c8001006a00a4249839b000a003c34d80e70b46101c752801d240600bc27f81b30a22146c403851d039e118c0a18611045a09f40fa802b003e00c449c8003005a3bc200fcea510ea00c4001c003051e0a2c840400381da25ac002893902221e5406f801f0aae00fc0d0816702d6000c750401f82a2007c0b39010805f00a4002822d094e18ec0148005000201ec0b892030d36039c2d1800b027600d432486450c82008c02381f3029209e4018802b006624e417a802d81d6152c047401d8d3e00a491680c31215003e1d280470022008c253863b00160ed424e83b30276010421e8001006a00a432486450c820e6c00280490086007434e83290662039c901861102fe168c20380eb0a9601fc366871b0056003c0478111255a0bd2015c96b0d0e044c08a816f0c9e3dcc27a9170803b10f44b5813b000a03ec350822d04fe0a0c07f80f10a22009c00e81f50bc600bc015812f028214040164049845a050c0f984e104de00743504043874a011c0088023094e002c1da83b3027610f401a80290c82001402185e30c22066c0cc81cf0382454c0908511003a0784015800d0225010e1d280470022129c31d800b076a12741d9813b007a010421e81dd04b2000401a802905061a74194833101ce480c0bf85a3080e35b4752815d0086012c0278049019a03b40264049a406012425980ed025e3bc2027ce9b1d423a5473a878105563a12024c4b30091013629d8eb71dd61d7c1eb404b9d223a040c28eb48093480c097890f1d65010e0ae92031ada049c0388eb31e1e3a8477884b301dd0106002860a800703ac2a5807f0d8e1b243929253239e0284001811f01fa3d5c7ac8291258100fe3d987bb232a1d8427784f506ba032a000c147000100860aa8000803b03940004017815e0002009c09f000100460a98000800b00040a98001002202cc05a800500261fac3e580af094e005c5d0401380020044057801c800b000404d80010022001405780b3016a03942d181530016008425384ad057e44f409d8013032a0e6c13a82791eda085c2c592030012050405b811503fa06a438f8247031a061a008c00102be0042016cedd02f1004601480d901ce002c0088001005a054c25684a710ee004c0238610805b03e406c80e7001600a4008802c80673c4c2908f14805b00040a9800b01b2039c34e869b026a051c0168193015a045c0e1402f826200bc03a84f500e500ae03a8621005500be0488bb4805b0364073869d00161a6c14140298136000200bc05f0025002e000850b00da00bc2d1800b002e00a42568155029e03d2014c001002e002c017809b0052156c08e8033001600b2019c15b011a01ea014c095005e1ee40a78017001601b4285903703a240ca00bc00b005e01b403180b5002e1fcc069805900dd005e000806d0039002e000802f00da005c0058407003b054c2564017800201b420a80c08017000400580170052142c0368097041e249c81b81110e361b348198ec1008e00bc072809b00fa03ac1d2857300fe12bc020801d1ec64b3405e40178002011c04b802f01660394036809b039e02ec462852d0236054c95288fd045a005c018402f800200bc0a98076805f00040178097041e002c493850b005200cc01f8ec100da40dc088871b0d9a052c04d8617207a1da411f80eb010900fe000806d08120302019c001005e01b40ad8420805f0154016c00b0095005604b81a48017002c03581a5012e33d40178119006600b424580148067069404b8066805b000428e809b00a60404961802d1179005600a899c805f000403581a5012e33d4107800b0a3a01b404d850b004612b4253868709e610b401980c701ba00d40a3802e806b056c0004033800201b425381a5095a002c035842d004613cc343809719ea083c04d850b01a2034c0438105005f004c3e6805c8043011c0bb400b8a3a00bc000806d00ca056c010800b008e0ee4037400b83960494032806d1b46389c05c80130d3a002c0b24021800201b4011851d0a22026c010810f2406051c0ad84f30d0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34466 : (runProg 6 (evenMask 217) (s34466,get4 s34466 0) p34466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h80 h84 h85 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7334 u85 85),(R u1 Z3 1)⟩,⟨Z882,Z5037,Z882,Z882⟩,⟨(R u40 Z1836 40),(R Z5476 u107 107),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2816 126),Z6407,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z164,(R Z4272 u90 90),Z7604,Z164⟩,⟨(R Z1125 u85 85),(R (R Z5140 u84 84) u109 109),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u71 Z2022 71),(R Z5618 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3123 u122 122),Z6724,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z396 1),Z4548,Z7781,(R u1 Z396 1)⟩,⟨Z1427,Z5247,Z1427,Z1427⟩,⟨Z2402,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2402,Z2402⟩,⟨Z3446,(R Z6840 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z651 u109 109),(R Z4919 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5355 u90 90) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,Z6016,Z2640,Z2640⟩,⟨Z3666,Z6990,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z4100,Z7499,(R u65 Z20 65)⟩,⟨Z942,(R Z5066 u84 84),Z942,Z942⟩,⟨(R Z1869 u104 104),(R (R Z5508 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6472 u85 85),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨Z268,Z4327,(R Z7672 u85 85),Z268⟩,⟨(R u56 Z1195 56),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u106 Z2171 106),(R (R Z5652 u63 63) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6755,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4636 u109 109) u117 117),Z7831,(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1497 u85 85),(R Z5278 u107 107),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u40 Z2459 40),(R Z5818 u109 109),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3512,Z6865,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4944 u90 90) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1734 u42 42),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z6087,Z2665,Z2665⟩,⟨Z3735,(R Z7130 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4154 u84 84) u107 107),(R Z7527 u28 28),(R u1 Z36 1)⟩,⟨Z986,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z986,Z986⟩,⟨Z1924,(R (R Z5541 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2959 121),(R Z6548 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4380,Z7708,(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5194 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z5688,Z2247,Z2247⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z574 76),(R Z4679 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1574,(R Z5299 u117 117),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z5848 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z6889 u85 85),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z4978 u63 63) u127 127),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1761,(R (R Z5413 u90 90) u117 117),Z1761,Z1761⟩,⟨(R u56 Z2685 56),(R Z6188 u85 85),(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,Z7584,(R u65 Z69 65)⟩,⟨Z1083,(R Z5116 u84 84),Z1083,Z1083⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z3048 121),Z6644,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R (R Z4468 u63 63) u127 127),(R Z7751 u28 28),Z334⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨(R u76 Z2288 76),(R Z5726 u109 109),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3386,Z6817,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4729 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5327 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2607 u122 122),Z5918,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3619,Z6921,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z817 1),(R Z5004 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,⟨Z2735,Z6268,Z2735,Z2735⟩,⟨Z3839,Z7276,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3915,(R Z7360 u28 28),(R u1 Z7 1)⟩,⟨Z897,(R Z5043 u117 117),Z897,Z897⟩,⟨Z1848,(R (R Z5484 u109 109) u117 117),Z1848,Z1848⟩,⟨(R Z2851 u63 63),Z6416,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4292 u90 90),Z7617,(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5626 u109 109),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6735,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4596 u107 107),Z7793,(R u65 Z421 65)⟩,⟨Z1447,Z5252,Z1447,Z1447⟩,⟨(R Z2422 u63 63),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3454,(R Z6845 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z670,Z4925,Z670,Z670⟩,⟨(R u65 Z1689 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6029,Z2646,Z2646⟩,⟨Z3677,(R Z6997 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4119 u63 63) u127 127),(R Z7508 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5071 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1876,(R (R Z5520 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6492 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,Z4342,(R Z7690 u28 28),Z287⟩,⟨(R u56 Z1202 56),(R Z5176 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5657,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6760,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u106 Z484 106),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1535 126),(R Z5283 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u80 Z2490 80),(R (R Z5824 u109 109) u117 117),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3521,Z6870,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1743 106),(R (R Z5391 u90 90) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2670,Z6108,Z2670,Z2670⟩,⟨Z3754,Z7145,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u84 84),Z7548,(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R (R Z5093 u84 84) u107 107),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1931,(R Z5559 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6560 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4408 u117 117),Z7730,(R u7 Z316 7)⟩,⟨(R u121 Z1279 121),(R (R Z5199 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5694 u117 117),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4690 u63 63) u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1580,(R Z5308 u117 117),Z1580,Z1580⟩,⟨Z2564,Z5855,Z2564,Z2564⟩,⟨Z3591,Z6893,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4983 u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1787,(R Z5422 u107 107),Z1787,Z1787⟩,⟨Z2700,Z6204,Z2700,Z2700⟩,⟨Z3806,(R Z7238 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4228,(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5121 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5590 u109 109),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6672,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4490,(R Z7757 u28 28),(R u7 Z340 7)⟩,⟨Z1372,(R (R Z5221 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2310,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2310,Z2310⟩,⟨Z3413,(R Z6822 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4904 u84 84),Z609,Z609⟩,⟨Z1637,(R Z5338 u90 90),Z1637,Z1637⟩,⟨(R Z2612 u122 122),Z5964,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3635,Z6956,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R Z5008 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5450 u117 117),Z1822,Z1822⟩,⟨Z2772,Z6292,Z2772,Z2772⟩,⟨Z3860,(R Z7308 u85 85),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,Z7369,(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1858,(R Z5490 u117 117),Z1858,Z1858⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6440,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u90 90),Z7631,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2052 40),(R Z5634 u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 Z3191 62),Z6741,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4608 u107 107) u117 117),Z7806,(R u65 Z428 65)⟩,⟨Z1464,(R Z5259 u107 107),Z1464,Z1464⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3493,Z6850,Z3493,Z3493⟩⟩,⟨⟨(R u80 Z679 80),Z4931,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1698 65),(R Z5367 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6040,Z2656,Z2656⟩,⟨Z3696,Z7018,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4128 u84 84) u90 90),Z7514,(R u65 Z28 65)⟩,⟨Z971,(R (R Z5075 u84 84) u90 90),Z971,Z971⟩,⟨Z1894,Z5527,Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,Z4352,(R Z7695 u28 28),Z292⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5181 u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2196,(R (R Z5662 u63 63) u127 127),Z2196,Z2196⟩,⟨Z3321,(R Z6767 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u12 12),(R Z4658 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5290 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6879,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4959,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1750,(R (R Z5399 u90 90) u117 117),Z1750,Z1750⟩,⟨(R u56 Z2677 56),Z6136,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3763,Z7175,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u84 84),(R Z7569 u85 85),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5098 u84 84) u117 117),Z1044,Z1044⟩,⟨Z1949,Z5566,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6576,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4422,(R Z7738 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5204 u90 90) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3359,Z6807,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4704,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5314 u90 90),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2582,(R (R Z5862 u63 63) u127 127),Z2582,Z2582⟩,⟨Z3610,Z6898,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4990 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1791,Z5426,Z1791,Z1791⟩,⟨(R (R Z2717 u84 84) u120 120),Z6232,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3827,(R Z7250 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z5127 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5594 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,Z6712,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4508,(R Z7766 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,(R (R Z5234 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2320,Z5736,Z2320,Z2320⟩,⟨Z3422,Z6830,Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4908 u84 84),Z621,Z621⟩,⟨(R u80 Z1642 80),(R (R Z5343 u90 90) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2623,Z5980,Z2623,Z2623⟩,⟨Z3644,Z6964,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5025 u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,Z5457,Z1826,Z1826⟩,⟨(R u62 Z2781 62),(R Z6363 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,(R Z7322 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4076,Z7490,(R u1 Z16 1)⟩,⟨Z926,(R Z5059 u84 84),Z926,Z926⟩,⟨(R Z1865 u104 104),Z5497,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2885 56),(R (R Z6456 u28 28) u85 85),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4318,(R Z7641 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5165 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2105 u42 42),(R (R Z5642 u63 63) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3199 126),Z6751,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z440,(R (R (R Z4620 u63 63) u107 107) u127 127),Z7827,Z440⟩,⟨Z1476,(R Z5264 u117 117),Z1476,Z1476⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3503,Z6856,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z689 80),(R Z4939 u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z6068,Z2661,Z2661⟩,⟨Z3729,Z7092,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),Z7519,(R u65 Z32 65)⟩,⟨Z977,(R (R (R Z5080 u84 84) u90 90) u109 109),Z977,Z977⟩,⟨(R Z1920 u117 117),Z5535,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6528,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4366 u63 63) u127 127),Z7701,Z296⟩,⟨Z1235,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1235,Z1235⟩,⟨Z2206,(R Z5680 u109 109),Z2206,Z2206⟩,⟨Z3326,Z6777,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4670 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1556,(R Z5294 u117 117),Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z5838,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z746 71),Z4967,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1755 106),(R (R Z5404 u90 90) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,Z6168,Z2681,Z2681⟩,⟨Z3780,Z7202,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4191 u90 90),(R Z7576 u85 85),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5107 u84 84) u109 109),Z1076,Z1076⟩,⟨(R (R Z1971 u104 104) u110 110),Z5575,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),Z6600,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4450,(R Z7745 u28 28),(R u71 Z327 71)⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5719 u107 107),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3380,Z6812,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z588 76),(R Z4716 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1606,(R (R Z5319 u90 90) u109 109),Z1606,Z1606⟩,⟨Z2590,Z5890,Z2590,Z2590⟩,⟨Z3615,(R Z6905 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4997,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1814,Z5432,Z1814,Z1814⟩,⟨Z2725,Z6252,Z2725,Z2725⟩,⟨Z3832,Z7258,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,(R Z4256 u90 90),Z7599,Z141⟩,⟨Z1119,(R Z5133 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z5601,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3118 u122 122),(R Z6719 u85 85),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4530,Z7772,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R (R Z5742 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6836,Z3428,Z3428⟩⟩,⟨⟨Z646,(R Z4914 u84 84),Z646,Z646⟩,⟨(R u80 Z1651 80),(R Z5350 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2632,Z5996,Z2632,Z2632⟩,⟨Z3651,(R Z6979 u85 85),Z3651,Z3651⟩⟩,⟨⟨Z875,(R (R Z5032 u109 109) u117 117),Z875,Z875⟩,⟨(R u40 Z1830 40),(R (R Z5463 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2789 62),Z6380,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3874,Z7329,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,Z7344,(R u1 Z4 1)⟩,⟨Z884,(R Z5038 u117 117),Z884,Z884⟩,⟨(R u40 Z1837 40),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z2818 126),Z6408,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4278 u90 90) u107 107),Z7612,(R Z165 u12 12)⟩,⟨(R Z1126 u85 85),(R Z5141 u84 84),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u71 Z2023 71),(R Z5619 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4551 u63 63) u127 127),Z7783,(R u1 Z398 1)⟩,⟨(R u76 Z1430 76),(R Z5249 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2405,(R (R Z5752 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3447,(R Z6841 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R (R Z4920 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R u1 Z1668 1),(R Z5356 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2643,Z6020,Z2643,Z2643⟩,⟨Z3668,(R Z6993 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4102,(R Z7501 u85 85),(R u65 Z21 65)⟩,⟨Z943,(R Z5067 u84 84),Z943,Z943⟩,⟨(R Z1870 u104 104),Z5509,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6480 u85 85),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z269,Z4328,(R Z7685 u85 85),Z269⟩,⟨(R u56 Z1197 56),(R Z5172 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2177 106),(R Z5654 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3302 126),Z6756,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4642 u109 109),Z7840,(R u106 Z473 106)⟩,⟨(R Z1498 u85 85),(R Z5279 u107 107),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u40 Z2465 40),(R (R Z5819 u109 109) u117 117),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3515,Z6866,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R Z4945 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5388 u90 90) u107 107),Z1735,Z1735⟩,⟨Z2666,Z6092,Z2666,Z2666⟩,⟨Z3737,(R Z7135 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4156 u84 84) u107 107),(R Z7528 u28 28),(R u1 Z37 1)⟩,⟨Z989,(R Z5088 u84 84),Z989,Z989⟩,⟨(R u40 Z1925 40),(R (R Z5551 u107 107) u109 109),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2960 121),(R Z6553 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4386 u107 107),Z7714,(R u7 Z311 7)⟩,⟨(R u121 Z1274 121),(R Z5195 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,(R Z5689 u117 117),Z2248,Z2248⟩,⟨Z3335,(R Z6796 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z576 76),(R Z4680 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1577 u63 63),Z5301,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2547 121),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z787 80),Z4979,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1765,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2686,Z6192,Z2686,Z2686⟩,⟨Z3801,Z7218,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,Z7585,(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5118 u84 84) u107 107),Z1088,Z1088⟩,⟨Z1977,(R (R Z5586 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6652,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4472,(R Z7752 u28 28),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,(R Z5727 u109 109),Z2299,Z2299⟩,⟨Z3388,(R Z6818 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4730 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5332 u90 90) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),Z5930,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3620,Z6948,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),Z5005,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1819 40),(R Z5445 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2738,Z6272,Z2738,Z2738⟩,⟨Z3854,Z7277,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3939 u107 107),Z7366,(R u1 Z9 1)⟩,⟨Z909,Z5045,Z909,Z909⟩,⟨Z1852,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1852,Z1852⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6424,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z194,(R Z4294 u90 90),Z7622,Z194⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5628 u109 109) u117 117),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6737,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4598 u107 107),Z7794,(R u65 Z422 65)⟩,⟨Z1458,Z5253,Z1458,Z1458⟩,⟨(R Z2425 u63 63),(R Z5796 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,(R Z6846 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4926,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5364 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6031,Z2649,Z2649⟩,⟨Z3689,(R Z6999 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4120 u63 63) u127 127),(R Z7510 u85 85),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5521,Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z6495 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z289,Z4344,(R Z7691 u28 28),Z289⟩,⟨Z1203,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5658,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3317,Z6761,Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R (R Z4648 u63 63) u109 109) u127 127),Z493,Z493⟩,⟨(R u126 Z1536 126),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u80 Z2499 80),(R Z5826 u109 109),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3522,Z6871,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),Z4953,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R Z5395 u90 90) u109 109),Z1744,Z1744⟩,⟨(R u56 Z2671 56),Z6120,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3756,Z7154,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),Z7549,(R u1 Z41 1)⟩,⟨Z1032,(R Z5095 u84 84),Z1032,Z1032⟩,⟨(R u40 Z1935 40),(R Z5560 u109 109),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6564 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R Z7733 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R (R Z5200 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5696,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3353,Z6803,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4691 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1585,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1585,Z1585⟩,⟨Z2567,(R (R Z5856 u63 63) u127 127),Z2567,Z2567⟩,⟨Z3594,Z6894,Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4984,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1788,(R Z5423 u109 109),Z1788,Z1788⟩,⟨Z2706,Z6208,Z2706,Z2706⟩,⟨Z3823,Z7239,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4232,(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5123 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5591,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6692,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4494,(R Z7763 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1373,Z5224,Z1373,Z1373⟩,⟨Z2313,Z5732,Z2313,Z2313⟩,⟨Z3415,(R Z6825 u85 85),Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R Z4905 u84 84) u90 90),Z615,Z615⟩,⟨(R u80 Z1638 80),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2613,Z5968,Z2613,Z2613⟩,⟨Z3639,Z6957,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5011 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1823 40),(R (R Z5453 u63 63) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6356 u85 85),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3861,Z7309,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4060 u90 90),Z7379,(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5056 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1859,(R (R Z5493 u63 63) u127 127),Z1859,Z1859⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6445,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7633 u28 28) u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z5637 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6744,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4617 u63 63) u107 107) u127 127),Z7813,(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z5260 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5802 u107 107),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z680 80),(R Z4933 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1700 65),(R Z5368 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6048,Z2657,Z2657⟩,⟨Z3703,Z7050,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4132 u84 84),Z7515,(R u65 Z29 65)⟩,⟨Z973,(R (R Z5076 u84 84) u90 90),Z973,Z973⟩,⟨Z1895,(R (R Z5531 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R Z4355 u117 117),(R Z7696 u28 28),Z293⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2198,(R Z5674 u107 107),Z2198,Z2198⟩,⟨Z3322,Z6770,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u12 12),(R Z4660 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1553,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6880,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4960,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u106 Z1752 106),(R Z5401 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u56 Z2678 56),Z6144,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3775,(R Z7176 u85 85),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7571 u85 85),(R u65 Z62 65)⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨Z1956,(R Z5568 u117 117),Z1956,Z1956⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4434 u107 107),(R Z7741 u28 28),(R u71 Z322 71)⟩,⟨(R Z1312 u28 28),(R Z5206 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z5707 u63 63) u127 127),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3372,(R Z6808 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4706 u63 63) u127 127),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5315 u90 90),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2584,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2584,Z2584⟩,⟨Z3611,Z6899,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z800 80),Z4991,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1794,(R Z5427 u117 117),Z1794,Z1794⟩,⟨(R (R Z2718 u84 84) u120 120),Z6240,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3828,(R Z7253 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4251 u63 63) u127 127),(R Z7595 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R Z5129 u84 84) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z6713,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4510 u63 63) u127 127),(R Z7767 u28 28),(R u71 Z363 71)⟩,⟨Z1388,(R Z5238 u107 107),Z1388,Z1388⟩,⟨(R u62 Z2351 62),(R (R Z5737 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z6831,Z3424,Z3424⟩⟩,⟨⟨Z623,(R Z4910 u84 84),Z623,Z623⟩,⟨(R u80 Z1644 80),(R (R Z5344 u90 90) u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2625,(R Z5984 u85 85),Z2625,Z2625⟩,⟨Z3645,(R Z6973 u85 85),Z3645,Z3645⟩⟩,⟨⟨(R Z859 u85 85),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1827,Z5458,Z1827,Z1827⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6368,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3866,Z7323,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨Z938,(R Z5060 u84 84),Z938,Z938⟩,⟨(R Z1866 u104 104),(R (R Z5498 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6460 u85 85),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨Z247,Z4319,(R (R Z7650 u28 28) u85 85),Z247⟩,⟨(R u7 Z1149 7),(R (R Z5166 u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5643 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3201 126),(R Z6752 u85 85),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z446,(R Z4624 u109 109),Z7828,Z446⟩,⟨Z1485,Z5266,Z1485,Z1485⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3505,Z6859,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z692 80),(R Z4940 u90 90),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1712,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1712,Z1712⟩,⟨Z2662,Z6072,Z2662,Z2662⟩,⟨Z3730,Z7096,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),Z7520,(R u65 Z33 65)⟩,⟨Z980,(R (R Z5081 u84 84) u90 90),Z980,Z980⟩,⟨(R (R Z1921 u109 109) u117 117),Z5536,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6532,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R Z4367 u63 63) u127 127),Z7702,Z297⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5683 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3327,Z6778,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4671 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1558,Z5296,Z1558,Z1558⟩,⟨(R u57 Z2524 57),(R Z5839 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z6885,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),Z4968,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1756 106),(R Z5406 u90 90),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2682,Z6172,Z2682,Z2682⟩,⟨Z3783,(R Z7203 u85 85),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4192 u90 90),(R Z7577 u85 85),(R u65 Z66 65)⟩,⟨Z1077,(R Z5108 u84 84),Z1077,Z1077⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5576 u63 63) u127 127),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3033 57),Z6604,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R Z7746 u28 28),(R u71 Z329 71)⟩,⟨Z1353,(R Z5213 u107 107),Z1353,Z1353⟩,⟨Z2285,(R (R Z5721 u107 107) u117 117),Z2285,Z2285⟩,⟨Z3382,Z6814,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5320 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2598,Z5902,Z2598,Z2598⟩,⟨Z3616,Z6918,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z808 80),(R Z4998 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1815 u107 107),Z5436,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2729,(R Z6256 u28 28),Z2729,Z2729⟩,⟨Z3833,Z7261,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z160,(R Z4260 u90 90),Z7601,Z160⟩,⟨Z1121,(R Z5136 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3119 u122 122),Z6720,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z387,Z4534,Z7778,Z387⟩,⟨Z1392,(R Z5243 u117 117),Z1392,Z1392⟩,⟨(R u62 Z2364 62),(R Z5743 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z6837,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u109 109),(R Z4915 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1654,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1654,Z1654⟩,⟨Z2633,Z6001,Z2633,Z2633⟩,⟨Z3661,(R Z6980 u85 85),Z3661,Z3661⟩⟩,⟨⟨Z877,(R Z5034 u109 109),Z877,Z877⟩,⟨(R u40 Z1831 40),(R (R Z5473 u107 107) u109 109),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2790 62),Z6392,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,Z7330,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7355 u28 28),(R u1 Z5 1)⟩,⟨Z885,Z5040,Z885,Z885⟩,⟨Z1846,(R Z5481 u109 109),Z1846,Z1846⟩,⟨Z2825,(R Z6411 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z166 u12 12),(R Z4290 u90 90),Z7614,(R Z166 u12 12)⟩,⟨(R Z1127 u85 85),(R Z5142 u84 84),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z2024 u104 104),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6731,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4590 u107 107) u109 109),Z7785,(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),(R Z5250 u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2406,(R (R Z5790 u107 107) u109 109),Z2406,Z2406⟩,⟨Z3451,(R Z6842 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z657,(R Z4921 u90 90),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5358 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6024,Z2644,Z2644⟩,⟨Z3670,(R Z6994 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),(R Z7503 u85 85),(R u65 Z22 65)⟩,⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨Z1871,(R Z5513 u109 109),Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z6484 u85 85),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R Z4334 u107 107),(R Z7688 u28 28),Z270⟩,⟨Z1199,(R Z5173 u84 84),Z1199,Z1199⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5655 u109 109),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z6757,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4644 u109 109),Z7849,(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1499 u85 85),(R Z5280 u107 107),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5821 u109 109),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3517,Z6867,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4946 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1740 106),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u56 Z2667 56),Z6100,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3739,Z7141,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u84 84),(R Z7529 u28 28),(R u1 Z38 1)⟩,⟨(R Z992 u28 28),(R Z5090 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 Z1926 40),(R Z5552 u107 107),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2961 121),(R Z6555 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4392 u109 109),Z7716,(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5196 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z5691,Z2250,Z2250⟩,⟨Z3341,Z6799,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4686,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1578 u63 63),(R (R Z5302 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2548 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z6891 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z788 80),Z4980,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1773,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1773,Z1773⟩,⟨Z2694,(R Z6196 u28 28),Z2694,Z2694⟩,⟨Z3803,Z7220,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,Z7586,(R u65 Z71 65)⟩,⟨Z1089,(R (R Z5119 u84 84) u109 109),Z1089,Z1089⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5587,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3071,Z6664,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4478 u107 107),(R Z7753 u28 28),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5218 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,(R (R Z5728 u109 109) u117 117),Z2304,Z2304⟩,⟨Z3390,(R (R Z6819 u28 28) u85 85),Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4731 u63 63) u127 127),Z599,Z599⟩,⟨Z1634,(R Z5333 u90 90),Z1634,Z1634⟩,⟨(R Z2610 u122 122),Z5956,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,Z6950,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z828 1),Z5006,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z5447,Z1820,Z1820⟩,⟨Z2740,Z6280,Z2740,Z2740⟩,⟨Z3858,Z7288,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3966,Z7367,(R u1 Z10 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5046 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,Z5488,Z1853,Z1853⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6428,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4296 u90 90),Z7627,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2045 40),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u62 Z3181 62),(R Z6738 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4600 u107 107),Z7796,(R u65 Z424 65)⟩,⟨Z1459,(R Z5254 u117 117),Z1459,Z1459⟩,⟨(R Z2426 u63 63),(R Z5797 u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3458,(R Z6847 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4929 u109 109),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5365 u90 90) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6032,Z2651,Z2651⟩,⟨Z3690,Z7005,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4122 u84 84),(R Z7512 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5073 u84 84) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1888,(R Z5524 u109 109),Z1888,Z1888⟩,⟨(R u57 Z2944 57),(R Z6496 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z290,Z4346,(R Z7693 u28 28),Z290⟩,⟨Z1222,(R Z5178 u84 84),Z1222,Z1222⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5659 u117 117),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3318,Z6763,Z3318,Z3318⟩⟩,⟨⟨Z512,Z4654,Z512,Z512⟩,⟨(R u126 Z1541 126),(R Z5285 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3524,Z6872,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4955,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u106 Z1746 106),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2672 56),(R Z6124 u85 85),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3757,Z7155,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u84 84),Z7561,(R u1 Z42 1)⟩,⟨Z1038,(R Z5096 u84 84),Z1038,Z1038⟩,⟨(R u40 Z1937 40),(R (R Z5562 u109 109) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4419 u63 63) u127 127),(R Z7734 u28 28),(R u71 Z318 71)⟩,⟨(R Z1282 u90 90),(R Z5201 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5697 u63 63) u127 127),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3355,Z6804,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4692 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1591,(R (R Z5312 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2570,(R Z5858 u117 117),Z2570,Z2570⟩,⟨Z3595,Z6895,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4985,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1789,Z5424,Z1789,Z1789⟩,⟨(R (R Z2714 u84 84) u120 120),Z6212,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3824,Z7246,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4239 u117 117),(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5125 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6700,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4496,(R Z7764 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1375,(R Z5227 u109 109),Z1375,Z1375⟩,⟨Z2316,Z5733,Z2316,Z2316⟩,⟨Z3417,(R Z6826 u85 85),Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4906 u84 84),Z618,Z618⟩,⟨(R u80 Z1640 80),(R Z5340 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2619,Z5976,Z2619,Z2619⟩,⟨Z3641,(R Z6959 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5021 u107 107) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1824 40),(R Z5455 u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u62 Z2777 62),Z6359,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7317,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4064,Z7392,(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1860,Z5494,Z1860,Z1860⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6448,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7634 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5639 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),Z6748,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7817,(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5261,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5803 u107 107) u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z681 80),(R Z4937 u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1701 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6056 u85 85),Z2658,Z2658⟩,⟨Z3725,Z7082,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4134 u84 84),Z7516,(R u65 Z30 65)⟩,⟨Z974,(R (R Z5077 u84 84) u90 90),Z974,Z974⟩,⟨Z1897,(R Z5533 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2948 57),Z6521,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z294,(R Z4356 u117 117),Z7698,Z294⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5183 u84 84) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2200,(R (R Z5676 u107 107) u117 117),Z2200,Z2200⟩,⟨Z3323,Z6772,Z3323,Z3323⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1554,Z5292,Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3534,Z6881,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R Z4962 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1753 106),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2679 56),Z6148,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3776,Z7179,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7572 u85 85),(R u65 Z63 65)⟩,⟨Z1047,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨Z1957,(R (R Z5571 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z6592,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4440 u109 109),(R Z7742 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2282 106),(R (R Z5717 u107 107) u109 109),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3373,Z6809,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4707 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5316 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2585,(R (R Z5868 u63 63) u127 127),Z2585,Z2585⟩,⟨Z3613,Z6900,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4994 u109 109),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1797,(R (R Z5430 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2722,Z6244,Z2722,Z2722⟩,⟨Z3829,(R Z7254 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4252 u63 63) u127 127),(R Z7596 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R Z5131 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1996 7),(R Z5599 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3116,Z6714,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4524 u109 109),(R Z7768 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1389,(R Z5239 u109 109),Z1389,Z1389⟩,⟨(R u62 Z2356 62),(R Z5739 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z6832,Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R Z4912 u84 84) u107 107),Z625,Z625⟩,⟨(R u80 Z1649 80),(R Z5345 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2629,Z5988,Z2629,Z2629⟩,⟨Z3647,(R Z6976 u85 85),Z3647,Z3647⟩⟩,⟨⟨Z864,(R Z5029 u109 109),Z864,Z864⟩,⟨Z1828,(R Z5460 u117 117),Z1828,Z1828⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6372,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3868,Z7325,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4086 u107 107),Z7494,(R u1 Z18 1)⟩,⟨Z940,(R Z5061 u84 84),Z940,Z940⟩,⟨(R Z1867 u104 104),(R (R Z5502 u63 63) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6464 u85 85),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨Z265,Z4322,(R Z7656 u85 85),Z265⟩,⟨Z1182,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5646 u63 63) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3203 126),Z6753,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z457,(R Z4630 u109 109),Z7829,Z457⟩,⟨(R Z1495 u85 85),(R (R Z5267 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2454,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2454,Z2454⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨(R Z703 u110 110),(R Z4941 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1718,(R (R Z5383 u90 90) u107 107),Z1718,Z1718⟩,⟨Z2663,Z6076,Z2663,Z2663⟩,⟨Z3732,(R Z7097 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4146 u84 84),Z7521,(R u65 Z34 65)⟩,⟨Z982,(R (R Z5082 u84 84) u90 90),Z982,Z982⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5538 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6536 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R (R Z4368 u63 63) u127 127),Z7703,Z298⟩,⟨(R u57 Z1242 57),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2208,Z2208⟩,⟨Z3328,Z6793,Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4672 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1559,(R (R Z5297 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2535 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6887,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R Z4971 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1757,Z1757⟩,⟨(R u56 Z2683 56),Z6180,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3784,Z7204,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R Z7578 u28 28),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5111 u84 84) u117 117),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5577 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3034 57),Z6628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4466 u63 63) u127 127),(R Z7747 u28 28),(R u71 Z331 71)⟩,⟨Z1358,(R Z5214 u109 109),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3384,Z6815,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5321 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z5906 u85 85),Z2602,Z2602⟩,⟨Z3617,Z6919,Z3617,Z3617⟩⟩,⟨⟨Z811,(R (R Z5001 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1816 u107 107),Z5437,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2731,Z6260,Z2731,Z2731⟩,⟨Z3835,Z7262,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4264 u90 90),Z7602,(R Z162 u12 12)⟩,⟨(R Z1123 u85 85),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u71 Z2019 71),(R Z5604 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u122 122),(R Z6721 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4536,Z7779,(R u1 Z389 1)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨(R u62 Z2368 62),(R (R Z5746 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z6838,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u109 109),(R Z4916 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1659,(R Z5352 u90 90),Z1659,Z1659⟩,⟨Z2634,Z6004,Z2634,Z2634⟩,⟨Z3663,(R Z6982 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z879,(R (R (R Z5035 u63 63) u109 109) u127 127),Z879,Z879⟩,⟨Z1833,(R Z5474 u107 107),Z1833,Z1833⟩,⟨(R u62 Z2792 62),Z6400,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3876,(R Z7332 u85 85),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),(R Z7359 u28 28),(R u1 Z6 1)⟩,⟨Z887,(R (R Z5041 u63 63) u127 127),Z887,Z887⟩,⟨Z1847,(R Z5482 u109 109),Z1847,Z1847⟩,⟨(R u56 Z2826 56),(R Z6412 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4291 u90 90),Z7615,(R u76 Z185 76)⟩,⟨Z1128,(R Z5143 u84 84),Z1128,Z1128⟩,⟨(R u40 Z2041 40),(R Z5625 u109 109),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6734,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4592 u107 107) u109 109),Z7791,(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5251,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2412,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2412,Z2412⟩,⟨Z3452,(R Z6844 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z659,Z4922,Z659,Z659⟩,⟨(R u1 Z1675 1),(R Z5361 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,Z6028,Z2645,Z2645⟩,⟨Z3675,(R Z6995 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4116,(R Z7505 u85 85),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5069 u84 84) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1873,(R Z5517 u117 117),Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R Z6488 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,(R Z4340 u109 109),(R Z7689 u28 28),Z271⟩,⟨(R u56 Z1200 56),(R (R Z5174 u84 84) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5656,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z6758,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7852,(R u106 (R u76 Z481 76) 106)⟩,⟨(R u126 Z1530 126),(R (R Z5281 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u80 Z2487 80),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3519,Z6868,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4950 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R (R Z5390 u90 90) u109 109),Z1741,Z1741⟩,⟨Z2668,Z6104,Z2668,Z2668⟩,⟨Z3750,Z7142,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u84 84),Z7536,(R u1 Z39 1)⟩,⟨(R Z994 u28 28),(R Z5091 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u40 Z1928 40),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2962 121),(R Z6556 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4400,Z7727,(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5197 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R (R Z5692 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3351,Z6800,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4688,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1579 u63 63),(R (R Z5306 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2560,(R Z5853 u117 117),Z2560,Z2560⟩,⟨Z3589,Z6892,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4982 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1779,Z5420,Z1779,Z1779⟩,⟨Z2695,Z6200,Z2695,Z2695⟩,⟨Z3805,Z7224,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z88,(R Z4224 u109 109),(R Z7588 u28 28),Z88⟩,⟨(R Z1098 u30 30),(R Z5120 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5589 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z3092 u64 64),Z6668,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4484 u109 109),(R Z7755 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,(R Z5730 u109 109),Z2308,Z2308⟩,⟨Z3412,(R Z6820 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z603,(R (R Z4732 u63 63) u127 127),Z603,Z603⟩,⟨(R u80 Z1635 80),(R Z5335 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2611 u122 122),Z5960,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3633,Z6955,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z830 1),Z5007,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨Z2744,Z6284,Z2744,Z2744⟩,⟨Z3859,Z7289,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4052 u84 84),Z7368,(R u1 Z11 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5050 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1854,Z5489,Z1854,Z1854⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6436,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4306 u90 90),Z7630,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5632,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u62 Z3182 62),Z6740,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),Z7799,(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5257 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2427 u63 63),(R (R Z5798 u107 107) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3489,Z6849,Z3489,Z3489⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4930,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),(R Z5366 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6036,Z2652,Z2652⟩,⟨Z3691,Z7006,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4124 u84 84),Z7513,(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R (R Z5074 u84 84) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1893,Z5525,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,Z4348,(R Z7694 u28 28),Z291⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5179 u84 84) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2194,Z5661,Z2194,Z2194⟩,⟨Z3319,Z6765,Z3319,Z3319⟩⟩,⟨⟨(R Z514 u12 12),Z4656,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1542 126),(R (R Z5288 u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R (R Z5828 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3528,Z6878,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4958 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u106 Z1749 106),(R Z5397 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 Z2673 56),Z6128,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3762,Z7167,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4176 u84 84) u117 117),(R (R Z7568 u28 28) u85 85),(R u1 Z43 1)⟩,⟨Z1041,(R Z5097 u84 84),Z1041,Z1041⟩,⟨(R u40 Z1939 40),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6572,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4420 u63 63) u127 127),(R Z7737 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5202 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2279 106),(R (R Z5701 u63 63) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3357,(R Z6806 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z582 76),(R Z4696 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1600 u87 87),(R Z5313 u90 90),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2581,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2581,Z2581⟩,⟨Z3609,Z6897,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4987 u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1790,Z5425,Z1790,Z1790⟩,⟨(R (R Z2715 u84 84) u120 120),Z6224,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3826,(R Z7248 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4240 u117 117),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5593,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3105,Z6708,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z361 71),(R Z4500 u117 117),(R Z7765 u28 28),(R u71 Z361 71)⟩,⟨Z1384,(R Z5231 u117 117),Z1384,Z1384⟩,⟨Z2318,(R Z5734 u117 117),Z2318,Z2318⟩,⟨Z3420,(R Z6829 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z620,(R Z4907 u84 84),Z620,Z620⟩,⟨Z1641,(R Z5341 u90 90),Z1641,Z1641⟩,⟨Z2620,Z5977,Z2620,Z2620⟩,⟨Z3642,(R Z6961 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R Z5023 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1825 40),(R Z5456 u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u62 Z2780 62),Z6360,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,(R Z7320 u85 85),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R Z7489 u85 85),(R u1 Z15 1)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨Z1864,(R Z5495 u117 117),Z1864,Z1864⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6452 u85 85),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,(R Z7639 u85 85),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z5641,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6750,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z436,(R (R (R Z4619 u63 63) u107 107) u127 127),Z7822,Z436⟩,⟨(R Z1472 u30 30),Z5262,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3501,Z6855,Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z4938 u90 90),Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6060,Z2660,Z2660⟩,⟨Z3727,Z7084,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),Z7518,(R u65 Z31 65)⟩,⟨Z976,(R (R (R Z5079 u84 84) u90 90) u107 107),Z976,Z976⟩,⟨(R Z1919 u109 109),(R Z5534 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,Z4364,Z7699,Z295⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5185 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2202,(R (R (R Z5679 u63 63) u107 107) u127 127),Z2202,Z2202⟩,⟨Z3324,Z6775,Z3324,Z3324⟩⟩,⟨⟨Z519,Z4668,Z519,Z519⟩,⟨Z1555,Z5293,Z1555,Z1555⟩,⟨(R u57 Z2516 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,Z6882,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4965 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5403 u90 90),Z1754,Z1754⟩,⟨Z2680,Z6160,Z2680,Z2680⟩,⟨Z3778,Z7185,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7575 u85 85),(R u65 Z64 65)⟩,⟨Z1049,(R Z5102 u84 84),Z1049,Z1049⟩,⟨Z1969,(R Z5573 u117 117),Z1969,Z1969⟩,⟨(R u57 Z3022 57),Z6596,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4442,(R Z7744 u28 28),(R u71 Z326 71)⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z5718 u107 107),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3375,Z6811,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4708 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5318 u90 90) u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2586,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2586,Z2586⟩,⟨Z3614,Z6904,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4995,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1813 u107 107),Z5431,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,(R Z6248 u85 85),Z2723,Z2723⟩,⟨Z3830,(R Z7255 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4254 u90 90),Z7598,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5132 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z5600 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,Z6717,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z366 71),Z4528,Z7769,(R u71 Z366 71)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨(R u62 Z2358 62),Z5741,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z6835,Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R Z4913 u84 84) u109 109),Z631,Z631⟩,⟨Z1650,(R Z5346 u90 90),Z1650,Z1650⟩,⟨Z2630,(R Z5992 u28 28),Z2630,Z2630⟩,⟨Z3649,(R Z6978 u85 85),Z3649,Z3649⟩⟩,⟨⟨Z873,(R Z5030 u109 109),Z873,Z873⟩,⟨(R u40 Z1829 40),Z5462,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6376,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3873,Z7326,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,Z7497,(R u65 Z19 65)⟩,⟨Z941,(R (R Z5064 u84 84) u107 107),Z941,Z941⟩,⟨Z1868,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1868,Z1868⟩,⟨(R u56 (R u40 Z2894 40) 56),(R Z6468 u85 85),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨Z267,Z4325,(R Z7665 u85 85),Z267⟩,⟨Z1193,(R (R Z5170 u84 84) u109 109),Z1193,Z1193⟩,⟨(R u106 Z2164 106),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3208 126),(R Z6754 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4635 u109 109) u117 117),Z7830,(R (R Z462 u12 12) u42 42)⟩,⟨Z1496,(R (R Z5277 u107 107) u109 109),Z1496,Z1496⟩,⟨(R u40 Z2456 40),(R Z5817 u109 109),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3509,Z6863,Z3509,Z3509⟩⟩,⟨⟨Z705,(R (R Z4943 u90 90) u107 107),Z705,Z705⟩,⟨Z1724,(R (R Z5384 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2664,Z6080,Z2664,Z2664⟩,⟨Z3733,Z7126,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4148 u84 84),(R Z7524 u28 28),Z35⟩,⟨Z983,(R (R Z5086 u84 84) u90 90),Z983,Z983⟩,⟨(R (R Z1923 u109 109) u117 117),Z5540,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6544 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4376,Z7705,(R u7 Z304 7)⟩,⟨(R u57 Z1245 57),(R Z5193 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z5687,Z2242,Z2242⟩,⟨Z3331,(R Z6794 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4674,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1564,Z5298,Z1564,Z1564⟩,⟨(R u121 Z2541 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,Z6888,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z751 71),Z4972,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1758 106),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2684 56),Z6184,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3786,Z7216,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,Z7581,(R u65 Z68 65)⟩,⟨Z1082,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R (R Z5580 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),Z6632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4467 u63 63) u127 127),(R Z7750 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1359,Z5215,Z1359,Z1359⟩,⟨(R u76 Z2287 76),(R Z5725 u109 109),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3385,Z6816,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2605,Z5910,Z2605,Z2605⟩,⟨Z3618,(R Z6920 u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z814 1),(R Z5003 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R (R Z5442 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,Z6264,Z2732,Z2732⟩,⟨Z3837,Z7274,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4266 u90 90),Z7603,(R Z163 u12 12)⟩,⟨(R Z1124 u85 85),(R (R Z5139 u84 84) u107 107),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u71 Z2021 71),(R (R Z5607 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3121 u122 122),Z6722,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4540 u117 117),Z7780,(R u1 Z392 1)⟩,⟨(R u76 Z1426 76),(R (R Z5246 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,(R Z5748 u117 117),Z2401,Z2401⟩,⟨Z3443,(R Z6839 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4917 u84 84) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6008,Z2635,Z2635⟩,⟨Z3665,Z6988,Z3665,Z3665⟩⟩,⟨⟨Z881,Z5036,Z881,Z881⟩,⟨(R u40 Z1835 40),(R Z5475 u107 107),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u126 Z2815 126),(R Z6404 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3877,(R (R Z7333 u28 28) u85 85),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34466 ok34466)
