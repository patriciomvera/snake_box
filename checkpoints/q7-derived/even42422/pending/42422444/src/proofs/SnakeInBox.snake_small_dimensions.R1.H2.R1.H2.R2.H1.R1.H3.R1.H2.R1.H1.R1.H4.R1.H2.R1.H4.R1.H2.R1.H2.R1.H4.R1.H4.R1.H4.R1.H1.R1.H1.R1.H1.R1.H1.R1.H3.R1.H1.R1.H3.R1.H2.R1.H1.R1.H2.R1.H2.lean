import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469643) (lf 7969903248337021779988) (lf 90117)) (node (lf 58827026571307) (lf 7822194192156302082076) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 126450682921032) (lf 6375989323) (lf 6375989323)) (node (lf 206716307046488) (lf 6051162634893771505672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1122438) (lf 119855827861562) (lf 7969786158045244817434) (lf 1122438)) (node (lf 4362477585) (lf 9371927859933582409756) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825607806998102042) (lf 1144030862041235540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 828752500516749320) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 119856096428122) (lf 7453250308979743342630) (lf 117108525670533)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 1130534357749841932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 704570) (lf 891820485338775620) (lf 14966579355)) (node (lf 55531042054213) (lf 125351037075514) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 137999715991588) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457387) (lf 891789699013197836) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138823) (lf 774704907143184412) (lf 855766396733489174) (lf 1138823)) (node (lf 24741897609229) (lf 85767007715356) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 1026940568519524424) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 6493920521460625080328) (lf 893021) (lf 893021))) (node (node (lf 81000834017446539126980612) (lf 1026926274868150283) (lf 101166210138144) (lf 81000834017446539126980612)) (node (lf 20669939748) (lf 1026915279751823404) (lf 20669939748) (lf 20669939748)) (node (lf 1810651) (lf 1035947768177016922) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 1144040758518464614) (lf 7453340380972290916390) (lf 819742003734659206)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407143297191) (lf 1130493676490096662) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490121) (lf 7453160222693544607756) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 622664) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1117012562409111610) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007699) (lf 1130507971483648042) (lf 1007699) (lf 1007699)) (node (lf 3408249) (lf 7231817312605183361044) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 85769020735495) (lf 101165136936982) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 954848888547246108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 1026937269984591948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 7010438362724686807048) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433739) (lf 9060401228) (lf 111057654333472) (lf 1433739)) (node (lf 101717107957927) (lf 94563771940908) (lf 101717107957927) (lf 101717107957927)) (node (lf 139652943790238) (lf 1130500272620437512) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309863) (lf 882806691161735176) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615114) (lf 126454307012636) (lf 7969786166841337839658) (lf 981871590655615114)) (node (lf 106115691421881) (lf 1144014369366655030) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032777) (lf 1130494776270176282) (lf 8121032777) (lf 8121032777)) (node (lf 3490133) (lf 855760899175350284) (lf 3490133) (lf 3490133))) (node (node (lf 125905692565637) (lf 17046683724) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1035933474257174592) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056403) (lf 138001998348358) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 94567328989228) (lf 909811792090497050) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 954848888681562140) (lf 7449600047) (lf 7449600047)) (node (lf 1549287205854937160) (lf 1144039658134208588) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3318163) (lf 7453178234893030866952) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 136352328261814) (lf 954857686116761644) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1103463281961631756) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8191237149027105013768) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651873420) (lf 139649520484396) (lf 104465953521726) (lf 990895282651873420)) (node (lf 5570650179) (lf 1026926274868150330) (lf 5570650179) (lf 5570650179)) (node (lf 7315742797) (lf 138001460477984) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 7305658327697637818380) (lf 3277151) (lf 3277151))) (node (node (lf 1035927981061849222) (lf 14630600794) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 1130514570432561222) (lf 8523800631) (lf 8523800631)) (node (lf 1138746) (lf 7969786154746709934100) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 155655) (lf 15301959780) (lf 972858890352525332) (lf 155655)) (node (lf 90067113590792198824411146) (lf 8486276978811053899804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 116554004594760) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 7231754255613330292744) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 352267) (lf 125353654517818) (lf 972878684917268506) (lf 352267)) (node (lf 12953460911) (lf 1144000075715657756) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956933029675210) (lf 1117012562409111638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 7453223270889304653832) (lf 3326223) (lf 3326223))) (node (node (lf 116558232961156) (lf 1144034160575987723) (lf 7453277330577507614758) (lf 116558232961156)) (node (lf 69823350956091) (lf 100060390441014) (lf 69823350956091) (lf 69823350956091)) (node (lf 65428391796839) (lf 1130493676355878932) (lf 65428391796839) (lf 65428391796839)) (node (lf 3522881) (lf 6272559594774731063308) (lf 3522881) (lf 3522881))) (node (node (lf 999903581552459926) (lf 868410) (lf 909835983359918150) (lf 999903581552459926)) (node (lf 125908377182403) (lf 139646433067066) (lf 125908377182403) (lf 125908377182403)) (node (lf 140203773452463) (lf 134702523793446) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244399) (lf 5682272796012252938260) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1204363) (lf 864776894657298443) (lf 6493992586751244533782) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1026906483658801180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200349672429731908) (lf 1144034160575987784) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056381) (lf 7305577260705321746440) (lf 2056381) (lf 2056381))) (node (node (lf 774704907278172292) (lf 1116998268757737483) (lf 101166478606368) (lf 774704907278172292)) (node (lf 1499191) (lf 864785691287486508) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 9372063008604333998182) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 828755799051681800) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 139647305891946) (lf 882796793409601574) (lf 50029725442067)) (node (lf 140200551833775) (lf 100061330079798) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108012517094375590) (lf 138001058545686) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260747) (lf 6272586616372495335436) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 15301640264) (lf 12013854883) (lf 12013854883)) (node (lf 13356253318) (lf 1144039658134208570) (lf 13356253318) (lf 13356253318)) (node (lf 679987) (lf 1130525563669954602) (lf 679987) (lf 679987)) (node (lf 3506553) (lf 693635713455046676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 1144000075715018763) (lf 8191246163922941165590) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1035913683047874588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775720983) (lf 119852807929932) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 7969669054559328321544) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95668115947654) (lf 126453166161996) (lf 828753601907441700) (lf 95668115947654)) (node (lf 101717107859607) (lf 94565114118188) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899970264) (lf 1130511267736879112) (lf 14899970264) (lf 14899970264)) (node (lf 3260715) (lf 999900281473581064) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 100067101294636) (lf 101166479114282) (lf 18143888236565)) (node (lf 869299194305118384) (lf 8486529194683838267446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930564976683) (lf 1130507970409906202) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178841) (lf 972854491231813644) (lf 3178841) (lf 3178841))) (node (node (lf 125355399856260) (lf 126458065109076) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098123517960) (lf 954868679756578880) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1728691) (lf 16845832296) (lf 1728691) (lf 1728691)) (node (lf 1105931) (lf 7969732111551181389844) (lf 1105931) (lf 1105931)))) (node (node (node (lf 319495) (lf 100064886882358) (lf 7305649328194964455450) (lf 319495)) (node (lf 16040468655) (lf 954848890023739420) (lf 16040468655) (lf 16040468655)) (node (lf 16644776148) (lf 139646433312844) (lf 16644776148) (lf 16644776148)) (node (lf 3547567) (lf 738665108095631368) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 125353386082390) (lf 909828290805055524) (lf 5570256915)) (node (lf 16644571321) (lf 1116987273641639980) (lf 16644571321) (lf 16644571321)) (node (lf 59930430971973) (lf 137998104789004) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 8191246156226359771144) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 116560447045686) (lf 972886383511928902) (lf 2214846491)) (node (lf 14161584323) (lf 5100863546) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 16845176864) (lf 7315497005) (lf 7315497005)) (node (lf 3228003) (lf 7969759128750899150860) (lf 3228003) (lf 3228003))) (node (node (lf 2617548809) (lf 15301689444) (lf 2617548809) (lf 2617548809)) (node (lf 119860392116362) (lf 9371927879724791709760) (lf 119860392116362) (lf 119860392116362)) (node (lf 17114800375) (lf 1130534361642156102) (lf 17114800375) (lf 17114800375)) (node (lf 1138760) (lf 972878684514615316) (lf 1138760) (lf 1138760))))) (node (node (node (node (lf 548883) (lf 868363) (lf 6125012669280108625942) (lf 548883)) (node (lf 783720904639398026) (lf 7822239228152575868956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 116555346772040) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 8190984947447971807240) (lf 1040507) (lf 1040507))) (node (node (lf 1400971) (lf 9329000506) (lf 8191264180520473935898) (lf 1400971)) (node (lf 450611) (lf 8412535047308448284716) (lf 450611) (lf 450611)) (node (lf 9224371956382669815962) (lf 1144039658134208598) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077))) (node (node (lf 10256632915856606773254) (lf 1117018059967332363) (lf 882806693175001126) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 1035927976698921014) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808136231) (lf 138001058529300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7231790286609372577804) (lf 3162439) (lf 3162439))) (node (node (lf 1297071879269629968) (lf 12885524544) (lf 999907975907491910) (lf 1297071879269629968)) (node (lf 125357547602052) (lf 116555346772026) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958065) (lf 1103490771497566246) (lf 1958065) (lf 1958065)) (node (lf 3482023) (lf 7453160227091591118868) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 828753600967917590) (lf 1597587)) (node (lf 103915460059301) (lf 864776895462899740) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530437) (lf 1144039658134208584) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941693) (lf 666607518621007880) (lf 1941693) (lf 1941693))) (node (node (lf 139275) (lf 116553870278663) (lf 108863999754272) (lf 139275)) (node (lf 34638307581975) (lf 8043645201829859950636) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1130484879457419272) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8191120055436793167880) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 10469457948) (lf 909818391173873702) (lf 85232590831888008332066826)) (node (lf 1144019871287656606) (lf 954863182198439990) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731273498697) (lf 1103490770423824406) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391821) (lf 7231817308207136849932) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 17046683720) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 136347495776314) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 1130507971886301232) (lf 2007267) (lf 2007267)) (node (lf 3375485) (lf 101165002129428) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074084997) (lf 94563100622859) (lf 999881587628425238) (lf 11074084997)) (node (lf 3288719399) (lf 954848888547278876) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 136347495612492) (lf 65427317907479) (lf 65427317907479)) (node (lf 1148555359906676926) (lf 693629111553441800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214731785) (lf 136348770959436) (lf 747687705076613156) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 981879282807177260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 1130514566271811592) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7453340364479616499720) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 11543347244) (lf 101166881767472) (lf 18143888187405)) (node (lf 106115490054320) (lf 9371981917422762115126) (lf 106115490054320) (lf 106115490054320)) (node (lf 58830516477995) (lf 1130525562596212762) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 7231862344203410636812) (lf 3391835) (lf 3391835))) (node (node (lf 3691307043) (lf 14630469718) (lf 3691307043) (lf 3691307043)) (node (lf 50032947060803) (lf 105560230428736) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007253) (lf 1130514569895690302) (lf 2007253) (lf 2007253)) (node (lf 10469212171) (lf 828753600833699860) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1368199) (lf 100064887128118) (lf 828753601236353050) (lf 1368199)) (node (lf 12819226791) (lf 1035913683047989276) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 1035944469373567060) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 882780298318970888) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 7114244107) (lf 882795693897973796) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 981879283881033772) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13134568226422340206628) (lf 1130500272888872972) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391803) (lf 909801898499457032) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 126456051843126) (lf 111063023288394) (lf 2080595991)) (node (lf 15235342531) (lf 125351037042746) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 1130500274499485732) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 891813890684928012) (lf 3457381) (lf 3457381))) (node (node (lf 7046750217) (lf 136354877866086) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688525) (lf 9150620994035402981440) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114783927) (lf 134704670769240) (lf 17114783927) (lf 17114783927)) (node (lf 14228185172) (lf 855765300040679444) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 1138821) (lf 16644137080) (lf 7453178242589612261398) (lf 1138821)) (node (lf 95668988559498) (lf 819740901202378780) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 125351037157448) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 666607513789169672) (lf 2089211) (lf 2089211))) (node (node (lf 42333143932933) (lf 139646432919563) (lf 747687700647411744) (lf 42333143932933)) (node (lf 3959873587) (lf 94563100737580) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 136347495776342) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7231871349203642138632) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 126453166194790) (lf 999900283486847014) (lf 819742003734659206)) (node (lf 96111964126363120197550110) (lf 864791188845625398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 1130525562193559572) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 8191020978444014092300) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 125357211287616) (lf 999917871512141912) (lf 2886000675)) (node (lf 1630279) (lf 7114244154) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 137999850209318) (lf 974947) (lf 974947)) (node (lf 3506547) (lf 6125012668180596998164) (lf 3506547) (lf 3506547)))) (node (node (node (lf 872488965) (lf 1026906483658555403) (lf 7305703369191469744150) (lf 872488965)) (node (lf 103915728511117) (lf 8486367050803601473564) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 136347495776328) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227999) (lf 6124994647185017716744) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 647199) (lf 7114129419) (lf 909831583300042784) (lf 647199)) (node (lf 11437512784544503578662) (lf 9150449846254446313516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 137997836353544) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293473) (lf 7305703361494888349704) (lf 3293473) (lf 3293473))) (node (node (lf 120407194837147) (lf 116558702215196) (lf 828759099868315690) (lf 120407194837147)) (node (lf 35738356162593) (lf 8412670160794827784246) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274569) (lf 137998776467478) (lf 7047274569) (lf 7047274569)) (node (lf 3375445) (lf 738667307118886924) (lf 3375445) (lf 3375445))) (node (node (lf 6778363941) (lf 15301640268) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 954868679756546112) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 138000521297968) (lf 2023651) (lf 2023651)) (node (lf 3473789) (lf 909808493555613716) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 101165404782618) (lf 13221601413)) (node (lf 4228243499) (lf 1035913683047907356) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 119853881704524) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 6493947543058389352456) (lf 3227907) (lf 3227907))) (node (node (lf 1543675923) (lf 981901273039798283) (lf 7969759141945038684196) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1144008871808434220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 134699302060040) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 8781505937789120135176) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 125355869110316) (lf 909823888732012592) (lf 121506572181645)) (node (lf 5570601027) (lf 105558217064506) (lf 5570601027) (lf 5570601027)) (node (lf 109412288167125515646877738) (lf 137999849668640) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 6272640659568023879692) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120685952352403462) (lf 16643981398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 9150539929242110165056) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479)) (node (lf 11543863340) (lf 8781397857995132813332) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 9195012228) (lf 5100748811) (lf 7969741122048971030554) (lf 9195012228)) (node (lf 1450033) (lf 8412697168098940895260) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 981901274113589332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 74773770272776) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 999889284209819684) (lf 1220629)) (node (lf 12953559213) (lf 9371972904725949218860) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 1130512367516958732) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522875) (lf 8781623031379431981064) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 12885426234) (lf 130854232637544) (lf 6375596055)) (node (lf 46734412128323) (lf 139646433034298) (lf 46734412128323) (lf 46734412128323)) (node (lf 69826438324271) (lf 1103490771363348516) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457383) (lf 1071957875780075532) (lf 3457383) (lf 3457383))) (node (node (lf 7046832137) (lf 139654620758136) (lf 7046832137) (lf 7046832137)) (node (lf 12249124504285601153036) (lf 116553870311496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 66528440295513) (lf 5460866824533992112136) (lf 66528440295513) (lf 66528440295513)) (node (lf 704523) (lf 7453376399873705295892) (lf 704523) (lf 704523)))))) (node (node (node (node (node (lf 155653) (lf 14630871130) (lf 8191264177221939052564) (lf 155653)) (node (lf 58827831877675) (lf 774704903586414620) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 7114162248) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 6124949611188743929864) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1138699) (lf 119852807700491) (lf 792718203792261146) (lf 1138699)) (node (lf 11215908654132681342992) (lf 9371972895929856196636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350171) (lf 1026940568519524438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 7010501413119470108680) (lf 3244303) (lf 3244303))) (node (node (lf 85771907383428) (lf 1117012562409111563) (lf 828759099599880230) (lf 85771907383428)) (node (lf 35738356244535) (lf 1144008871808679980) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 1130485979774369812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 666609712812425228) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 14630469690) (lf 8191327254005001420868) (lf 12819095703)) (node (lf 55531042086981) (lf 126450682921018) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718439) (lf 1130534359360454692) (lf 17114718439) (lf 17114718439)) (node (lf 3506539) (lf 8191264172823892541452) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1204359) (lf 819740903416971292) (lf 909809593067241494) (lf 1204359)) (node (lf 59926403964965) (lf 954848888547131420) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076821) (lf 1035947767908483144) (lf 51133264076821) (lf 51133264076821)) (node (lf 208915397443676) (lf 828743704423596040) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 81000834017453136398098442) (lf 1026926277485690944) (lf 891803990382395424) (lf 81000834017453136398098442)) (node (lf 20669939732) (lf 1035922479140782124) (lf 20669939732) (lf 20669939732)) (node (lf 14832853205) (lf 9371981937213971415130) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 747672311913824264) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 136347495776267) (lf 855775195645329446) (lf 1269787)) (node (lf 140200686117047) (lf 9371810780636921724982) (lf 140200686117047) (lf 140200686117047)) (node (lf 1108016365720846534) (lf 1130494776001740822) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162443) (lf 675616916899020812) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 14227767368) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1144034160575987770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007667) (lf 1130511270018580522) (lf 1007667) (lf 1007667)) (node (lf 3424633) (lf 7305604288900155785236) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 85769020735499) (lf 7305766419586253045782) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 85767678918684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1035944469373550668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 7231799291609604079624) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302663) (lf 119852807847947) (lf 118754235842592) (lf 1302663)) (node (lf 101717107957911) (lf 981879282807144492) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 138001058430984) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 891813890416492552) (lf 3162411) (lf 3162411))) (node (node (lf 981870491076804746) (lf 10469851164) (lf 855785095679164458) (lf 981870491076804746)) (node (lf 106115691421873) (lf 8412697182392592056374) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030211084363) (lf 1130496975293464602) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539285) (lf 882782497342226444) (lf 3539285) (lf 3539285))) (node (node (lf 94569074278532) (lf 14227783764) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 105560230395968) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056371) (lf 138002266783818) (lf 2056371) (lf 2056371)) (node (lf 3408255) (lf 7231862348601457147924) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 972862187813208090) (lf 1105927)) (node (lf 11879702699) (lf 8043735265026314502172) (lf 11879702699) (lf 11879702699)) (node (lf 1549304248486510676) (lf 126450951569484) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3350935) (lf 7969687068957837836296) (lf 3350935) (lf 3350935))) (node (node (lf 3422740499) (lf 1144030862041055243) (lf 7969786163542802956324) (lf 3422740499)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930430972003) (lf 1130484879725854732) (lf 59930430972003) (lf 59930430972003)) (node (lf 3473717) (lf 882780300735184904) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 12214288438) (lf 909834889216999492) (lf 8117414155484147122316)) (node (lf 6644392003) (lf 105560230330426) (lf 6644392003) (lf 6644392003)) (node (lf 7315742765) (lf 138001997414432) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652230) (lf 136354072559706) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119860392116362) (lf 8486484164185122619456) (lf 119860392116362) (lf 119860392116362)) (node (lf 7986798679) (lf 1130525565549002822) (lf 7986798679) (lf 7986798679)) (node (lf 12886007872) (lf 792714905257377812) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 155659) (lf 15436144742) (lf 8781623037976501747732) (lf 155659)) (node (lf 90068884478223274941366282) (lf 819740897981153308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 7305541231908302716936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 614411) (lf 126453166161978) (lf 101165405372442) (lf 614411)) (node (lf 12953460909) (lf 9372062967922403770396) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 1144034160575987798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 7969732104954111623176) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 1144034161448697946) (lf 7969786164642314584102) (lf 954848892909928580)) (node (lf 35738356211759) (lf 100060658876470) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616135) (lf 1130494775867523092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 16643981370) (lf 8781560015069509140550) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 981901273039798330) (lf 125908377182341) (lf 125908377182341)) (node (lf 139654017630382) (lf 138001058676774) (lf 139654017630382) (lf 139654017630382)) (node (lf 3285391) (lf 675621310113693716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 85771235688476) (lf 7453223278585886048278) (lf 1335435)) (node (lf 11068532859376786243596) (lf 1035913683047759900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429731860) (lf 1035953265466703944) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007277) (lf 7453151213295266594824) (lf 2007277) (lf 2007277))) (node (node (lf 85771370446980) (lf 1116998270033264704) (lf 909820588183601184) (lf 85771370446980)) (node (lf 34638307680295) (lf 864785691555921964) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1144050653250650218) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7010528434717234380808) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 1144050654123114616) (lf 7453376409769309945894) (lf 50031738724379)) (node (lf 140200551833759) (lf 1026920777310076982) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720617126) (lf 1130507970141470742) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293515) (lf 6493947545257412608012) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 15435874376) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 126450951569466) (lf 126457193447558) (lf 126457193447558)) (node (lf 13651140118577370775602) (lf 138000118644778) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3539321) (lf 738671705165398036) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 1144000076588236828) (lf 891795196571336726) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 85769021095964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106488855) (lf 125351037157452) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678942) (lf 8191029983444245594120) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1140957193) (lf 7114162187) (lf 7305658340891777351716) (lf 1140957193)) (node (lf 135802102669479) (lf 1116987273641525292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 1103490769484300296) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 101164197412872) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 11543199788) (lf 891806191687614506) (lf 18143888236557)) (node (lf 106115624304824) (lf 1026920777712959542) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076801099) (lf 1130511268944838682) (lf 61030076801099) (lf 61030076801099)) (node (lf 3227993) (lf 6125057699778824273932) (lf 3227993) (lf 3227993))) (node (node (lf 1026915284114751620) (lf 14227947604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 105558888251456) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 138004682702958) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85771235328007) (lf 738671709728833556) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 581639) (lf 981884783653765174) (lf 7453223280784909303834) (lf 581639)) (node (lf 11745452199) (lf 9371900838335818137628) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1144050653250650188) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 747672307484590088) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 125353654517846) (lf 101166076461092) (lf 10134659219)) (node (lf 34638576115739) (lf 1144008871808516140) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 1130493675819008012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 891787499989942280) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 12214517814) (lf 999907981276201030) (lf 2214846487)) (node (lf 15235326147) (lf 116553870278714) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 138004682096672) (lf 1941733) (lf 1941733)) (node (lf 3375461) (lf 7453277316283856453644) (lf 3375461) (lf 3375461))) (node (node (lf 7046750245) (lf 136354743648356) (lf 7046750245) (lf 7046750245)) (node (lf 119860392116362) (lf 1026926275271098432) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791)) (node (lf 1105996) (lf 101165002719252) (lf 1105996) (lf 1105996))))) (node (node (node (node (lf 548899) (lf 1138794) (lf 6493947550754970746902) (lf 548899)) (node (lf 783720904639398026) (lf 8043600157037493141532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 1117009263874179144) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 630578721601978376) (lf 1007723) (lf 1007723))) (node (node (lf 1663115) (lf 136347495383051) (lf 909811794104107034) (lf 1663115)) (node (lf 483379) (lf 9371765739143089799212) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 126450951569494) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 6494001586253917896712) (lf 3326229) (lf 3326229))) (node (node (lf 10256777031044682629126) (lf 1117018061242564708) (lf 891813892429758502) (lf 10256777031044682629126)) (node (lf 69823216705591) (lf 100062672142390) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 1130507970007253012) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 7305577262904345001996) (lf 3211591) (lf 3211591))) (node (node (lf 1297071879269613584) (lf 116561118134336) (lf 1071965570348154950) (lf 1297071879269613584)) (node (lf 1026937276495052932) (lf 1117009263874179130) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941681) (lf 1130512369261789222) (lf 1941681) (lf 1941681)) (node (lf 3359091) (lf 8191029990041315360788) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 7010510428015306260502) (lf 1597603)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 126450951569480) (lf 119311307530389) (lf 119311307530389)) (node (lf 1810621) (lf 5682272789415183171592) (lf 1810621) (lf 1810621))) (node (node (lf 253969) (lf 116557561364552) (lf 111063023042592) (lf 253969)) (node (lf 65425170161703) (lf 8412580083304722071596) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913148743045081579550) (lf 1103464381204840456) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211553) (lf 765686710423339016) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897477251082) (lf 105563585773596) (lf 8781559997477323096102) (lf 85232590957989897477251082)) (node (lf 1144019871287591070) (lf 1026920777310109750) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047274597) (lf 1130512368188047382) (lf 7047274597) (lf 7047274597)) (node (lf 3440973) (lf 7305604284502109274124) (lf 3440973) (lf 3440973))) (node (node (lf 303139) (lf 14227767372) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 139646433312826) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 1130512369932877872) (lf 2007251) (lf 2007251)) (node (lf 3391869) (lf 855765297221861396) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221568645) (lf 94567328743468) (lf 738675003700281370) (lf 13221568645)) (node (lf 4228259887) (lf 85767678951452) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 139646433149004) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 6051225685288554807304) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 139647305891916) (lf 6494019616045590200356) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 1026915279751970860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106993846205060452603936802) (lf 1103500665089097736) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3440941) (lf 7969849198544423469064) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 116559775957036) (lf 855780693203468336) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1144014369366818870) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609034) (lf 137999044902938) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 7453223273088327909388) (lf 3440987) (lf 3440987))) (node (node (lf 3691372583) (lf 15301640278) (lf 3691372583) (lf 3691372583)) (node (lf 58829040083011) (lf 1116998268757835840) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023543) (lf 1130522266477199422) (lf 2023543) (lf 2023543)) (node (lf 10470121500) (lf 7305658332095684329492) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1630343) (lf 1116992772475125814) (lf 7010510430214329516058) (lf 1630343)) (node (lf 16040452263) (lf 85769021210652) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905947) (lf 116555346788436) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 891787497707929608) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 136348502523990) (lf 891802893152731172) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 9150566939844758159404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134550210374361710628) (lf 138001058463756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 8781559980984648679432) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 12214681654) (lf 1071967774337515594) (lf 4228112411)) (node (lf 14161633475) (lf 126450682888250) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324327) (lf 138001058660388) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506533) (lf 909828289194442764) (lf 3506533) (lf 3506533))) (node (node (lf 3288637449) (lf 139653412798566) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710733) (lf 1116998268758081600) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781943) (lf 138003608305758) (lf 16577781943) (lf 16577781943)) (node (lf 14227767307) (lf 7305793440084505690132) (lf 14227767307) (lf 14227767307))))) (node (node (node (node (lf 1204357) (lf 17046757502) (lf 7969687076654419230742) (lf 1204357)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 126450683002952) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 6051198663690790535176) (lf 2056411) (lf 2056411))) (node (node (lf 42334217805837) (lf 139647305891898) (lf 909817289648668704) (lf 42334217805837)) (node (lf 12282388643) (lf 954857684640153644) (lf 12282388643) (lf 12282388643)) (node (lf 6241820749) (lf 139646433312854) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 101166210678822) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 8043645207327418089526) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526567) (lf 1130534358286712852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375433) (lf 666609717644263436) (lf 3375433) (lf 3375433))) (node (node (lf 3422904355) (lf 126456722931776) (lf 3422904355) (lf 3422904355)) (node (lf 47834058006599) (lf 1026940568519524410) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931)) (node (lf 3539315) (lf 6272586620770541846548) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 792716004769005590) (lf 1409359877)) (node (lf 130304007577741) (lf 864776897476165660) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 139646433312840) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975227967) (lf 6272568599774962565128) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 647215) (lf 136347495497739) (lf 909834881834975264) (lf 647215)) (node (lf 11437512784544503578646) (lf 9371810775139363586092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114587355) (lf 1130493675550572552) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 7453277314084833198088) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603027) (lf 10469687324) (lf 7010555475006696325162) (lf 120407060603027)) (node (lf 175926223028272) (lf 8486457137089800208438) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 1130534358420930582) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 747674506507845644) (lf 3391829) (lf 3391829))) (node (node (lf 827429) (lf 15435874380) (lf 827429) (lf 827429)) (node (lf 57729259986953) (lf 105558888218688) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 1130534360165761072) (lf 2023635) (lf 2023635)) (node (lf 3506557) (lf 972858889278324756) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 1026915279751708683) (lf 855768595756744730) (lf 11074183301)) (node (lf 7449468971) (lf 85769021128732) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 1117012562409111628) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 828747002958528520) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 1026937269984591883) (lf 828759099465662500) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 954857684774584364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 74775045931016) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873))) (node (node (lf 846763051944411276) (lf 126455380754476) (lf 972874283515314224) (lf 846763051944411276)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176132714901618730) (lf 138000118136864) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3162463) (lf 6494001588452941152268) (lf 3162463) (lf 3162463))) (node (node (lf 127005875298467) (lf 17046683734) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 105560230510656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 1103500669115629636) (lf 8121147447) (lf 8121147447)) (node (lf 12214951990) (lf 7305676346494193844244) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 9195012228) (lf 116553870163979) (lf 8781397861293667696666) (lf 9195012228)) (node (lf 4362477615) (lf 8486484144393913319452) (lf 4362477615) (lf 4362477615)) (node (lf 104576584825608357357961242) (lf 9371927890719907987540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 6125057697579801018376) (lf 3260685) (lf 3260685))) (node (node (lf 5704491029) (lf 1035947770123173978) (lf 6494019617145101828134) (lf 5704491029)) (node (lf 12953559197) (lf 1035922479409578028) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 1130514566540247052) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 999873891047030792) (lf 3211583) (lf 3211583))) (node (node (lf 6375858207) (lf 589882) (lf 891817186803892286) (lf 6375858207)) (node (lf 55530505150531) (lf 116553870311482) (lf 55530505150531) (lf 55530505150531)) (node (lf 13503584176538450182222) (lf 1130512369127571492) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3359083) (lf 7453340366678639755276) (lf 3359083) (lf 3359083))) (node (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 5771984968) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1693419988264484952) (lf 5534653800828964536328) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 1138774) (lf 7969885233938512265236) (lf 1138774) (lf 1138774)))))) (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 909808495569223700) (lf 286725)) (node (lf 58827831894059) (lf 8043555121041219354652) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 136347495530568) (lf 6375989319) (lf 6375989319)) (node (lf 136905708437720) (lf 6493884492663606050824) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 106507) (lf 119856096297018) (lf 891813891624452122) (lf 106507)) (node (lf 106114751783085) (lf 1035913683316555804) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066907) (lf 1035947767908483158) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7231862342004387381256) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 1117012563684425818) (lf 7010555472807673069606) (lf 954848892909928580)) (node (lf 35738356244527) (lf 9372062976718496792620) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820014244) (lf 1130488178797658132) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408193) (lf 6051198665889813790732) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 15301640250) (lf 972885278631592004) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 7114162234) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911023) (lf 1130496976098770982) (lf 16040911023) (lf 16040911023)) (node (lf 3539307) (lf 909804097522712588) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 85765799510027) (lf 82470351667222) (lf 1335431)) (node (lf 26941055082509) (lf 85767678803996) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 119853881704520) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 7010429355525432049672) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 1035933476740448320) (lf 909818389160312864) (lf 81000834017453136196747268)) (node (lf 169328146415636) (lf 94565114003500) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832853149) (lf 1144034160576118874) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 32437673631771) (lf 136348770959466) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 140200686117039) (lf 100060658991158) (lf 140200686117039) (lf 140200686117039)) (node (lf 1108016365720846502) (lf 1130496975025029142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 6051225687487578062860) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 704584) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1035953265466703930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 1130512369530224682) (lf 811091) (lf 811091)) (node (lf 3449251) (lf 7453178241490100633620) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 85771235967004) (lf 8191210135125922136086) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 981870486714122268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 116555346772044) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 7305586267904576503816) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433735) (lf 119856096297036) (lf 6272640672762163413028) (lf 1433735)) (node (lf 105015777091751) (lf 1026915279751938092) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 1130507969201946632) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 909828288926007304) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 136349911810076) (lf 909828291207708714) (lf 981871590588432522)) (node (lf 106115691389105) (lf 8486484158687564480566) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030211084331) (lf 1130500273828397082) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359063) (lf 891789696731185164) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642914) (lf 119860995244116) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098123534404) (lf 1116998268757803072) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1859795) (lf 138003608961118) (lf 1859795) (lf 1859795)) (node (lf 3441023) (lf 7305649324896429572116) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 6272631660065350516762) (lf 73735)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248486510664) (lf 1144040757645852748) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3449251) (lf 8191047997842755108872) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 119855827861590) (lf 792723701350400036) (lf 5570224147)) (node (lf 16644513974) (lf 981879282807259180) (lf 16644513974) (lf 16644513974)) (node (lf 57731139264581) (lf 1130485979237498892) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506485) (lf 7453376393276635529224) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651824268) (lf 12214403126) (lf 107764488405060) (lf 990895282651824268)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 138002265882656) (lf 7315693645) (lf 7315693645)) (node (lf 3342687) (lf 747674510937079820) (lf 3342687) (lf 3342687))) (node (node (lf 8486322024707295297670) (lf 139652607492186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624688778) (lf 981890278997311552) (lf 13624688778) (lf 13624688778)) (node (lf 7986798647) (lf 134703462809670) (lf 7986798647) (lf 7986798647)) (node (lf 1105992) (lf 882806691967041556) (lf 1105992) (lf 1105992))))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 999880488116797460) (lf 548875)) (node (lf 90068884532267570048622602) (lf 819740898920677404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1026937269984591944) (lf 5839167571) (lf 5839167571)) (node (lf 136905573990584) (lf 7453115184498247565320) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1155211) (lf 7114014727) (lf 7969849208440028119066) (lf 1155211)) (node (lf 105564995961004) (lf 819749695013699628) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029609626) (lf 1035953265466703958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 8191093033839028895752) (lf 3195157) (lf 3195157))) (node (node (lf 116558702747780) (lf 1035953267949748324) (lf 792724800862027814) (lf 116558702747780)) (node (lf 69823350956087) (lf 981884780365168694) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616103) (lf 1130496974890811412) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 828743704692031500) (lf 3195205) (lf 3195205))) (node (node (lf 1297054836638056464) (lf 17046683706) (lf 8191327255104513048646) (lf 1297054836638056464)) (node (lf 125358554259650) (lf 1026937269984591930) (lf 125358554259650) (lf 125358554259650)) (node (lf 1958125) (lf 1130507971215212582) (lf 1958125) (lf 1958125)) (node (lf 3309935) (lf 828744804740546580) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597579) (lf 85771235721244) (lf 738672809240461334) (lf 1597579)) (node (lf 97318390292645) (lf 85769020981276) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200348022960848916) (lf 125351439925320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 7969660047360073564168) (lf 2007229) (lf 2007229))) (node (node (lf 94567463469188) (lf 1144019866924613643) (lf 909823886718533664) (lf 94567463469188)) (node (lf 34638307680279) (lf 7822284272944942678060) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7305676339897124077576) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707987) (lf 94568469331996) (lf 7969885243834116915238) (lf 50031738707987)) (node (lf 864796144030826654) (lf 1116992771199664182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076870067985174806694) (lf 1103489670912180246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 828747003226963980) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 868424) (lf 12013887651) (lf 12013887651)) (node (lf 15436669062) (lf 1117019159478976570) (lf 15436669062) (lf 15436669062)) (node (lf 2023669) (lf 1130534359763107882) (lf 2023669) (lf 2023669)) (node (lf 3187075) (lf 747678904554356756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 819749699509993516) (lf 909809595080851478) (lf 9463472261)) (node (lf 1433647) (lf 1116978477548503068) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 126450683002956) (lf 52232641470487) (lf 52232641470487)) (node (lf 1148555360443678910) (lf 675614717875765256) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214731789) (lf 9329000524) (lf 7453232293481722200100) (lf 2214731789)) (node (lf 105015642841255) (lf 1144008871808401452) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 1130512367248523272) (lf 6913040483) (lf 6913040483)) (node (lf 3326251) (lf 1071957875511640072) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521691) (lf 105564659515436) (lf 909820590197129258) (lf 51129505521691)) (node (lf 106115624304816) (lf 9371972910223507357750) (lf 106115624304816) (lf 106115624304816)) (node (lf 61030076801067) (lf 1130512368456482842) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277145) (lf 6272631652368769122316) (lf 3277145) (lf 3277145))) (node (node (lf 125355869642884) (lf 136353669906516) (lf 125355869642884) (lf 125355869642884)) (node (lf 50033081294923) (lf 1026926274868248640) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053)) (node (lf 136348770959367) (lf 6272640663966070390804) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1122439) (lf 1026920777309929483) (lf 6272640667264605274138) (lf 1122439)) (node (lf 12819226795) (lf 981870486714236956) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189259) (lf 981901273039814740) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178761) (lf 792708304429383688) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 126452897726550) (lf 1071957877390688292) (lf 10403094675)) (node (lf 34638576050203) (lf 8412697176895033917484) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162274341) (lf 1130494775330652172) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 8781541966586139164680) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 119858981978166) (lf 108864000032838) (lf 4228128799)) (node (lf 13624729795) (lf 5771952186) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 1130494776941264932) (lf 1941677) (lf 1941677)) (node (lf 3391845) (lf 7969786150348663422988) (lf 3391845) (lf 3391845))) (node (node (lf 3288653833) (lf 139653278580836) (lf 3288653833) (lf 3288653833)) (node (lf 51132458688581) (lf 9371972915721065496640) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130743) (lf 138002266128458) (lf 16712130743) (lf 16712130743)) (node (lf 622603) (lf 7305766418486741418004) (lf 622603) (lf 622603))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981319) (lf 7010456384819777716246) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 8412535038512355262492) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 1144030862041055304) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 5534689829625983565832) (lf 1007707) (lf 1007707))) (node (node (lf 1155085) (lf 136348770959418) (lf 8781559990880253329434) (lf 1155085)) (node (lf 417827) (lf 864785690750566444) (lf 417827) (lf 417827)) (node (lf 6241869909) (lf 1117019159478976598) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 828753600028393480) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044239291965446) (lf 1144039658134208523) (lf 909828290939273254) (lf 10256777044239291965446)) (node (lf 69823216705583) (lf 1116992771199549494) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 1130512368053829652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 12885606464) (lf 999910174930747466) (lf 1335331)) (node (lf 1026937276495052932) (lf 1144030862041055290) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973843120) (lf 1130514568285077542) (lf 15973843120) (lf 15973843120)) (node (lf 3391859) (lf 675621314945531924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 981870486713761803) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 864776896133988380) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 1117019159478976584) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126034063100707004) (lf 675614713043927048) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 385041) (lf 9328836680) (lf 118759604551712) (lf 385041)) (node (lf 65425170161687) (lf 8486367059599694495788) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913288357382577569822) (lf 1130485978969063432) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 828759097586614280) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 10469572636) (lf 972868785957175334) (lf 85232590957989897410068490)) (node (lf 1144019320927797406) (lf 100062672289846) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66527500755017) (lf 1130514567211335702) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 7453178237092054122508) (lf 3457357) (lf 3457357))) (node (node (lf 6778298403) (lf 704588) (lf 6778298403) (lf 6778298403)) (node (lf 40136939708425) (lf 1144050653250650170) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 1130514568956166192) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 882786895388737556) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 747682203089240090) (lf 10000375941)) (node (lf 7449485359) (lf 981870486714155036) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 1026940568519524428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 6125012661583527231496) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 116557292945492) (lf 828755800930730020) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 94565114150956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 1130522262853320712) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 8191210127429340741640) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 11543429164) (lf 882802290967740464) (lf 86322065875085)) (node (lf 4765294659) (lf 9372062982216054931510) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261609002) (lf 1130534358689366042) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 7969732107153134878732) (lf 3473755) (lf 3473755))) (node (node (lf 6912663591) (lf 15435874390) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 1144019866924712000) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523817079) (lf 1130525565012131902) (lf 8523817079) (lf 8523817079)) (node (lf 11543830572) (lf 7453232284685629177876) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1122313) (lf 105557411708939) (lf 7305658335394219212826) (lf 1122313)) (node (lf 16040583343) (lf 1116978477548617756) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1144030862041071700) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 909801896485847048) (lf 3178765) (lf 3178765))) (node (node (lf 12013756563) (lf 136347495612427) (lf 909817291662245924) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 9371927868729675431980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134568224772871192612) (lf 1130507969470382092) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473723) (lf 8191327221019652587528) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 136351656640566) (lf 118759604682840) (lf 6375596059)) (node (lf 15235375299) (lf 7114129466) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 1130507971080994852) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539301) (lf 972878683977744396) (lf 3539301) (lf 3539301))) (node (node (lf 7046832165) (lf 16643981418) (lf 7046832165) (lf 7046832165)) (node (lf 51132458639373) (lf 1144019866924957760) (lf 51132458639373) (lf 51132458639373)) (node (lf 1144050661371723958) (lf 1130534363252768862) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 14228217940) (lf 7969876226739257507860) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1335429) (lf 17046683659) (lf 8191048005539336503318) (lf 1335429)) (node (lf 26941055131685) (lf 864776894657544220) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 7114244168) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 6124985639985762959368) (lf 1007725) (lf 1007725))) (node (node (lf 80999653353768227677749252) (lf 954868679756480523) (lf 90166933094432) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 94563771826220) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 8486529214475047567450) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 7453232278088559411208) (lf 3326231) (lf 3326231))) (node (node (lf 100065692762246) (lf 1144040758250029158) (lf 1071957877524906022) (lf 100065692762246)) (node (lf 96114251522628260181950494) (lf 8486367065097252634678) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127008828350631) (lf 1130488178931875862) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408201) (lf 8781316788803793485836) (lf 3408201) (lf 3408201))) (node (node (lf 6644129827) (lf 12885770304) (lf 6644129827) (lf 6644129827)) (node (lf 56630151028807) (lf 1035947767908483130) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 1130500274902138922) (lf 974899) (lf 974899)) (node (lf 3252619) (lf 828747003763834900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 891813891356016662) (lf 2483101701)) (node (lf 103915460010125) (lf 9371810766343270563868) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 116554004594764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975096895) (lf 6493929528659879837704) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 81605370723245044590002182) (lf 136348770959432) (lf 107759119400992) (lf 81605370723245044590002182)) (node (lf 11437512780695877238806) (lf 94563100852268) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070879) (lf 1130494775062216712) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7969786148149640167432) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 119857237147676) (lf 7305703380186586021930) (lf 711654513434574986)) (node (lf 175926223028256) (lf 954863183674900534) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032805) (lf 137999044313114) (lf 8121032805) (lf 8121032805)) (node (lf 3424597) (lf 765688905285763084) (lf 3424597) (lf 3424597))) (node (node (lf 6778363941) (lf 868428) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 981890277923422272) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023603) (lf 138001461477438) (lf 2023603) (lf 2023603)) (node (lf 3539325) (lf 81370840039444) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 1026915282369413164) (lf 882790193923620890) (lf 13221666949)) (node (lf 4228243495) (lf 1116978477548535836) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 1144034160575987788) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7010456377123196321800) (lf 3260675) (lf 3260675))) (node (node (lf 3422724115) (lf 116555346771979) (lf 7010555471708161441828) (lf 3422724115)) (node (lf 136902151184567) (lf 8043735273822407524396) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 137997836943368) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7453367386077380771848) (lf 3375413) (lf 3375413))) (node (node (lf 990878240020267148) (lf 11543593004) (lf 891817192172601406) (lf 990878240020267148)) (node (lf 5570617411) (lf 105558888153146) (lf 5570617411) (lf 5570617411)) (node (lf 1941613) (lf 138000520839200) (lf 1941613) (lf 1941613)) (node (lf 3211615) (lf 828753600296828940) (lf 3211615) (lf 3211615))) (node (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 1116998268757917760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679)) (node (lf 1105978) (lf 765693307493105684) (lf 1105978) (lf 1105978)))) (node (node (node (lf 9195012228) (lf 116557561364538) (lf 7305703371390492999706) (lf 9195012228)) (node (lf 4362477613) (lf 981870487788011548) (lf 4362477613) (lf 4362477613)) (node (lf 104576584825608357357895706) (lf 1026937270387376212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 6272631650169745866760) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 1035947770391609434) (lf 828755801064947750) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 9150620983040286703660) (lf 12684992669) (lf 12684992669)) (node (lf 1099008066820260036) (lf 1130525561656688652) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 1071931485487693832) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 622650) (lf 909831585313407038) (lf 10671579287)) (node (lf 46734412161093) (lf 5771984954) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503516619794991923246) (lf 1130514568150859812) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391851) (lf 7305793435686459179020) (lf 3391851) (lf 3391851))) (node (node (lf 25841543503907) (lf 774704902646890524) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124504285601103884) (lf 119852807848008) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 206716307161192) (lf 5682227753418909384712) (lf 206716307161192) (lf 206716307161192)) (node (lf 14630469639) (lf 8191246162823429537812) (lf 14630469639) (lf 14630469639)))))) (node (node (node (node (node (lf 548869) (lf 15301640203) (lf 8781559987581718446100) (lf 548869)) (node (lf 58827831861283) (lf 8412490002516081475612) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 139646433067080) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 7010393326728413020168) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221195) (lf 125351036928011) (lf 909828290133966874) (lf 221195)) (node (lf 11879702701) (lf 9371981903129110954012) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 119853881704534) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 7305649318299359805448) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747794) (lf 1144034161180262490) (lf 7305703377987562766374) (lf 116558702747794)) (node (lf 35738356244511) (lf 864791188308705334) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 137998641659924) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 15435874362) (lf 999906876395864132) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 136347495530554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718383) (lf 1130500274633703462) (lf 17114718383) (lf 17114718383)) (node (lf 3211631) (lf 8781559983183671934988) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597575) (lf 85771235573788) (lf 6125057705276382412822) (lf 1597575)) (node (lf 11068532859376786292772) (lf 981870486714007580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995510293) (lf 1117012562409111624) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056413) (lf 7231790284410349322248) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 105560230330379) (lf 91266444738592) (lf 95118293049477)) (node (lf 20669825044) (lf 1116987273641410604) (lf 20669825044) (lf 20669825044)) (node (lf 1810645) (lf 1144039658134257764) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 6494019600652427411464) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 139646433312779) (lf 7969876236634862157862) (lf 32437539397651)) (node (lf 140200686117023) (lf 954863182198407222) (lf 140200686117023) (lf 140200686117023)) (node (lf 1071983720075411622) (lf 1130500273559961622) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244363) (lf 6125012663782550487052) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 14630469704) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 125351439925306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 1130514568553513002) (lf 811059) (lf 811059)) (node (lf 3473785) (lf 7969687075554907602964) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 882787997316579350) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 1026906483658915868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721031) (lf 1144030862041055308) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 7453160220494521352200) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433759) (lf 125351037075467) (lf 6494001601647080685604) (lf 1433759)) (node (lf 105015777091735) (lf 1035922479140896812) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810649) (lf 1103489669972656136) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 972878683709308936) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 139648446742556) (lf 972878685991010346) (lf 1286173)) (node (lf 106115557171377) (lf 9371927874227233570870) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930565173291) (lf 138001058578458) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424599) (lf 909804095509102604) (lf 3424599) (lf 3424599))) (node (node (lf 1026915284114751620) (lf 125358553464916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 1144019866924679232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1859763) (lf 16443179112) (lf 1859763) (lf 1859763)) (node (lf 3539327) (lf 7453223277486374420500) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 1144008872681259052) (lf 6493992588950267789338) (lf 188423)) (node (lf 12819243183) (lf 8486457122796149047324) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 136347495776332) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 693629116385280008) (lf 3514795) (lf 3514795))) (node (node (lf 3422773267) (lf 119856096297046) (lf 891813892295540772) (lf 3422773267)) (node (lf 136352328261814) (lf 1026915279752052780) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930162520133) (lf 1130488178260787212) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522869) (lf 7969885227341442498568) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 12214435894) (lf 909835988728627270) (lf 1302559)) (node (lf 13624713411) (lf 1144019866924613690) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 138003608223776) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 6494019602851450667020) (lf 3514795) (lf 3514795))) (node (node (lf 3288653861) (lf 126459138850916) (lf 3288653861) (lf 3288653861)) (node (lf 14631395466) (lf 9150566950839874437184) (lf 14631395466) (lf 14631395466)) (node (lf 7986667575) (lf 138001997692998) (lf 7986667575) (lf 7986667575)) (node (lf 589835) (lf 891813891221798932) (lf 589835) (lf 589835))))) (node (node (node (node (lf 286739) (lf 15436177510) (lf 693636808134836246) (lf 286739)) (node (lf 90068884532267569981440010) (lf 819740899189112860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1035944469373550664) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 7969624018563054534664) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 7114014731) (lf 8191210137324945391642) (lf 1269899)) (node (lf 1466419) (lf 819749695282135084) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 125351439925334) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 738665112659066888) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 125351439925259) (lf 855785095410728998) (lf 1237015)) (node (lf 69823350956079) (lf 1026920777309962294) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273252903) (lf 1130500273425743892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 7010429357724455305228) (lf 3342661) (lf 3342661))) (node (node (lf 10625612834976808796176) (lf 12885491776) (lf 972886378143219782) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 1035944469373550650) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040960177) (lf 1130511269750145062) (lf 16040960177) (lf 16040960177)) (node (lf 3342703) (lf 7305586274501646270484) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335443) (lf 954848888546885643) (lf 6494001593950499291158) (lf 1335443)) (node (lf 97318390292621) (lf 864776895194464284) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200349672429617172) (lf 1117018059967332424) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941725) (lf 8191020976244990836744) (lf 1941725) (lf 1941725))) (node (node (lf 94568470126730) (lf 9328754760) (lf 96764002959392) (lf 94568470126730)) (node (lf 30239992635415) (lf 864785692227010604) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909938767) (lf 1103463281693196296) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 7453250292487068925960) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 891803992664358950) (lf 85231410240267290920763402)) (node (lf 1144019871287656622) (lf 1144014369366540342) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 66527500755045) (lf 1130511268676403222) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 7010456379322219577356) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 16643981384) (lf 15235113123) (lf 15235113123)) (node (lf 126457193447558) (lf 1144040757645852730) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056437) (lf 138001058758704) (lf 2056437) (lf 2056437)) (node (lf 3219847) (lf 765693303332274196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 864785690750451723) (lf 972859989864153110) (lf 10000343173)) (node (lf 3288719403) (lf 1144000075715379228) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 7114244172) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443547838) (lf 8781325793804024987656) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3288473613) (lf 136347495530507) (lf 7969741127546529169444) (lf 3288473613)) (node (lf 105015642742935) (lf 954857684640301100) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 1103492968507588616) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 7305766411889671651336) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 11543314476) (lf 972878686393663536) (lf 15944730714125)) (node (lf 106115624272048) (lf 1035927976967716918) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 6493992581253686394892) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1035933474257207360) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007269) (lf 1130512370872401982) (lf 2007269) (lf 2007269)) (node (lf 10470088732) (lf 6494001592850987663380) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1237127) (lf 1035927979182309430) (lf 6494001596149522546714) (lf 1237127)) (node (lf 16040452267) (lf 1026906483659030556) (lf 16040452267) (lf 16040452267)) (node (lf 52233044189211) (lf 1026937269984608340) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211529) (lf 855758700152094728) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 126450683002891) (lf 7453340379872779288612) (lf 14161191059)) (node (lf 32439015923739) (lf 8486484153190006341676) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134568226422340206660) (lf 1130496974353940492) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359035) (lf 8191264170624869285896) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 125356540198966) (lf 1071965575314260038) (lf 6375612447)) (node (lf 14161600707) (lf 119852807815226) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 792710507210866700) (lf 3424613) (lf 3424613))) (node (node (lf 7046832167) (lf 15435907174) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 1035933474525855808) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 1130534361910591562) (lf 17114783975) (lf 17114783975)) (node (lf 1138764) (lf 7453340371076686266388) (lf 1138764) (lf 1138764))))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 7305604289999667413014) (lf 1106053)) (node (lf 94569476931722) (lf 8486322014807327686684) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 119852807929928) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 5682263782215928414216) (lf 1007675) (lf 1007675))) (node (node (lf 24740957921293) (lf 139647037456442) (lf 972862188887408666) (lf 24740957921293)) (node (lf 417811) (lf 94562832302124) (lf 417811) (lf 417811)) (node (lf 6241869901) (lf 1144040757645852758) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 7010510420318724866056) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 1144039659006836836) (lf 972878685722574886) (lf 84023517546408279781031942)) (node (lf 69823216705567) (lf 1144014369366425654) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214755541699262988326) (lf 1130514567077117972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260743) (lf 7969660049559096819724) (lf 3260743) (lf 3260743))) (node (node (lf 2885984291) (lf 119859653066816) (lf 1071967769371410506) (lf 2885984291)) (node (lf 125358554259588) (lf 125351037157434) (lf 125358554259588) (lf 125358554259588)) (node (lf 1007735) (lf 1130525563401519142) (lf 1007735) (lf 1007735)) (node (lf 3473779) (lf 6051225691885624573972) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 747680008495218710) (lf 1089541)) (node (lf 97318390243469) (lf 8043645193033766928412) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1144040757645852744) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 6051207670890045292552) (lf 2089087) (lf 2089087))) (node (node (lf 647185) (lf 119856096297032) (lf 12348882976) (lf 647185)) (node (lf 65424633159703) (lf 864785693569187884) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913288357382309134366) (lf 1130488177992351752) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 7010555456314998652936) (lf 3277089) (lf 3277089))) (node (node (lf 87421711769747) (lf 10469605404) (lf 999890383721447462) (lf 87421711769747)) (node (lf 1581121) (lf 1144014369366573110) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 1130525562327777302) (lf 8121032807) (lf 8121032807)) (node (lf 3490125) (lf 7969687071156861091852) (lf 3490125) (lf 3490125))) (node (node (lf 368677) (lf 14630469708) (lf 368677) (lf 368677)) (node (lf 57730333745223) (lf 105558217130048) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439)) (node (lf 3441021) (lf 891794094777696276) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 94567060389932) (lf 765696601867157530) (lf 11074117765)) (node (lf 3154468903) (lf 1026906483658948636) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1035947767908483148) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 6272586614173472079880) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 116554004594699) (lf 7453250307880231714852) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1116987273641558060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 855758702970912776) (lf 3506477) (lf 3506477))) (node (node (lf 103914386186389) (lf 119858310889516) (lf 891809490222497840) (lf 103914386186389)) (node (lf 5033730115) (lf 105557948629050) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261412394) (lf 137999715434528) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 738667311682322444) (lf 3490139) (lf 3490139))) (node (node (lf 56628003266595) (lf 868438) (lf 56628003266595) (lf 56628003266595)) (node (lf 58829979639883) (lf 954868681233039424) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 138001460822078) (lf 8121147495) (lf 8121147495)) (node (lf 11543085067) (lf 747678908983590932) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 9740205138888510980100) (lf 9328721978) (lf 7453232287984164061210) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 1144000075715493916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 50033349713947) (lf 8412697198885266473044) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 972852292208558088) (lf 3195149) (lf 3195149))) (node (node (lf 14161240211) (lf 136348770959446) (lf 972867686445547556) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1026915280154820652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13134568226422339960868) (lf 1103490769752735756) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506491) (lf 972852293282758664) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 139650191573046) (lf 122058139566174) (lf 4228112407)) (node (lf 1613893) (lf 136347495497786) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 1130511269615927332) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424615) (lf 101164465848332) (lf 3424615) (lf 3424615))) (node (node (lf 7046733833) (lf 17046683754) (lf 7046733833) (lf 7046733833)) (node (lf 12249124504285601153092) (lf 9372062987713613070400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2039929) (lf 138004682096744) (lf 2039929) (lf 2039929)) (node (lf 1106006) (lf 882786897804951572) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1597573) (lf 17046790270) (lf 693636812966674454) (lf 1597573)) (node (lf 26941055131661) (lf 85766739279900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 139646433149000) (lf 1744981) (lf 1744981)) (node (lf 1007709) (lf 6272559592575707807752) (lf 1007709) (lf 1007709))) (node (node (lf 81000833945388945089052676) (lf 981890277923356683) (lf 792724797103849504) (lf 81000833945388945089052676)) (node (lf 100067571941522) (lf 981879282807029804) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241755165) (lf 1026940568922259546) (lf 6241755165) (lf 6241755165)) (node (lf 3162395) (lf 7969741112153366380552) (lf 3162395) (lf 3162395))) (node (node (lf 100066162565254) (lf 1144040757645852683) (lf 7305766428382346068006) (lf 100066162565254)) (node (lf 106115691372719) (lf 864791191127326774) (lf 106115691372719) (lf 106115691372719)) (node (lf 135805726941351) (lf 137998775877654) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457353) (lf 5682272791614206427148) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 119853881704506) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007715) (lf 138001058709546) (lf 1007715) (lf 1007715)) (node (lf 3375481) (lf 7010456383720266088468) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 1035913685531148316) (lf 972878684648833046) (lf 4630585349)) (node (lf 130303739076749) (lf 85767007830044) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 981901273039798348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 828744803935240200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302667) (lf 116557561364556) (lf 108858631045152) (lf 1302667)) (node (lf 105015777091763) (lf 954857684640268332) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114587295) (lf 1130496974085505032) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 792708308187611144) (lf 3260711) (lf 3260711))) (node (node (lf 8043492070650799079562) (lf 125354795368476) (lf 7453277332776530870314) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 1026920777310191670) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258185) (lf 1130493676758532122) (lf 7047258185) (lf 7047258185)) (node (lf 3473749) (lf 101164465258508) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565667) (lf 16643981388) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1026926274868215872) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056419) (lf 134703463465030) (lf 2056419) (lf 2056419)) (node (lf 3359103) (lf 6125057704176870785044) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 94565113888779) (lf 891797393312579610) (lf 13221798021)) (node (lf 7449468967) (lf 1144000075715411996) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 125351439925324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 7305604282303086018568) (lf 3293443) (lf 3293443))) (node (node (lf 5570207763) (lf 1117009263874179083) (lf 7305703376888051138596) (lf 5570207763)) (node (lf 12886417590) (lf 8412670155297269645356) (lf 12886417590) (lf 12886417590)) (node (lf 1035953273856082082) (lf 1130534357481406472) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 7969876220142187741192) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873428) (lf 136350985551916) (lf 972881985465417790) (lf 990895282651873428)) (node (lf 6644359235) (lf 981890277923356730) (lf 6644359235) (lf 6644359235)) (node (lf 7315742821) (lf 16845832224) (lf 7315742821) (lf 7315742821)) (node (lf 3244383) (lf 7010510422517748121612) (lf 3244383) (lf 3244383))) (node (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 1144019866924793920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523800663) (lf 134703328591940) (lf 8523800663) (lf 8523800663)) (node (lf 475147) (lf 7305703368091958116372) (lf 475147) (lf 475147)))) (node (node (node (lf 9195012228) (lf 9328836666) (lf 7453277323980437848090) (lf 9195012228)) (node (lf 3288702993) (lf 9150566931048665137180) (lf 3288702993) (lf 3288702993)) (node (lf 104576584816600607743361050) (lf 9371981933915436531796) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 6493992579054663139336) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 119853881704459) (lf 7010528451209908797478) (lf 117108525670547)) (node (lf 105565801250972) (lf 9371981911925203976236) (lf 105565801250972) (lf 105565801250972)) (node (lf 1099008066820260004) (lf 137998105378828) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 14227767354) (lf 7969885260326791331908) (lf 12819095707)) (node (lf 55530505183301) (lf 119852807847994) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503584176538449985582) (lf 1130525563267301412) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441003) (lf 882782499758440460) (lf 3441003) (lf 3441003))) (node (node (lf 32438747504683) (lf 774704902915325980) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 125351037075528) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 630578716770140168) (lf 206716307161176) (lf 206716307161176)) (node (lf 14630838362) (lf 891794097059708948) (lf 14630838362) (lf 14630838362)))))))
set_option maxRecDepth 524288 in
private def p35912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e16281dca52309c403881dd058a367a947c78b0d494a360f9821d0cae01e4668465784b6022430d84030a9e2bc410586c50cae1a0405e80d51a7a11d46b3528b9b5e07cc6615249805e4974019861b030e060c1f58d271a42347469a8d37043a153c23a8af09b9718a43128271011a4a24121801d1aef023405648599aee32ec1da8d7a866318a4312885924920234198925904e2372c1219289834e08626e5d259250a372a943c33703154a1630c834525030b1419752598662360c9248d9b03d2337c914c04d23810cc69248859046e015c6dd922901860cc492c8d9aa4ef0cdc154832ea4534924914814724c7015c92fc08d01550cc60388271033e0cc40ee525582e20442914cd6b2452031492f925519bd497e9248859245209c46cd823703da36ea92ad25f249148a69248859046e36ec1198dad00ae18a430c833306a2498c9145249a49202fc92a52499a02216493f8d6b019a099c04292811b5a49dc92a80c3030e060c0bf8df51a7635540a580e100ce48f49249267017a095c6cd81dd05520444932d2650d29495642c927f04ce186492a527790b249fc133861924ee495692a8332a4ef340442c8d6b005e49746aa814b250236b431486250492067c6cd825700d200cc0669249010a186c0c3818307d637d469d8def247a038423a9276a5071ebc35052819a02216493f8d6b019a492413380850436186c30c822d0432360c0178033008649746aa814b013a19d4329869f25020ccc0c3818307d637d469d8def01c211d4098528190b2495493fc6290c4a49f6123824b012209b493c527b849649e60d082188e231eb43885277826202f435092758f5e1a0242cc8591b95209e3148627011a023c0b088450406209a939c18b017a49c692186b0a4df186c936c08f0281346e68d814b011a340292dc5c30b6e01bc03882d7247121660e68dad0c322164010802300da030c062921f19be0ccc6aa83451ad6346c9318dba90b3496c42c8dbb24d70d141464859839a36b442c821d1b06087c6808057011a496c6b5925f19be498c0a380a8a4c7019406a9249049e022493181871bea48f4934c0bd24cf19fc932c6530d620632931c619066a0b14930c1ed1b35497e02b8078a4bb05fc90f525b839a36b442c82671b7608746c1821f1a0209c46cd805724b307b403c8cdea4a31a543d6866ca4831acc915c7af0d1921669288dcb068a36ec42c922b0c3207146c181e71b36490492bc2c50669494642c861924820cca42cd25110b14906915827104ce366c6dd81e7038a360a42cc61b10b2061c0c1817f1bea34ec9208def23be37a42278ae4a4ab0d146e541cd81220732929c09307d5494630d80bf030e05fc6fa8d55249b11d4926524f809a01e23bec7b50ef949361f38deea4970b1c08c52458c3649120e6c26d042907160e2801d039949260b3861b02d205ac6aa8d3b248f023c9225237898237d2915d22b247248da922c0f10289490e3d6867ea48335546b58d1b0c52189c30d8475140a05840af80550159346e0a381490296346c680923f80aa02a291ec61b080a100491dcde923be37ba91cc6190186031419a52378c4a48dc1338594a46f48ac30c832f245e337c6e583451b7607b40f98d9b2466360a917d22f00f148d61389233833e0772918c351066548be31285bf0b5e01440298502a45b175432191a90bf548ae312861b0b7e16bc27f84fd24560f8c5618ac91bde0f5455e522b80be48a46fb85bf0b6e0eec6f483ab06621492914d1c119bd489e00f92258066070a911c05323812ba62588ae88cd71efc33587b18f62188a910c95508ba253a90fc61b243b023c0a2521b830e1302575c45d15d546ae2ea91aa86630b146e5432f8662031c19752198c3247fe13a858a8ddb160c32646698cd21bb20d5d1ff0ddd06a60d481ab0b95485e21587410bfe199e33387a8a42b175490151f7a3ee1bba909c2a324231e84907c7b50dbd48363d085fe8ccb1e8c33287070675482e2f685cd05ba181a904c5e3073e1152903c5ed0b9a0b7430441a5834a00d2902c5e10c891ba63e086e8a407184432246e18dc20cf43328706a4031efc8ffc7c10db9474e151862323a61b8239ec7a50e7947f630c85e90c9947ee3ab87670ded47e639c874f8f821d3a8fbc7c10f3d47d6318834c8c0b173430247458f821d128f7d1ef0b9547ce3d286e0a3e30a2406451ef805e00c426f51ed85f618d2108c26d042147ae1358212a3d316e42d884670c09479e2f0830d0571479622c91e3881a10a28f0c01b00620e3a8efc09306da0faa8eec103005e07228edc2f90c69476638b91d78f161a6a8eac6230ede474e3d287b6834b068c0d285caa3a301cc1d451cf80e618142f583ae8c1717ac305475b8f5a1d6a8e6c0eb020918362e6860ca39717342f48608a39318645d951c7898618d28e2ccd108ea335a1f1c09306ce0f8a1d5c07306ca0eaa8e1c06d07554706036807aa37f188c19d87b30f6a1c128dec4970c2a0f542b084790c461d3c8ddc7c10f6146e61378214a36f18542b083d50aad46d62fe84f123671e843b6c7b50ed946c630a84970ad2089c8d7c6230daa1e443dc51ad8c2a125c1ea847ea35717f432191a98f3e469e3e087bea34b03dc09f51a38bb617fa8d0c415082e00d28cfc59d0541467630b829906060bc28cdc39f0789) (ReplayFast.packedGroup 6 0x17542fe52ff8c1e0a649a281b125fd4d26047861b028a05043148627005e006c07681c3268f08dc0b2465b8cb6361a3a8c7b50ea14d169a282990c1e0bcc37786f90f821c2c36e87c7054206ec30792050b5e16fc31284ff0c36327c2588c8ea68b0a6430782f30dde1f0436e85af0b7e186431282a1036206ec27f8ca6a687186c30c89f713c212c44eb5341a5661b1a99fc5710b291e8e3d287a2a67b1a1c05e533b9a9249146955339a48a351a39dc7b50e754cde14982a2a66b0fac6e851c98432368258fc337163e4cd48e44bf5963e2d8a5a9c3451a8d2c7e30c8b1f06060c4c5fa4b1f8c322d4c1848b1ea66b0c34589533385260a82998cdd108063762996c08f26594cbe0bf8334a65b085c10a802f018e487a922c17d24894ca6047861b26514cae047861b007200ec67a8d13265303b40aa8142a57f0a6418982f28f7f1f043df92148d1b1a343d7866ea473350c2a78d4e850309e414086572472362c0f78dc8a38b01448e04ae9a38a32da140c2750c320a0419992390c5209e41a84abb95d22bca140c2752472073413c86290c32059c0bf8183030e162c9518351257e148419782a9157637046e2840504f60a046948d47089e03849824abb8c36186455d8ab1155e12c46e25317849e09446c2523984f24c5c32d9329265a48e416292f9197a4c8e0fc8d98a5f3013c8e05239a62e09e432d932904ea4cac97681cd2546186c30c9239065e0cd419b81872646348c6c292f91b2e019c12786db260f10142009306a647077400e819f23824c8c66e81f31b014cb613a86290c4e18640af932d00e20b1419a81dd017e0074054931f12594cb6314862702be35646a08d0b029224b2995c61903060b1c19a532984f2196c13a861902fe497419a802f00360b148e08cbd03864c9e0f98d6ca64b03b492e532383ea07e465e8cbb2643067c0e1523f817e48fa98fd31f2642338c0a48ce6a64305440a58d04a63f341c69e814f19d14c7606a8ce8a62f4c5c8e0801b24ba079c4a5861b12ae01449678d3f025624b2925c06f0306492a98dcd6502d634d298cc29325fd4c5e0f681ef19b94bb69768d1d02d2347a98ac1671ab605a40b58d43248a3492989c27925d54c4608880e101b23412361c7ad0d854c3e0368080a61b186c6d391df1b494c2e0cc851103b14c0e3ce86bca573060c163811ea4e71ad4420c79d0ce1047e037811e8cb70cc412a86570c324be495c865b00de060c163832f066a0cdc060826d1b0a04649228d411ab205a498486290c4e186c01880eb07d6342c0af8d950292153c42092728ca7194c358818e8cb7195c95c92f91a46196c0b58d58a573020c04380891a8236140bf92b8a5f3034c65e806d2605196e32b8d2300ce0cc49848255017a19fc34186530cb61ac434c8d5925f2019c30c811105520cbc19b8190a613186c2018407260f36548ef8d92a60b019c05e92af022d4c0e06980cf197a493c67652f981ae038497c53018c36186422784c11b2d4bfe15081ab05e54bf63e086eea5f714342888de6a5f349746a052f78c364bd604983e6a5e703540698cb8a5e30a84977d2110bf94bb60b581711a794bae3128594a5d336542888de0a5cf1ebc33b52e58c3635046a7851123be35328ddc5ab0c4646ec3c952e38cd64852970c05701514b7e9278cee8d771aec96ec7af0d894b6e0b4814b25b302f404f92d78cfe1eb433a52d5811a013405452d380de4b4603d92cf8c52189c026804f02c54b3620184071bc1198e38c80bd0cc61a22965c68301794b2605e83a30d064b1e3ce8714a58b01a40358d92a5870234960c61b07cd4afe31486190b8616dc16b8351065d4af61ad844f074d4aee30d861909814ae690f826d256f00bc10c52ad84da086294cc61b0806101c949cdb523be36ca924c54f06b611d41f05245811e49126e5d1df1bc5195e6e5927f039a0cc432b92491b3d4a3634c8110a4930cc46e5865704e218a430c808924920d44197833305520b3c0b3818702fe4a62924c3311b96195c6d75231809e01e2675c0930191195e93f81cd04e201c431486270c361864162833503ba02fc0b3818702fe00740198195033e05841f592310cae35746a28cf11ae236746db8db5029611d41108a048caf019c924928d0cae087410f8ceaa51b019c9468d7ca49318a431381610c3633bc6b78d431ab6369c6d48225029611d45025231830602fc0e692491a49372e13880711b96067c9498dcb04e20cc431486192462059c0c3818302fe0d4419782a925594ad695780bca5574aac05e52b38f3a1a62956c08d251236bc9568057256301c403c529984aa34a46af8d4700ce038406a811125324abe34c879d0d054ab69518d291986019c12a80d31a8e4a6407092ab8d0a475c08852a9a552330a918c2710c52186491852a983f2372236dc0bd0d0e0a0c330c6610db54a9e9538d5102f23472953c17102ea34da952c54f1a694a8e04380891a854a860cf929f80ae070a6e5c2710c5218646e58333066a4a761628350a52335140b88d26a5171eb434a4dcb9b9618a43128271011a4a2412180710662059c0c3818302fe4a44044825b253a0774162924f25154a766b88d211a7e355c6bf80d508124a6c0468147029202a402a8d08a537019c9345243817a490c33652999a523714033840901794a5e138929580e2)) (q (ReplayFast.packedGroup 6 0x3440c58039272a1ada08cc5f702324d6491a8d711b5e361c94bc19f252d48d619b83451a8e362c6b98d5f1a52496c91a9321046e03841548cf302964dca9acc5f7023218a42e185b726b20d246c58d7305aa4d229acc5f7023218a42e185b726a20aa416d935906994dbe9b88d9ca6b30cdc14585af0c3616fc31293211a7e348427f8d5701c226149b9812b13b94c8602d9320a6a317dc1724119a6b204641729350823303ac037818302314d669ac82c7059e362a9acc0eb0c52189c9a882c91ada4e346c353518c520d246c5938f1ae534462a081f103ee07e49ac8d10a6230bb409751b180ca032c9c84d118bee4dec043935100ca18a4313931126de057c9cb939900ee19b433787ad0f5e1a7c33b93931b1635cc6d78d5f1a220b3c9bb816901b605246de8cf3025e04c404f809d05da46c29c9c5f705d14dbe17480eb0c52189c6c58d731b5e067c02d81c3046e05840815311a6f64d4497693930f3718a4313815f27324e5c97682a900ca1e6c03b936f0ce6475c988539981a2032c6ae8d5726ee33a29b7c5af0b7e18946918d211a4e067c9b781c3038a017c27e5397807200ec6848ce326ee343a3cdd2ed00ca34a46af8d110f364c429cac0770f1619ca9c9c08726a20aa403285c30b6e0ba416b8d731b5e34a46af819f00b6038406881c30222086c11b869519e61eb40a580390cea02729b7c0870552019410d822d046e4dbc1628d231ab233b49bc80d1029600e434d809d0f1619ea9b7c0652726347c674937901964dba9c9c08700ca03449b7937919ca052c01c9391813a01dc9c3c8410cf14de60708110a6df021c03286950d361eb43c5866d0d9201dc002803919de33d412c935b85da08229acc5f703f207dc0f8935126b20ba46d75359a48a17dc2e185b725120ba416a52898c324a229a8c2e11b1635cc6d7934980e24d32944c17f04ce0cca3cdc0d10d2a00ec3d6866d00ed1da604482088ddf487c07681648c8b49142e185b7005e067c92e82da867f09f419f44d3811e18a4313861b0036016c02b935a83670c2419d414184c60862072c07f028206040bf816725fe191437782dd066e491430c89f713ea06cc072935126750396068861913ee17544c4829300fe023c30d860f2512035c008800f01ca03640a19337028e1b9c0c5870b0d6a1eac3cd879d268a16ac3b4853d0a6e134a944c0d100ca4bfc15481110dbf1a543d686b1032106ce30c89f71ac24d646b34141a5fe191437782dd066e019403a807f248a023c154861b0b8616dc30786190282487c0a380d701da27dc4c4881113c227d4149936f26e6341c9bc81110d361b7c3c580b525e61b246ae834526920b6c6ab8265036606dc944820b1ab54de60bc8177242a0bcc3e186f18f6a1bc236fc03b0526019434a869b0f5a1e2c336868b0d9201dc07e8541092a4d143d087b50f661b7c378862305420bcc17b822303660c54105537380ca03440b5818b02224acc35a536f8c8a1bbc03f8811131218644fb92450c52183c68f80d126de349c1a681f306024c629b7c07f248a347c047861b0282051c97f83370b8616dc1a2934905b64cec690826502da0c540d981b72512062c69293790d6d4d0e3c586c88ddf191403f924525fe18a42e185b706a20b540bf93490b8616dc03f924525fe0b542d783010c1e18644fb898905260bcc37787c10f3e4d0c30389f4a6874d140fb8d728c8b4dbc4ce8645067607cc9b94645931218644fb860f0e0a1c243da870b0de21f1c179859d2686191203fd2ff0c524e1c6a2807f196e07b46a38d41058a35241a6936e80ff01fc97c8d04a7134d141499212a70f01fc68292f9196e4e1c5a9938700fe341497f85c30b6e18649c482d505b60b744fb898913ea0a4c15186e70e161eac9a281f71a7e4e3e02d819f0516070a9c4c07f1a0a03ac3148627271235040f48d3f271b016c0818161271702349b45389a5fe0b246a353878c324e1c1338333030e4d0c6a853879a924dbe30c936ea70b01cc9c1c36507514e0636587630cf94dfe69f937d846e0a329bdc2e91a8d4de63c586c904154dde046823725c10c5e3d1870680ff01fc18b9372a6eb07c46a953738c1e18644fb8989133a0c2498c407f862e18646a3807f196e07cc0f48d451a824a146a4936f93ee2624184899c80ff03e431385af0b8201b49b7936d0886014c03f536f80da4b42917c1f51aa50c5e18b8cb7245e4dbc69f522f80da06ec91789e8a6e3069c1358218a6df4dbc8e04317a5fe351c16e80f90c3227dc4c4881113ea0c5c3da87a1268a14dc0fc81f703e227bc6a28d3f1a82076c145936f03850c5e149806525fe0aa430786df0de20a8417982f7036606dc0f48315062e082c6a086c705921e7468e869926214dbe07c86290c4e16bc2e0805f00ae110c0b1936d939603ec4a153519a6e18fc9a88d3aa6d71b2c00a87630cbd4da611b80aca6cf09940ee53658bfa4d8e31187a10f6a1eca9b0c61913ed4d7e69381f91a714d7600d804d26b705940a153598c7e4d446b553578f161a1297fc98925fe18644b9831313ed4d560619230a6a701bc075811ca6a318a49a7c5910699199e3338740a69b099491952ffa5fe26229a3c6290c4e031c9a3828ca69718641a2832ea5ff4bfc2d785bf0c1e189414982f30dde1f0436e82a1036206ec27f8b4aa68b) (ReplayFast.packedGroup 6 0xa340a393290436027467e53cf9a0a06046d48089017e186c9e68deb23be0fac6f1803106ce101c0a18ddd1bea051c01f83b5258633f42c891b1043e36da9e6c0c70c320ffc2018de31bea4f2e290858a86170c2c0c082a907a6365c9d68d7f03ee37ca919c54f1bd50c2e1e9817f02ce031c05f80650c3648cc9488d8d1ab24c1c9e48d8f1b0a4cb410c821b005e00cc0d0814307d635b40a38d9501160c2c3d78677013a33b411781f31b0d0c2e34086b3017a0c2c0c54d8f87a64c1c0bf8d8d2522048c072816700ca022412c80bd0d061e7438a8d8f1b2a153c6cd8d9903f216446c353c9807200ec67693291a154ebe032803f078201da6c7c3d3260e4a1c05f80650c36477c1f58d9306a60d9c22783a1076a363a983c61b260d48ce06380bf0c36186491993ab88021024202923d0b1614841f38de0a46705fc9d5923303ee375a919d3ab1a0a48cc9d753c584c236b2919d3ab24661c543ce8683024603940b3806500ea022412c80bd01a24bcc6ae93c52783153c9e053aba4661c543ce8683055205fc0b38065275a4f2c6ba8d570112096406880bca4670aa494380c701864eac9e4923310b302fc03280750c3635f48ef83eb1af60d4c1b3844f10b20e829e5cd05275a35ba9e4d3ab278b0aa406380c3017e186c0ee803307d607dc6f653ab9a0a0aa409180e52756153c9d693b39ade4ebe0fb8daaa75b031c0619232a7570aa494380c7018601940ee81e3033e141c95e8de71b0607dc6fb4de78a4235ec0fb8de69b0307cc0fc8d80a7530ed41d1535f8a0e077a943d24526be49140c08d37275205fc69583d31a46341469282591a3e03440b38065011202f434387630f1a031c06192871a42067c0ef8507275e18fc2c05287a48a07dc69c43d3824603940c0817f248a059c06380bf00ca186c2e185b70c32073c16d93ad2766347c6958d3701a209749d493c527564a1c05e8ce50cfe1a0434180390f5a1ebc3ce86750caa1af40f48d210c8a34940cc83d303b2050c28381470b16027469d82030c7e2c5a9e2d245276607b469353b380ea4ecc9e293c781a24bcc6ae53c5a7664eb409180e50302059c063806503da07a46ae8d7127461e2c9dd53c3881248f29e0c5911ad54ece06381e903e24ecc9d6812301ca06040b3806527724e8c3c593bb1ad14efe30d8619168e0c2458653bd9aca477c6b153bb8d6e1a6c0b380bf00ca186c08880d70286051c0c653b99b0219146d553b78f161bfa9dacd5b0c8a355a9d9c0d11ad14e9e0b380bf00ca186c088818b01ae4e9a9d6c17f275a0ac49d8c1f11bad49c605e927103214eb60bf9245275a07b49a353af8b2234ea9d6d245250e339401c81811a6e4ea40bf8d2b04ba347c068816700ca031c9d580bd0d021ebc32a867f0f5a1ac433a812301ca02fc30d81d107a6050c0a3818b013a0cdc10d828c87a7491468f80bf0c3600c406b80ed07d600546818d3507a6054404f5287a48a060469b93a902fe34ac12e8d1f01a2059c03280c7275602f433f87ad0d624ca40f48d21250e4dda9d5c089010a34941178ce4a753186c20084051a6a477c69953a7828e050a9a3cdb10562349a943c147248a059c6908d1f250e4d1a9d2c167018e18a431282491aae4a1c14653a384ae066404486190d0a1afc05e81d90a0e15d42c5923d1be94cbe30c8267265d4e86070817101120bb4158812f26f24acc351539f963e2d8a93ac015017a49d432a52798ec61b2a6b8cd711b3a024493c539d858e4d2a9cdc0eb27314e5e9cb8d548c8b0684322411d80de04729ccc06f030a046a9cbc2ed1b594e561f58db48e0305cc0438700a7270684123539184c636129c7c0eb24951c663818718845f023411782148e030c6409787010ec61a9a9c6d34526f7484499952d7a5ae02f29b7c05704664d660d081c2a6431a0405e529181a23562940c0db01b235049228d22a46b059c93792ec9a2336741768db09a1318649404d0581224dc23cdc14702964ddc6794645812208b410b41198a8214f40f881f703f218a43138d11066e04643228d090f3635046c58d6d1b0e342c1a28d8d02be35640b9937724691e6e154833700ca4c8416482c50f36351468792911a4e36c406d803b02221a5434c87ad0f3a19b437e8077016a032c18c8cf105da02349b7479b866e18a4313815f1a0a4d643cd931f26ee34fa682c79b1a094d66154879b1a3a34f406c9372a64318a46a3834b059e1e6a684c5f726b201c499080710c4a34246b8819f03ba4d3613985949a1301c431486270b5e16fc312934d26ce4a1469f84ff1a12069c6ba815f1aae35bc0a482ed14514d661728d8aa46b052491a464582320cdc2fb80650c36023c922864526b2362c6b68d871a46342c269934b007636346ac817701a201dc145867103861e7401786b50286051c0c5535980e20b94990cd73269a36ba322c12301ca491404785af0b7e18949ac93710c8a35c427f8d6f130a0a2c99053598b8616dc6c58d87068a0b6a322c4d30c8a070c3149359046e36bc162834ca6b3023c9b8862509a619140e186290516091a08cc5f70c5216bc30d85c30b7e16dc3128119011e048c9229325265203b4072814501860d2c17282db26e24d642698645021200d40e4838909f94d6631485af0b7e189427f8d6f04922614990c20312b148d60328d5919da))) (q (q (ReplayFast.packedGroup 6 0x36dc04380e1017a00542008353272935ce068816700ca00040f681d31b6e02f42008d0ba5ee36d2683c1ed19e707c46dc479b82ce1bf606881908d7f016c08146958aea0aa40c3934b1b8a1a540f48d728d2b08046a3808701a2059c05f80650c8a1e6c6cf926704ae02f420092c11b8515d610081ed0d2a35146a383450ae91a560b381ed01a2019404380e126f24dcc34d814702961e2c2ba86850d7e07a4683834519e64ddc6b940ab84f60344100816700ca02ac68581ed0dfa35246d880e126f24dcc34a814702961eb46e98cf50cda01dc9bb803d1ae91bf60b380ab1a1609ec06380bf00ca18a412e81e903e24cac10a936901c24de49b98699028e052c3ce85750dfa0d3418c82ed19de4ddc6b753698402354a995cd0b015618a42ba929185160d32685c0ab040209ec0b380c700ca35046c680e126f24cac9b9869919da051c0a4879d1a161bf491f93691b0a09644bcc2ed063102ae100827b01a2031c0558d411b1a4cac676937f028e0524685923f26d236141769383252225e29c1d3231b0d4da6117823326d14dfe9958ced040235040688167018e02fc94082ed1b0a086411781a126d34c9c6c3532b84023504043827b01a2059c06380bf0296062c94086b705da1e2c6c2867b042a086c01c809ca523059c063822f1b0a0bb494081491a160a2c91f528181c2021c994812e815708040688167018e030c03286290c4e0ac46a491c9010e0384055814702be0584940818b00aa0d3435a86b7045e1e743c58da10cb219c434c868504ae044c05e929100ee00541cd83530752373a948c0bf007a4da46ba40ab856202aa13dc619066e09ec154832f25220ac494080ab9ba64cac05f8037007202ac67a532b84023524068816700ca01dc338879d0d6a4dfa8e4c0c7017e06540cc91c89ba7043c1008189265637341df84c51ba54cae1008d4901c2043c0c480d102ce019499581130d2a1eb4358937f831a02fc9bac1490296344c1858cf4a657030c2628dd308964e0c6e7528184021864154832f05623524070810f031203440b380c300ca051c0c686b50f3a19c434c9281022613146e9844b077e373c9c18dcca50318a4313820102c2051c30c82a9065e0ac46a4810f031212b4068806500ee00f40f69281268d4ca635087af0d660632948c3370c3209ec154832f1b1a0c0c186898c86170154055427b866e0344087820102ce019418585751a82021c9bc86950d361eb43c586750d0a4a4405e827b1ada07dc6cc427b84023504043833701a2031c13d8d8726ee0a34676821b251b00e49465291818e186c2e185bf0b6e186498493071b36365c2c5818705b636349df8b1f07ae36548ef85288aeb08049ba816703da0344032808726f21a6c3c586850d7e15d40f48d068aeb15d494852b58a0e162a948c1e903e24ee2946c14b01394a1e6d686451b0515d6032816726f21a6c3c586c90d7e1a1404380d1018e18640cc8257017a0764283828d0b16086c1058209274615d417681871bb1341e0b380c70c3235c40cc8257017a076494c85070cef162c6dd430b866e0804314862702c20c2c68380870c52189c100816100ca059c683937903d207b434c879d0d4603840a380c70cee04c40978475250235c46db81fb030e3442940c0c7045e4df46bf8d6f030e4e846ba4d078402031c0f681e91a0d363e3c586b70319341e9bf8d448cef18a4313820102c2031c0f681e907a635f49be8db487a702fc960430b8402051c068810f02ce02fc032861b1a82021c07093790d361a643c5879d0d0a1a8c097813106160f9c6ca430b810e059c2e185b708ea365c0c382db1b1a2c7c18283d7017908060b380c7017e186c0bf818107a64a1c1858201252236346cb8d592792363c6c2932d0432086c017803302860fac0a38d95011619dc19c8d87277608bc3c58ced0cf6027233bd3c92522062c9b986b725021e2c685867b265202746764201818e02fc30d86191a0a4f3c26993ab0401134e0448085011633bc9618da684033414185928702fe059c03282011b42356c0688677017a1a0c269879d00064a3233bcd0504c2094c6d685911b39134e9438d051ab603440bf8da10616059c06380bf00ca186c33f86830f5a1e7433a86b10d3204449d380d7066e0ce40a18d9d028e0a34683821b01390806269830b250e05fc0b380650402000c995811104b24ad2100c4d3279e0c2c943817f02ce031c06180bf00ca186c1008143005e00c406b83eb02221a6c3c586850e2e02f412c825b03be37446ec85070a424af46e744d380ea034497980cb09a63572100c07504024f1c0bf8201274a051c0b38065017a19fc68387ad0cee1ac410f818d1ab94e9612c824f1b6108060a3817f02ce019410084d31a0e02f412c825b0b223762683c30b250e059c032867f0d061eb43ce86b10d32044406c818d19d24ca468344d3824603940688ce925864f046b24201828e341409180e502ce019404a80cb0cee086c1008221017a19fc3d686b1274a067c26981c28cef032c9e7830b250e05fc0b380c300ca027433c86770f3a1ebc34c8681022a02f4227825904b6373c6ec852107594f3e682830b250e06040bf8167018e02fc032861b1baa359c6d480d1011209649e780bd0cfe1a0c3d6879d0cea1ac434c93a702220cdc19c80d7000603646db81431a32) (ReplayFast.packedGroup 6 0x8340cb8d831afe153c42c53d3a3b235a40558201018e030c05f861b279e0fac9af83671a954ef66928ce51a4248fc58dc19716350f4e0328112861708040558d05254647640b380651ad24eac05e86850f161d84341879d0d3219fc3d686b107a64f3c9e98dad1b4e356c9e0830b277e34369de8da8861702ac68280bf028e05241858d0ca7a735a41e993cf040202ac68292a323b2059c03293ab017a1a043d786c505da4f54104821b27a54f566b480ab0732031c06181950b7e16dc29181dea7a735a41e993cf05da08040558d05254647640b38065275602f4342878b0dfe0e640ce80c7018616fc2db852303c60a34154833706314f4619b828ca79f02ac68282012797039491cd2391aa94f1e2a783e0a78b0bac8dd53bf840202ac6828d4302ce01949df53c1815634146ad82011a86059c03286290c4e33bc0b0814b275a36a49dfc1851a4a4de4940830303154eb630d86190c7e11d454053ab84b24f129afc6830f3a1c541a9803300ca0ed49af83a2a72b0aa40ee51d99ad20e640558d050402059c2038405254235546d683311bea4b0c6ec81851a020bb46b58d3b02964a026b4c591033919de9428d5e87cf1e6c6b343a5a50a371215ad2851a510676055820102ce031c0328619056a35140ce8db10306061c32b8d271b6e162c1ec80e10a0e36e46d983bb080a113c08991d90749067605582b5018e02fc30d819d253236ec1ec8db307fe0f9c6da419d8156341415a8d9d04b208046a282ed2546059c06380650c36183c30c80bd0d021ebc35086c50e4a19dc6d991df1b6a004c1ec8dbb0a9e2ecc5cf820f041a0f7431d847108ee066e0ce819b0ad246ea1ecc6192795004e12c82ed0022004c09a83d9041d19de10080ab1a0a4a8c15a8d9d04b2059c03280bd0d061e7438a80bf0c3636e41dd867707460d4c1ad93948cef031c30c85070a1619da67fd2f71bc10ad667f81f91ad10ab615a82ad23754ea68ef8deaa74f02ac6828da104024a8c05f80650c3600f40cb801504160d4c966c54f266933fe3128cff0b294a869668de907fe37ba6eecdd5030a34aa6c0c67f017933fe6ee93a7043e086c05581f91b024a8467f53a781564aa668292a89bbb02ac6828ddd255307e46d54ddd8c4a02ac3148d052552091c96180c70c32162c29082012546059c032824f1bba061c94693a7067235346a783ff0db54e9e1278625015618a468292a9048e4b0c10092a302ce019430d834d251a0ce417686db16be2d8c1eb93a383f237b2954c0ab1a0a08043148281069a4a340fc8d53152a36aa946c1f91bad2a5619c82ed152949369d282531b413776055820100ea360495493ad05920b140c440ab9bba4e0c2c880aaa47b034c2c88d5c9bbb02ac0f681f10b2236e2159d1df1b9d02ae0558183056635c66b8825f04c236326b8cd9b04ba3762159d3ab0156060c9d180c7017e0acc6cd8d6b1bb237d46b88dad043206840f48d829ae308046aa808702ce019491e80bd0d021ebc36286a1017e186c17681990412086c68d924d02650ace9d580ab03064e8c100861b0566365c6ea8d511ae236a41768ddd0806101c6e5cdcb1bd537766b88da9033208046a8808702ce02fc032861b017a1a0434187af0f3a1b1438a820f0a9e37ac8ef83eb1bc60d4c1b38511275237726b8c0c7017e08640d081e91afd0ace9d580ab0306059c03286290c361864204928d069a0acc9df8087017a1a0c3ce8715274e35c46ac8d8d1b2a361c31f93c09ae3031c0f681e91ae14f0619c847517d14efe10093b485674a3410082b3276b35040f68d44a51b10249d5820102ce02fc032861b251a03946a093b52546350c91c80bd0a9e477c1f5868325ca35341a983670f3a352c38a93a8a76b080432281e91a7d4a36159928d1ab207a49da528d88124eac0b38065010e02f4341879d0e2a0acc9d386850f161d8433f87ad0cea02ac0c180c7017e4f0431f93bf08ea369c10a822f04364a3467d53c1810e031c05f8da1042a08bc10d928d19e94efe0b384b4a77b18fc23a84b4a777186c30c8da11b4e18fc23a8ca2a74f031c05f80650c360f2c1f5803306a60d9c10c8da31b0a4e9c98642b388124eac0b38065010e02f4342878b0dfe1a043d787250d8a1a840558183017e186c1f382b2a74f14449d442b3810e10240b3861b0c1e18649bf82b31b1a47246e884750a9e2e7c1058ca507be0f841778639274d0ace30d860f0c3218fc1768ba3063a2ecc23a847308de15342a28d9505570acc15591baa6ff186c9bf8d60a773153c5cf53ab8156060c9d18201018e186c06880d3019634f46b08d671ad63574674822f2586356c9bfcd6505da153c23a8b9e815702ac9bf53a78ad200441b083632376053409853a3815606149bfcd2303e234e29b4c0c7017e06540cc82191a494cae30d8403080e4ef2960c21b0429499e2a78da09ae70a2c0e6479b830e3582055c79b015607c46b44b5d8f6a1e542d54b1b843608223cdc0ab1ab11a5630d8619277e0c0c1868ba284f7186c30c8b1b17d20c4c5af41d189622d72055c27b0156074434a879b05524d2c6c5479b84f602ac0e882011a8203440b380650dbe4de234ac0ab04f607449c1457586ca10e41c741d1830e03441008167017e019430d85750d2a1e6c35a86b70f3a1e2c32c86851ae607b40e981d11a8a)) (q (ReplayFast.packedGroup 6 0x370291dc0ab1a0a367a8ecc6850f161d8434087af0e4a1b1435092a302ce186c91d8133026200448ec82ed1b9e37648ef93c71ba14766342878b0ec2476291dc167017e051c8ec8d1b24764dd46b0523b8c3618641768b1b17462e7c8ef92338c7e48ca68dcd6b1bb2346c176821b026a003c10451d99b4236a46d68de78c7e12d2344c689017935ee24c82ed0c1e18642a784770026066e5d9820d041e0f7431d819a9a2f34dc23a8d34863737d423a8d12817704b40558167018e186c18d8187030a02ec6d18d7b1bce21648ef83d926620bb46b192811a2d358e69d84031a6921660c28187025a08040558d052546059c6b1932910b1379e6828da507b233e26d1cda304b2096c6e783d91bb1368e6828da11b4a0f649d54d7b81760c6c0c28187025a08040558d052546059c06380650c3602f434087af0d421b1442c91df07b234646bd812f001e038410792a51a7535ee18d80bb1a3219fc3d686b1030e059c176818d1ac13466341879d0d3219fc3d686b1030e02ac6828da1277e356a42ccd331b4a373c0709310817721646b480bb1a2f4cac6b540bb815634140968cf9017604a40958147033a080495180c300ca05240a58d1908064bdc68b8cfb1bc24ddc91f8d7d043600f40cb82090d8e1e7432c80151a5f0d4c1d44d198256344c1eb83cd170934563ce865899f34c342018dac90b30c6c0c380ab1a0a216467c8d03a7564f5a67cc31b030e21640958147025a067410080ab1a0a4a8c0b380bf00ca186c05e867f0d021a0c3d687af0f3a19b435886a10d8a1c9434c8cff1636477c67c8d6b0f363594009854f07ba083404d821b015e33a267cc129093204ac0a38185030e04b40ce820101563414951816700ca183c0a4814b19f20f4c9bc8411055206446818d150a8a15342a782ad1ba1345610080ab1a0a4a8c032820f163e00146e980769a070aa43078dd91a262c7c2a88549055933e66818ce526ee4ef258dc1471ac605240a58d1519f24ddc91f8b1b1af533fe10080ab1a0a4a8c0b38065017a1a0c3ce86990cfe1eb4358812d033a36849868dad27824ddc9d94859828e04b40ce80ab018e18642c583d91ac6052c67c93771bcd0c6e096819d040202ac68292a302ce019430c82b51afe0c6c0c48d2f0662096c05e867f0d061eb43ce86b10d32216467f8d3724ee359a67fc8590156341409682b504020c6c0c48d2f0662096c0ce8d7f2546059c30d847519fe477c6b2929b1a6933fe09682010156341495181671ac64a6c6994859840202ac68292a3033a04b46bf816700ca0ad418d81891a5e0cc412d80bd0d021ebc362861b028e04ac42c8d191bc521660958147040202ac68292a3033a04b46bf816700ca0ad418d81891a5e0cc412d80bd0d061e7438a86810f5e1b1430d847519fe477c6b28d350292052c68b8cfb26ee48fc10d885899ff11d467f4d2f833a02ac1008189250a04b406383d91b810c6e055819d025a35fc68282b504024a8c0b380650c36060c18582ed04b202f469786810f5e1a843628d69025e003c104820f04360c6c6f18df523be48ca18dc20101563414951816700ca02f4342878b0dfe04b40ce80c708ea344c31f93d1063535fe30d85912786378c9e693a89a5f051c0558d05025a0ad40c1830b04b20bb410092a302ce019430d80bd0d021ebc3628d691a5e378c6fa8d199ace477c0a4814b1bd6346467e854f247e086c1064d2f86160bb423a8d130c7e34a630c898c9a27186c91d430b8c36373c6ea91df08ea374215ad30d08ea36a2096c20101563414951816700ca35a48ec812d1aaa350c9e9825b017904b61858d690156341430d812d056a2e7c68981871b4237649ea854f1ba1344e30d812d056a2e7c30c8ba3249235a41cc82010b7e16dc0c483310ae6148c5ce42b5825a49241858167056a344c0c3879b250234aa689d24923b235a410080ab1a0a4a8c0b3806503120cc468980bd04b6368c0708d249a2734bc15ad24923b235a40948d13030e368c694412da74e492418591d91ad208040558d052546059c032812d056a02f49ec861b0c3206246bf8330856b4924185819d040202ac68292a302ce1a043d786a10262038415a8d2a825b4e9c924830b23b235a410080ab1a0a4a8c0b38065025a4d7c05e8da327b3061c9ebcda104b637626d1c0ab1a0a08040b380bf00ca186c0c4833104b634946d4844f08ea0f4c6d3869b07d61e2c1a983670e2e0e841da8da2a6bf0c2c0b3867f0f5a1ac4697818d0f3534be341879d0d3219fc3d686b124920674055820102ce019430c8189250a357c6979277831649dc9bc4d2fa492476405580c7018602fc30d8d3708ea34d41f5935f06ce34ba924c30b23b235a410080ab1a0a4a8c0b38065021e060c6ee8da11bb2096c05e86810f5e1c949ea92491ba14f5610080ab1a0a4a8c8ec816700ca0c2c6b48dd91b42096c05e80c7018602fc30d83eb26be0d9c6e653a78256049c68981871ad2344c19881830156341430d86191a5235fe12d8d251b52113c6438579191534a66898183033a02ac94291d904023414951816700ca02f4341879d0d3234a41e9844f1b89344e0a3830b23b235a40ce820101563414951816700ca36846ec8d6104b605240a580bd1a2633d43409377247e1ebc6ba821b0caa1b149d34859840202ac68292a30412) (q (ReplayFast.packedGroup 6 0x2f434087af0d421b1439288fb1b9e01cc8ef8dd1120e03241318da10332153c9e38b9f194a082c1ef801106c20d8c17786390ad204c424f91ba920f186c0489267120123ee44b8d8d0c3616fc2db83990a2214b447d88fd19422e7406482631b420a1c1018aee802704a401e861b0c32004c260861b0b224f0c6fa840708064ea49bb40138a9a004a2a8c28b0429004e094803d0c3618642c880131b2e366c31f8ba3120e242c06482ed2721004e0b9808700ca16446b880bd0d0a1e2c3b081290c3618642a8839923be004c68d82ed173e48cc5d14d1b80e600f468d81730252379a689c14b2759004e0b9808700ca02f434087af0e4a1b1435081290c3648fc68982ed0332004c1ed88850266082404d8147043602bc68045519ae204a401e861b0b7e16dc30c852d26ee154428888fb173a328c176863f1a3733e46d445518d021ebc36286a102e604a4043923f05da346c09940e980262e7c5d18133026a0f6c2a485510c7a127c07480e723754e8e389937f8f5e1c929bbc61b0c32378c6f4863f1746241c1768da519f3098c67c53759b0a08bc676536b9b36143c6fb535f99ea08bc6d043e980620fa208cc8970c3209d42c5803d066a0ccc2df85b70c1e1314903852900e6032440f8819023246aa957c0bd255e044a094c54d02514cae05e867f0d061eb43ce866d0e2a01dc00383a0a653048c30c816925da35841678334a623186c92952a58ae62e0a94fc2b1250f153c589528580e2099406452819ab608bc67452498b7e16dc30c924883371a84362872503350f6613983d888e705cc043847283370bb412c8173010e183c30c847708e2004c2a7819aa4ef18ec8dd524984d202ea91fcdad01224dc46cd81e9250d48ee1cc83ff033a369a8ecc25304ba361a6ecc26f1a5d153630d8619007a1302239c0e105624c12094d2f702510e962a683a4825311cc09480d11acd374e2858baa9af7365c6fa85bf0b6e378c2968d698a222eaa117c263045d04a66b484731bd604a46ea8d7b074b365c1d286569af711cc2a6c54d007a186413391d9066504a66b484731bea100c043806502e6098405e86810f5e1a843628725025234146d4854f05da35ec6bec20f001e04ba094cd6908e637d4201808702e6019413080bd0d021ebc3628d97025236a42a782ed0332083a094c4731b2e35a46fa8403010e05cc0328261017a04a42a6c1ed1b6d04a604886810f5e195433f87ad0cea11cc043806504c608bc10a821919fa086c0ca80390a9a02741e88129002934a62858d988cb7196c6c548598126186c42c83ea8a8b024c2a2489786623762239d2f708e5153601c80a08a8b086401983e888e711d444b84731ba209c41338db288e735a423a8def0c7e35f46d382ed1a510aae23a8d950c3218fc1768bb30a9a1514237847302ea183c342878b0dfe0aac18e4d7d9ad24f0c0438175112e0934032847504c636d406980c126e236546f7826d1ba218fc2c0850d1bd9160605e86870ec61e342c048979ad211d46f7846f08e64f0c0ba8087007a019430c8d7d1b4e096c44b8dd1066a0aa491f80bd0d021a0c34287af0f3a1e2c36286990dfe374c91d48979b4e1864176863f1136225c064523f81a2359291ecdef0b7e16dc30c923c9afb11d46be523d8a5a4ba45d7523b807a18646ca923d1ba248ec199523d9b2a066412d8175010e183c176863f0412083c18e85630a9a0aaa6bec09126e208646ca81a103d235f291dc1ed1b860d146da4df383da365a6b4cd690b2236dc0fc8df2a3b30d146e24dd3859e4de468b4db39b6a368e0f68d949ad311d497b8d638b224e8c6da4d2f8122346610c802519f133fe67d8247152b087c54a4cf98122032242cc027019119de10e82808403024413782190066186c1f5419d8b7e16dc30c809126e209bc05dc5290b1500f610080bb01a6032c01e8d4519ce4b0c2c893ce825b0f642c88db2815737d42278d3a807b02ec06980d10156357433b80bb01a2032c67492c31aca02ac6828d5b025a35ac2a7861b1ac200f41768b9f07a22e1201ec0bb01a2032c67492c31aca02ac6828d5b025a35ac2a780d31aba02d410092a31ac24dfc1768d67030a347c070803d1aae067c11b929e807b019401e819726d6083a096c0bb01a248f205dc0ab0402031c30d812d017635348ef83d9279d02ee05d812d040202ac68292a302ce031c032861b0c3234bc0c381851b4635a40ce885923be33e467f86a10f5e1a0405e8d6326620bb45d18b9f250215dc6b54cff826204cc07082ed1a5533e606380ab025a061c6d182011a0a4a8c0b3806519f2346405e419d9ad234bc0c380bb025a186c30c814719fe067458d91df26620bb45d18b9f0aee344c6bfc3cf16fd2c6e97b92a0833b051c67f8d69018e02ac0968d2f030e368c0c280bb033a080468292a302ce019430d80bd0cfe1a043d687af0cda1a8436287251a362c6c8ef8d7f01c204d41768d611ba2374c9e3800700ed35fe6958d3500264f1a58dcdcf05da2c6a67fcd69018e02ac0968d2f030e368c6828cf919fd34be0558d051a5e35a4063812d1b460cc412d819d250a367a697cd69015606740968d7f0176080468292a302ce019405e91d9250a0cc491f923b0c36477c10080ab1a0a4a8c0b38065017a1a043d78725017634bc9e38dc29a5f030c697523f825a) (ReplayFast.packedGroup 6 0x491432d82db0982098c922801301ca1864074891f0d364c3468d8d951a6a18fc1588b1704060a1c549469b8c36023c01e814501ae491400980e500ca022c201854f1b0a349415881110d361e2c34280bd01a2356a48fc01301d2186c047803d028a035c92280651b5a37d46dc808927861a6c3c586851be602f248ec013007a35346f3807319f1221601e861b0c3213042db85910b7e0e642968d71002600f4032861b0c3203a444283cb01260fac018835306ce487c6a58d551aa24b941da84070c7e0e8c48f87150f3a1a0c05e80cb2586339a442c5b70b2216fc1cc852d1ae2004c072803d0b861864950891d248a196c16d8263110a0224919854f25d237ac69a863f1b8548ce30d808f007a051406b9245002603a469d80ab1b360ac49828df381a235aa48ec5b70b7e0e642968013007a18646aa8d411aa2379c31f85110122098c48e80c88cb7186c32d4de780264f2a6e5cd2526e6356a6e1c44f192d22162db85bf073214b46d48d2f110936e60328d3b1ac6366a6d7c1771a7634d46bfc54f1a49358e15881109a5f36b42888d84910b18646d68d851a4a18fc1588b5090b309746c2465b811e051401180c88567113c089412d8e2219b2094c013007a186c6a48da1011e4adc0a240e982ee05ec69b92451aa1004e00980d101a63574074801301a20aca074c01301a603446ae81290cb604b44428897007a03a413288591ba2153c30d89e0910b196c176803d025203a430d8885250903a607493b11b192c6e6c688970c3616fc2db852d1b9e144465040e981d2196e00980d301a2357400980cb01a24a02096c5910026034c01e812d01d236c208cd2830e2503a617681290c36260a009c01301d2196c08c83310cae1c9434ac1ed2611046632d80e9002600f431486190ae209d4199833525ee4a7418081190d2a07b49838d968d2b36d42008db68cb703a400981290c52186c30c865b0d2a1c9458d82ed173e2e8c2bb834d1ad6342e19c8b5e963703a434a861b2662477c58d46958cb603a434a83d925ee342c6e783ff1ba1342e97b81290c360bb46b18d7f173d1a5601e92bb1a1637cc34a4d0b81d21a540f693068d2b004c074803d1a16378c2008dd484f71a5413d4d0b81d2004c1ff8d0a8cb703a4009803d0cb64f0c3928cf3080e100c95d8d1b8c36372a679cdad01224dc49304725a53236ea32dc0e9007a376432d930d080215346d4465ba5ee48ea096cdd91b3903a600980e9025a1c9432b865a8e4b04b4009803d0c52186413a8333066a4a74074932303da03a2096c72501d204b4954928d04e601c4094803d1a3504b6096872580264baa096c72501d2004c67993a5025933ce0748dc31b811c960b981691ac104b6094808700ca186c05e86810f5e1a8436281ed1b1a0bb444281350266003c0a382090436087c10e8ced25c235b2074c01301d204b432b8cf31b0d0e961368d2e825b03a400982751b720e9409681f11b0d0e9601e82750c32162c19a85bf0b6e0e6429482c51b5d03a600992eb002636c40b980e91a0a0e92074c0131b6205cc0948087007a019430d860f0c32476405e86810f5e1a8436287251bce378c6ec854d1b3a34440748db69bcf004c6d88173073206741d2c3a51b39378e30d92928cb707b432d4dd5a57636da6e1c03d1bb1220631f851119450e96043806500264e9405e86810f5e1a840fd8129007a186c6888881026a035c07083a49b8307b46c249079b6e113c6934639a62e095c6c343a58236349a009c129007a186c30c8279002601c46828265074a18e40968907112e032448585771201241e9e18dc08c7309941cc88590b224a821d2c01304ca00f46ea801304ca341403882790252048c01e86290c4e186c30c83a50c720ccc19a833705520b3c0968331120e2164064808d120205842a788371aca052c67d4907807a356c69280e101924dcc046814b19dd18e61d2801304ca34140388279025200f409689071b86346c31c4907912e216448380c89a37186c91946398c3618646d68da10c7e242c06445798c361864176863f17450e960098265025200f430d86191a360cd41548591066218e42bc84c1074918e668d8013007a18641328335059e3414094808700ca349442c825b1a6a02f431c937f0d0115e6043861b0c3203842278c87191615e49824d1b802609946828129010e00f403285911a0602f434087af0e4a379c68d808700ca004c68282650b22340c05e8071025200f430d8de324670bb444280c89bcf368444b88590c7237426f1c6850f161d840948de7247d37560b99328920f241c6e84dc39a0a3706094803d0c3618642608d5f8c36378c6d48df523be0bb49dc8dea9a371a043d787250026341401e861b0c32130409480871bea36a497b8deb0c730d6c9e340ad851602b21efc17302ea3752009c01304ce00f430c8333068a496c094861b07be21642c880c91b2a0cc404889010a9e36121efc013025216441988267007a1864199834524b6186c1ef8dc123be370c06480911202153c6cf43df8026099c01e861906660d1492d81290c3616fc2db839924920cc4296851111fa0322159c03d0c32099c19983451abd004e094803d0c36004c1ef8591266223ec15943df802600f430d861907be13046ea43df802636340948087007a019430d860f0c3205d42c88d71112e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a446ca8d351bde0ac434d8b168d230bb42e185b705b6186c3488859173e341c2a782b11b352166348861b0c32130423a8d170562365a348c2ed0c3618645868b1308ea153c91b463b8556164432d85b7002616fc296863b198a37446c68dcf112e01b4288854f11de2c6a31dc5b70b2216fc29682ab0cb6170c05582db05da18ec6ca8d351bde4ba41588b108c770aac2c886910cb50cc61588d331a76341c6b442b5802632f465a929f19bd0aae2c8865b0b8616dc05582db0c3618646d08da71b0a34946d682b1028a0e64260861b0c3236a415a863f168d05166d6861b0b7e16dc30786191b4a14b46978b11168a2d445a780e985d611dc238863b0a96150c8dd40ab81d2164432d885925760e6419880ab0c360aac6e88d610616225c2a792d3028a29f40a58cf485574aec1cc865b254624744468d951aca346c03493c30af20aac05e8145019a33ea446c2ed2576186c201854f111a2e7c23a819b1ace1ebc34080bd019a051467e491d85da4aec1cc861b1ad60c6c9698145144e23ee0a58d0090b316dc2df852d066201bc42c8dd11b1a373c44b88fb0a22153c477cbab02564b4454248598c36186417686911bde48f434dc63f0e491a4630d8619098218e617686190c72153c5d9863f1af518e62db85bf0a5a37a46fa84750c71196e91c807e8c73186c176857926d62e72198c0130c3633146688cdf05da153c5cf92bb15d104a66d685bf0b6e36942968d2f277503a66d380e91b5a100c6c28069002632fc6a1806f01564a8c6ad8129017a033496f4145809a01bc03e41298c36186426086850f161d846d684031a1a3682074c06f04d202ee0648029023502ae055825904ae3632055c8591b4100f623a8dc4802702ec0558013007a196a05dc0ab0d36004e01e861b0026024c05d4013815600f430d8129011e051401792ad02524914055863900260cc2072c78b0d21004e074801301ca4c542a7931a8c7302ac01e861b0c3209d41998335066e0aa4260861b011e00f40a280d724de051c92280e90c724dcc0bc8d668c73347c0b78d3681d303a448e803d015618e4074c0e9012600f430d80bb817604a2074c0e911de247601e80ab0cb709c432d48ef815603a434dc03d0c7318641388335058a004c6a340e98156170c2db80e90c72491467c8695a5124cbc1a282d68c7303440098d3c81d302ac01e861b0b8616dc30c80e9049a0ccc19a833705521a54047924524de051416b8147005e035c1a282190c72372a34ac0ab007a18641268333002635041288b531a8903a6055803d0c3604a40478145005e4ab434d80e90156004c07288ef06621a5448348ef8c3604a4047803d028a008c055888584ea032234dc01301ca03a405581290d3609b413a8907066224742a78da28d37186c047803d028a035c017926f028e491405580650c320ccc19a8219066e0aa46e58089017a19fc34187ad0f3a1ac434c818b0222347a094c88501d302ac009803d0b8616dc30c826706660cd41a2933905ad02ae009803d0c3602ac6a4808f028a00c499a801301564cec6a4861b011e00f40a280d7004600bc0948cf901ca022c5498d8d1a0a36841f5854f112e09cc2a680e907d301941f480bc8a9b0ffc1ec8dce87d30194341879d0d324e5408840e982d63582055d2f7015502ee1f48144815702ec0748d051bce186c047803d028a00c4055854d0d363782392c4c11bd51a6e03883a88a9b02ec0748d051bce186c047803d028a00c4094801301ca241c055801301ca3414038854d0a9e0ea46d2454d83f237da074c013007a186c30c80e9025202ac2a68da31bc5153605d8d71025222142a681fb0d361c942018cf28d374cb410d808b0c36023c01e814501ae49bc0a38cf9248a019405e867f0d061eb43ce86750d321a6c0f693c9013a33b411993268d3701946938d631b0d153634d854d123d02ae05d8129002603944778d051bce491467c8daf2756153405542b38672062a055cde70c36023c01e814501ae49141cc92a1002603940328ce7011602f4341879d0d32341c159854f0156044a159c065056636a2683cd7f1a75339e0328da71a6a37ac044844f255d241e6da8d9d0a9e36ea477cd4b0c3600f430c84c1017635c40948885011e491467c861b007a051406b83992542019447780bd0d061e7434c8ce7017604a46b88885248a186c047803d028a035c67c8399254207b448348ef8b6e0e642df852d011637bc69a8deb25d2113c47749079b6a4d1c693890701164c1205dc013007a02ec683807104e60f646a6808f0191341e0949383152704a4683488580264ed205dc03d0c3622140478145004602ec13980c8817722146a5812919f202ec1378a931b65352e009803d1a1f186c30c80e9898203a267cc0d101a63572549c35b07fe022c8ec861b011e00f40a280d7248a019405e86810d061ebc3ce86550d3224745498ce79a464c040894a938c36023c01e814501da035c0328199002a00ec0f68d0e923b37046ce48858252004c6a2801303f2354a05dc3990b7e16dc30c80ba87d74e949268d9c8253004c072803d0c3616441f58d49112e023c0a28031259a0fac09482631b410fae2c8803d0c360fac68282650cb64bd46f343eb802600f430d8885123a024c8ef83eb1a9a00c40a2491d910a16446b8803d0c36170c2db8619123a) (ReplayFast.packedGroup 6 0x2c8c17685771b4e4b0436d40e98616031c05f862901560d340a280e9095a06140c48215075208cc1048d591aba079c6ab42098436170c2db82db04f611c423b91d902e6021c30782b5067203545fa83d705d6152c2a183e71a460ab410443e780d21b6a175cd9b03ce360a15ac5c30b6e0b6c13d84771b0e36ec9a38209163e46f4585861906122cda104c27b08e211dc307861905d62fd20c4c5c30b6e0b6c314834d23b206241048d591ab635ac68f82b10569082613d847108ee05cc043860f0c320ce406a8bf507ae341c03380bd0d0a1e2c37f82090a9e152c2a18d85056211cc5838b230bbe4f12104c1731b3636b415889788313241c688939e81d302ac0a2818901d236ec1048db6861718a4055834d028a476430d8619061636546da8d6500d20ce406a8725066335946f78173010e186c30c93c30c7e02f45f48b670cfe04ac329430b8156051418583e7257603a2175c54b0a862c1c1758b2281d318a4055834d028a03a491480130c36186466f8cb915d2335c19c863f17d103a6314834d0c4e05841d480c501d218a43138161066235ac6b393ad0aa348c498f40e98c36183c30c83390aa2082467e814b146e287451e80e91475154630d8df51a0211d40a58a368663004c66f8cb90662335a1f3cdbb041237521d4c0910c52189493d82148413186c30c84750c7e27920e8c4b5017a4d5c3b04145828a024413782190c32162c01980250b7e16dc1d48528828b02ac0a28d951b6a07bc6f6414583a2030c05586290b8616dc1a68189030a0b6c104814505da493c0098cbd198232e465a833905622c1a104c62901560d342e185b703a21864063858b0312061416d827b0a0e47640b980870c4e1894123816107ce0bb42a882091ab22a54676420980d2066410481d903de0ac469c4209833201a436086bd0ec61e7434386c7041e08241eb821f263a02f22a8c5c30b6e0b6c6c38d5d268e154467843e79b3a36140f78daa83a302ac1858da705da36d4314861b0c320d346b283390982186c5af861916ce07446f543df9b4e36d4314862519fd0c6e176833916c62d7c1ea8b588617186c30c84c103110aae34280bc831318a4055834d031248a431486270c4a091c0b082ab05da0c2c18d84751ace2a5467e431b8c362d7c54f8339043e33a2185c61b1aba33c46db814b08ea289a155c61b1b3a33bc6ad8da902960ce423a8a368313004c30d8cbf198232e457482ed1a1504a654f83d5153102ae05580bf018e04a42c8865b0432007400991c1196d04a605580c7017e004c2df85b702520aac66285910312368410c803307bd062615585912662225c6b880ab1b1a47246e88013198a04a40b380c30a9e0c2c0c4879b249e01a40098cc5010e33d406680bd0d021ebc362807d041601441108d748617061418542ab8556004c9878cd0855716446b881290156031c05f86290c4e170c2df85b706360b6c1558645045e08640b0803307be021c009861b197a32d466f8cb9197632b403482b10806010c0a580cd14324b6c1ea8a12855702ac2e185b706360b6c2c880c30556493c1f3457980d24e821f3c5c30b6e0b6c15586290c4e05841f382ed0af2153c5168639a6aa4c7a2bccd9b1ad6340469d82b10aa3052c50543e78c36183c30c8dad1b0a33bc6928d5b0562052c5098a0b143203a450d43df8a4a470a18dc59102520e6405580c7017e06141ef92d307ce0074026821906350f9e061807c8637186c1f382ed0636357c2bc8a2711f635aa18dc4750636359c67e854f029628b21f3cdad19de356c6898da887bf004c314862719be2ba466b8cb90af232fc11781610663344c65641458186004c9278cbe8253021c0558167258a49249508d71025237446c688971b9e47241ad8511028a34ac07083310a9e36849af86451aea010c00a86550f5e1a0438980bd257a03341f343318b6e363492488971b9e14440098cc50b7e14b4314862716362eac0958a8526aa057a0a2cd8d2492225c6e785110b6e16fc29686290c4e186c0878ddd1ac211d458d854f1b424d7c117814b02c229ea094c5b7015649242df852d018e02fc2e18619025236546f792e90aa249246f792e90b6e16fc29686290c4e186c30c81851bd618fc91e8ca305da04ac6d38a87045e0582094c0ab249216dc2df852d258a021c06380bf0c52189c2e1812905b618e40a281fb0c8a08bc10a821902c2086c0ca83310d22364c6918d5926ea35b41ad80e10296010c066801507be0272348c2b11a4207ac69c433186621a446948d928d234bec198c61b16222d140958a16828b16dc2df852d028a0cc46c98d851b320bb42a78dd28c7316dc2df852d0c52189c30d8d9b1a7637a41588df70a1e2c445a29397025608bc0b08a168aa30b6c69a82b116222d4417683091b4e154458e433185620cc41768d24828b051415ac2ed250d0aae0098cbf05da0ad2094c0ab2492031c05f81850d2218e415581291b510aae155821885d70bac93b46918b6e16fc29680130c36186465e8cdf199a2ba44408cd6815702ac31dc09104c634621efcd150cf10aae012801d00f1028696b80a0815702ac1558d0f1a910aae95d83de8157186c30c80ab0b22196c155863b0d22374444b854f09820c2e0098cc5073201cc30d830b00fa013c02692cf263e29f2348c5c30b6e0b6c30d861905da)) (q (ReplayFast.packedGroup 6 0x19c630c86ec8cb702448f5421181220842305c5cd0c1513fe2e784fe83bb01c40ee43e581260f920f2c07103c9078603881e083bf01c40ef41e380e2078a10cc0910431084e0488212842b024410a42178122085a328c6190ca1193630c864c8c971864325464f8c32193a21fc5d1087d122e30d848a891b186c246448f8c36123a244c61b0911048603781208153023405440af811a02ba08dc06f023513f62e784fc8a0b173c28245018b9e1402281c5cf0a0511162e8844488831744220443d8ba210f2221c5d10885181e2e686068c1317343044653811e469209fc08f027d04f6047813c8287023c0a144918c3612421d6c073075900f61e5803c8c7b17ac302463986da47422d7c01319bd15de0098cd68aa3004c66a454d802633422a5c0131999150e0098cc8895f004c6604477802632fa239c013197911c60098cba87e7004c65c43eb802632d21f3c01319610f7e0098cac87b3004c65b43d7802633721d7ce2b029e38321d4c08701b605240974081810244021b1c6e306c31e4436a415d85f2090a0adc15d0c66056a198c1ef22990c6e0f7909286170c2c0a581491e290c2e7a3814f1f7101e6044817305da01e409742eb81121adc359878b0f5e1b243508d7c856b1b1c3ce8699055b05cc03482b126f1050619c8282817b19c43ce86b5031901fe36386c50f3a1ebc34c868100fe044a056c14b2149028603983ae810307b4757407f895e02f203cc079041d01f631e85fe80f34d0c352403d80f6170c2db803d248a1a5201ec07b0c3201e41978d7300f200f403d934b010209ea01ec07d00fe01ec133861900f20cd40c3934b0c52189c30d8161014200f431c8a7c807b01ec30c8335030e00f2050c01315d20502040c04d00f6099c30c8335017e02b4197407d80f201ec9a58d9f0a9e164492c407980f6099c2e185b70c3201e416b8183066635cc0508079010201f2117c8450191020603d925b249d01f603d85b70b8601e416b8183257601f4314862700f6058405082670c3216dc2e1807905ae060c199925b0c3608bc04082ad1acd0206314862702c2186c04082ad88ea154441b40819b52020467e422f80f616dc2e1807905ae060c92d826701910516381872c814301e413d408182960a2c413882080f30aa403d8267011618641a2939d06664bb405f80c3030e020403c807b04ce18641a2833301860284927807b04ce0d140a2828c81430aa4050807b04ce18641a28333030e004c65e8ae90282004c9be8cbb03d633720a0c013197201fc31486270c360584656814b14f90286040807b04ce18641a28333030e030c05f939d25da022c05080798c8a08bc0e681410436007403c8013196e32e45748cbb195a0384021814b019a0274098867503371eb434f40a180f6099c30c83450666028414680c3249e05163148625238a0922050c0130569020603d82670c320d141998187273a028413c808b0602186c3078d231a3a4da469b8d1708020a3410d81451a4a020412b8be5041632945cf86c70d960bbc19d879d0ec61c1435e872b0f6a07641f087950bba0d841b185aa828b01ec9ce82670c320d1419981871a3a345c68f8279060218a4313861b0c1e08bc0b08ce5029628dc52a83f307e246fa040c5911a0d01ee03d8081028a09ea0c5c085019e0894021809c810301ec009819b00f6004c1758081055a34141f5807b028a022c922801319824bcc65a8cb900ce05dc19c818b0302335c20092708317004c9228cb500ce022c30d861924de051c0c586b70f161a1405e84010982335a175c14519a10ab603d92450b8616dc16d862901020d3416f40ab81b20442040c08100f60ab40098cc501564ac215accbf0b22153c66f42ad810201c403d82ad015601e2156c08104ca3414038807b0026334465f859119be0ab466b863f0a9e4d82156c08f0302032213dc0131985020603d80810026066e0a28cc4810301ec92285c30b6e0b6c0408145a38202ae027808f0c52189c30d935c8143019c0348d228103048c97f9245011e004c30d8619197a334465c8cb500d20974045816d0562164466f84030a9e32fc9968645045e098c10c821b197632b401780cd0086028490f83d503022d1c31f8cd680f701ec0408013196e47146a2922f1a7d020603d80ab1a0a01f62c8865a80f702ac68292a3010201ec6e892eb1b62358406a81690026331468283eb0c3209cc1ec854d1b9e01ac1ad80bd0d061e7438a858b0a0e375c1d183b32446373203dc62901020d340558d05002601ec6688d65028a0f7a03dc0ab010218a41a6819b1a0a01c403d82ed00fa186c027804d259e4c7c5138a2d07aa288203dcd9d1b5607d403d8d6e83373414009861b197e330418d8cb8810302ac038801303360204662419b815601c4009819b010233420cdc591015601c40408d051a06099403880130b5e186c2df862519be32fc201854f05da2e7c0cd87af0f0e09ec666857d19ba141c0ef83ab033e332427e8cbb09d62e9a13dc403002615f42858cdc828b01c492740e9812246e2055c0ab01d235046a281ef1aa503a607480ab028a3632104c26f0b15062606384c0828b36c40f78dd680f7014403d40e9828a02ac8ec8173010e18a42e185b70c320d3418580bf018e03a46ca8db51bde3594034833901aa0cc46f5818505b634d45fa82b1160e) (q (ReplayFast.packedGroup 6 0x39840ac90190d2e421a0acc22f00da099c12b8199011201a40ac828d0436082c96e932105d642440c392f904890bae2048591212909167d290610192023479a815b02a22112117c16b20c105661a2908680ff01fc762826704ae06641a281591c1a39d40a5822e82b30d141338257033239d40ac822f911a08ba0acce75199e15343db8149047608e4715805502b218d2117c2eb051901fe133807f012a09140c187970e82056c036822e8f2f1e5c34bd24b00364702122c25703321a5c12287970f5a47148744797829642ca122c09504ce0d1497c828d0616086c10586c924f21a7c33e818d048901fe03f92291ee6060c1338345058e0cb203fc257033201a434b92291e423dcc1338089068a0a3410d820b0d8e4acc34082a925f20c2c03f8a1d1f0501fe364928f01c201fc098469782d205c481142eb8436082a15ac0ad056a398417581eb212515e612b819900d202ac34b92dd036e082a175d1c520d50ad60568257056a2a4c54a82eb04ae1eb42bc91c521dd15e612b87ad03321e5c2bc8b130e8247147e34b13a38a40aa54ac09504ae06640a5830b1cea42e4176820f0d8e4acc156874120450ad60568257056a2a4c54a82eb9da239d417682eb03192a56056819924523dec03c857901b63c843a08f14856b02040568257033202240348a9515260ad47688e0d05da023410786c725ba4acc99082ad1c8e01bc06481851dde10242c88ef2856b095c0cc8b13056a3dea589c1470f792a560408a951da22c2e1768988952b2a5497c830a952b051c14392d4952705cc0b490b8856b0c2c1768741041e0ad479047b7828e4b540548e7500aa052471540bd817a01da056c08120ee1edc74e8a931ec62a548528b0b02d202b413380cb00720a34588c21b0f692c2e1a29114960f164c31a4ae984b64b2a54ac7b71d3a2a4c7b180cb220241dc890825905da05cc54a82eb031a429254ad077152602b47b14a938f6e3a740408a9314324332549c1f7226128de00b925e943b061c1964a1b80aa497a50cc05727151ede83b80812452429488a8f63019a052c0b49101143244841a28267051a1edc10d8f63019a010c3da4a1984b21eb43db4a1384ce061c0644859830e22123d9c35507411ebe02f838e8f2b060c03788848f1f063404f92e70d6519e634786788637060c3ca408181020c6c884913f0f1e3dac884825720fe42b40a580cd0f5a471487047ad84421eca3d2c8410d1e4acc3d28076866300e406587ae863702043d6885906620c6a505c29305e10cc6198819902d2035412881ef1f0a087c0a58881041521668308859215515d602e85748f5b41dc3d69100810348a4040878f221125e6150891fa41e23be382833a8cbb044c8eb865c810348a44778080847f08fc11e863482b3056492f48ef91de48a40f681ef1de124761b2838e920f00cc1c848fb8b9a18d2477c7ad20ed225e21280fc911b05a4440cd8f0d911f063e0832c81cb039432e48598f5a07bc8604827804a070a410c2ef23751f0613a864a8aff15fc77947bd809a497a122cf4706163ee4020809c8483091431882408f73475427a47ada14a1ee43d647bb8e9e11e23dcc24f01aa48a47b1821f02961ecc3dbd1c521991ed604e8d8f0cf51ece02181970f5f02749c0820a8f5b3a740fc91308f4b03f422c811286d70dac1b485ca8f3b051c92f479b85721e6637486dc8f2f053c16c479581d6046a3c9c6870f2347cc999478f9d7607c48ac46fba5ba1bea16cc0db00f10b4616885bd05b10fa603883e880ff05e403f478d82ea4a6a3c5c0cd25b501e612c80788f0f02249ad478181164f1a3bdc06b26151de620092bc8eef18449714771810a46c23b7c61123551d9e2e691ce8ecb016c8ee40ab82d602aa1e9c16b07a51d8e30b93188ec3185c95f475780262ba23a6c05b03851d2e308922c8e8f1844902407780ca01da2adc6130ab5155e30985568ab3184c2ac45558c2615522a9c6130aa5120630a848088fb185423e44798c2a11e2097c087025d029604280a4841702241054131810e04c209ac08702690e8e03583a2813b021404e43dd81160f721d0c06b07410e9e03583a68267021c09941d980d2076208bc067022d044e0338112822b019c08a411180ce04421edc08b07b5027e042809e81470214051420f8112083a1f0c08b07c11906308864085e3185c178447f8c2a11fa23dc61508f50bde30b82f685eb185c17a42f38c2e0bca321c6110c850836044820c8e8301bc91847378f4a1dda39ac7a50e8d1cc63d2876e8d2b1ed434a472d8f6a1cc2368c7b50da119663ce86588e4b1e743a5468f8f3a1a3a391c7ad1b011c2e3d687228e131c2c38446f98e161be2373c70b0dcd1abe38586ae8e431d9c3ab471f8ece1d0238ac7670e6d1c3e3b387208d5b1d9c356470d8f221e02381c7910ef11bfe3c887348ddb1e4438f46d58f221dc232fc7c10cbd1b2e3e0877a8d8b1c0c3c746c18e061d9235ec7030e1d1ade3b1878c8d4b1e2c3b046a18f161d3234fc78b0d6d19563d786548d371ebc38646238f7a188a34cc7bb0c451a563d986228d231ee431146878f6e188a2d5c7990b551a163cb85aa8cbf1e4c2d540158cbe005232ec65d0029196632c80148cab195400a431985da05cc12c83188d0709b410c468181c2019c92a43a982d20ea233fc07126cd) (ReplayFast.packedGroup 6 0x364e6ae808d01223c240a48f3c9b1f030405f80930c320cd403d4d75811a0244047812b013635d4795821d1e5123362b188cc8ecf1d9c40fc2fb01651f6e1ea84788ecf030401581dd1ad2363c40f87d30fb635cc3f0880302561fec6c984670ecd364e00c91c1011e404471981f1203d1d9e00c91c1005a023c6c98d9520f2112c3b390749b2b0ac40f487629b2702340478dfd02a239426b9c093011e128c6b94d8f9b1a207e40f87da9b1b1f4c07d87f49b0b126c416481f8fa61f8401480190206030401581dd1ad2207c6c24d879f123bfc0a58f8a9b0b0a640478803054604ac36e8f891f324bf415882f2903f00a400c8103018202fc049808f0942123425d8335103e0c4c6a44d83899e080c6c0c3d50ab135fe2158d7d854635ee3738742816702340148019011e02cc0ad4d75811a02440478f2520ca087c8334d738826123a6b8c1b70ec535be00c802b038535b620891ac9ad7359c1588f89201e054478f4d69817e00a40904d67811a023c82a8f9902a23c9a6b2c58f0491358e2b682469ac3158c10182f70aaa1c3437a4d5f8d221b542774d5d811a02440478f2920ae05447cd4d5b90e20c4c4944d59803200ac0e44d4b8c2e1a5269ec6171a793526046808f1a92352a6abc5db1aad35266a48fb3029e3d026a5cd4b20b5355e15d85ff0cd319a43d54d53a0c6054479b4d518cce10aa66eccdd0851352e7cf81511e5d35260a4814b1e1d351e0a78f4884d709ac0d381de9a8b4ebc92881109a7f099469d4d3d8ac6080c3d892fd05e106b60d681af0b9534ee0cf81de9a7335dc17e925e9a6f033c06a8dfe9a6b177432147bf8f7e1e7a699d1b30bf934be26784f486f30de41d0460985be1822695c47507b5349e10f8d269a53016c0844d27813a4e043b44d2582e203840974d2384ce0a3244bc049112d3486048826d0191347e1f18f149a3b09c40ee468d877e109434680769a3703640708f008d1b1a3407e4d198ada35da68bc067255d345602f80349a27065c11087689a23136c687c5f30b9534361278197043a082a685c4070a160e8a383d1f30e0d341e18991a32352480a681c26706693406509835099ff13342784cfd894e18d267dc4a7087933e62f68606821b03b409e4107821a006c0834cf5882610f2679c46719a933c6398877e99df15ac31a4ced8b9a33a617e83978ada18d21c6c38d003e0e5a673c05906ce0e3a672c6050b7213fa66fc2910dce0a8266ec71f0d31335e37f83fa99ab128c209843e99a3157c58b4ccf89360e0c1fd4ccd89621202664c41308850bd618482f4998b06c415045578ac61ec4365855699870a4418682ba99831cf42144cbf8d221c342ac43698b8a13fc27e805f06d20e3a65ec6cb0d9d32ee6588cb98de647cc99b4cb78b520a8a65ac45b242d32c60438089163532b6043808b111a103c3a9873d08552fd62ea85fe97d3136426b803496cf104c2444b63850e0322446c49511192d4e2c380c8969f0c5c19e4b4781f6054a5a2c45b16252cde97e86a89647188c2cb85fe963f4d8c2fd4b1d8dfe1d5258dc29305ed2c5e045808915292c4e9b185fe96171e8c2ff4a95899e1562446c40f08fd1eb600d81c28f13016492f431d85da0c72364c05b03911a5e36481710d2d1b26364901502f2423a364c17702e605ec80e469782ea05cc82240ab8082019c066865301564a2c33a467da0760eec81c465382a202722c7c5cf039115fe25481648af300fc1da83a306f304b403b436386c639d40658f4686c703440668e0c863305f4078813c85b3121432942ad827a49b407b8488848b01646bb40b18b1e18d2056c4ab0c6902062f8864a80ff0dc41b785ca802b01fc00a80811d5e03448554081848a005603f8015019603447a3807f002a0344056808103d2286484d407986d60e3a00ac07f002a39849148f35019a418200ac07f015a020403c801501620c62059c10909560582058d2291d8a099c1a2937d1d1207ac778401581660b6400a8f73019a42ca052c2fd051900561338199016e02d403483450d2e0a3418587ad0436036c10586c70d9a49e434792b30d8a00540668f210d0216440ea857d1f0d005633e80b11e8e010405280fd002a0de491190ba816748a47158ec5016602c473a80db0332099c034834525724df47238e890af2011c154832d065e061c31b8eef055a4acc32c811306a6113c8e88ee4855b02dc05a87890b2215fa03cc07f00f20ab418cd2f905b338340668e74855b01e4056807f016a020491481991da20bb410786c9276e1b1c98182ad01d60b640ec8319066e3bc40f5850d1d123bcc134937c85b30aa408e4079815a066403f836305b248a43d680db00f23dec06690b88f5b3ee40668f1485b33b4416c8e2a86c70c2c9148362855b06647688e4705da0ab49a0820e86c738ac0a48e7480ff01fc056836303e245321b1c07f1d5e091612280ac86630d8c1134245848a07ac8a64245a38a435a03fc0ad010201fc12287ad04ae066444681f122e20d14133828d04363e14198814b21812a4e037818301912876133926a911b099c0f4888d068a2864874488d83e24df487a424580fe09143d680ac908b1d343dbc02f02051eb60f890928f2f0d1c31a42eb80ee0ad69c3809e848b01fc05681f1161645f2117c14b0319056602a8d7680ff02b404082b500fe)))) (q (q (ReplayFast.packedGroup 6 0x424e011801705fa040a83ccd9d09ed382684a8dda814b423c419807300e2029489681f1231d331e11a874c814b20cc82f883307860adc8478cc7098601cc038912f03da455c0398de5002603140118017160e0d1c05281029bdb09e40f68f9c998f01cc8c683c3232120f63df93449067423c039806f00da20cc7618e3f20fe3b1a419c2b7211e424c039807100da20f441983b71d36331c2c885271dda14344054cc780da01cc0388e9b03de42aa419c83d098642b4039806d106637b466383971c160ec47044ded80da42541cb8e12906701c40368ea3107a01cc03690b31dd642b484a9045238e0214037806d00c6393473c844b02d6033441985911dfa097c203851120f120ce036806f1c9a112c75f88331bda3ace759821f10ad37b60628025042520ce0368e7900de393422580c305fa37b4733814b106542ce039806d21233bac1d88ee2a0f3345c83c8011074d20f6039806d1dce20f4665cedf07663bda41ec06d215a130c66983971c1e009c00b83911dee42b42618ccb0c6201b473b80711d3e334c0398ee70186143c84891db05fa37b4731814b107a3bcc31e85f305c1424603690ad0986332c3188cd3018a42cc848828d215542ce038806d03de3a7a665c06d19a601cc77386351dee41141d98ede872f005c69c83971aed331e039806d19a6332c1d88cc6a15701cc03690aaa15b030c95d509180e601b484891c7068e42ae75f8eb9076e3af2848c06d212212ba852c16b0321427e10f82251cf9426e1108ea6a12b009c00b85d10b9e0e4a21dc027002e10ec1c7509380da01cc7748ef5076e3bea33bc67708ed4246038806d004e4c4401ec03d0a99423e15b84571f0e119c3fb88170bb21f746d0cda1266d421e21c8f869d833b2c1d98ec086bf167415142b7856e0d7a1aec0731f463edc0ad835d1e250d7e03680731c523ff47ff83c3098a3fea15bc2b707760ee480484c520190d760a587ce856f01b4717806d00de385483f84c51c590abe288825f25964b1c1d3801106be0d7498282b7055e17ec32f879ea0ff112c3fb46678cce17ea83cc717258e475c965800b022541ae267855f09e13dae26a84fe8f533dac751470f8e1e1ea23c5c0870f15419617d82e88a57483c15345278a5616e4293505f80e601c488981f122d919e60a886789e673ccc82f814f1e893cce0a881491e6533be2e78ceea0af17543205045804e005c2b583909e3f17bc78f5039a7460f6a815c3092429408e01383e4a03b0d6c1ed50198f42404690782a09f8f06ec9994e519bfe38646fc814b1c2d37fe7e38dff029e39427e3c151029237f233cc09f0cf203f27dcc56b09f936b62b38dac9f670be414583509f6315bc31a4faf8bda18124bcc29112f13e7e22590268af30d542bc4f9d80e601c40368e9b1f37432c0f991069f17079c0f48ebc9f1336741504f878046005c0844f83861a1d1c7bdc33b1ee71c243e34f6b83ce3afa7a4c50f1c393d1e31a84ab071d39fe0f78e7e9e8339ac0f78e6c9e7b07c40fc909e9e5f129431a4f2b9fc638840f88fce9e53202c3f2839f0fed3c860f681e921b53c7e03980710b0614aa779c07300e23aee26a85289bef01cc0368ec303d2439a6b2c62d1ac937d60be811a9be712940b24def86aa0ec41d04d99895610f2220c01f004e00b401991a10881349e85781ed214d1a9e2f8864c890b121490e412f83520772002c2ed043e00140978003001e349a002c6a7251e49e433d8787000a027209ac4750269349e1278d26822f05c407081168d8b121c8ef427f8116153c0cc827f0afb082c36686c50af909fe13f8d990af937b60ab810c9bd70dd41f24de982460f2c2464de78d221c342a94de38e1a1d526f0c6cb0db9377608d82da9baf24fc07d89c69bab1f3c07d87f0817701bc05d4dd380e2077c01580c89ba317a43024dcf8b0617bc3254dcd8bae17ea6e1c5651b85372e26784ee9aff166c2ce8d7e9b8b17c4191864e9b870dfc29d84ee9b8317542fd415982b2057a6ddc4d509f936e638a87729b6f15a404d86910dfe0ff26dac567037209f41154db380b202a26d8ce9522220ed48894dafa1fa44542a7911c9ab7358c3b349018d0e208e8f982a08fb3184c44847678fc2208c3ec881f0fa61d9c480812b011e0234796809b0fdd24063b3881f1ad224046ad82031025356e01480191ab6129c0828d5c92030c04434881f1201356e06080bf0122450c19a8d5b100519c62f786709b5b06e427b4d838ac2360a6d5c5e90c0d36a62f58606920300a400c81031a9121ae1ad927490d30304426c02b03b9208e426876710d6207c411812b10d22132435c81f104600a400c886b1ae61284082890090d3023404788691e5922fe24f88be8b5716ac38f84289b4f126c5894da58e3e16aa466c569119921a604d88689b473ec47ce814b1e1921862508d5a90a721844294da18dce1eac2ff48618ac22182462c49f093223126b5c08d0032024401581c9049135266ae8d4905da35aa6cfc08d0122091c120856f1ab1367636a86e29ac70be404680910516358a6cdc2910545366635b933c9b2f3eac0a58f049ad702340478d6b1a91365690793329b27133c27849019aba080c48047678ece0b926adc093011e12ec2464901818202fc049808f1202123425d83351ab635226aec0911aba364c0a5814f1f5d) (ReplayFast.packedGroup 6 0x34406282508fc7009c011802500da1fdc262844f1dc20ecc77d4453892a103c21440278046115c012807300e2009c00b838f0722119c3fb8f29102e113c22985271de615c42f7881b0fbb19048d485fe86bb01041ae47d5890e04fa3e7c4c70c691f260b580d51a2d1e760e18502878f005c69c425182d603641e392b30d6a06340a88f7e818b05ac0688013002e094406283c78b1e461a128d095078d031695986b50f3a0632031c73b0851008e031802507760ed41dc9185004a02940318ffb018a0ee41da8e090776004c1e39045238e09443f190c30f92439c25d881b0fba048c0618023027a0bf43ea83091ae11f2607c815b0f9e097e0a881491e6d094607c80c300460bec09e87dd0f9e375466a87ff0256354a062c02507760ee48cc406380c641fc0124063804a018c1cd87f680c701b405280f91cee334c0388e9f0aa21fac012806305520ac47698ef707663b7c1e38e0f02a21f3c2bf83410189018e3e4816b00da334c2a880d900c6094495580cd1c1e0f1c665425180e201b474f825104be3af42c88ef88fe309ec31a47eb80da01bc3f58e3f004a41fc3fb8ec7089e131476443c7a08a005c69c83c70c691fae01283bb00e601c488d81ed22a216442938f288b1f05e4227811280fb19e41f1402580fa00942c7478f883e0e3a2c7c07300e2428c0f890be872f0c2441e40c5818a030c1964025818a030c039806f004a05ac0b4816d02de40f480b904320920e5c873834109760cca1cbc02502d601bc039816f209234c4052806d0a9603e426187eb072e05943e7402580fa02943f886b5100a1e3c068803b00e601b42a5807100de009481a8d9101b21e942c7912c804b1e3c039806d0a9607a401287cf09520e5a2c7c4c7072d00960398017004a163c6bc4805814a03e4402857f0fd61f3a402c07d014a034401d86b325ce01cc036854b0c6218b431988050ca6086c82f880b104e37b47ce885783d2437a413c017104d202e06287970519201603980711ec207c47c047f180fa029406880c300e6008c0c681470f1e04f479947eb8186051c0118073014a01f43c78f33027e12840a887eb208a3df41e08f808fd701cc67b90b88f1f051c51b407d80fa1fda38dc1510e35195604481990ca91c6e066809e8cf333541c744378082053c07e43c7804e005c253838e86bb05443c7407d80da01cc0378e45014a03e41ae84c51dd211440368073098a3ba422b807d102e119c3f8807300da009c00b87eb071e0df476d407d80e601b47758071100a14d41bb880b078e149c78f871b0dda15c440d91a70f4e01f4321435d80da01cc0378e451dce112422e84591dd2205c3f884c30c0a16ec21f42af8082033433c427f8b8a110a11ec5910a4d02966df835d00e601b40528e7300da39c403683b31cf102966df835d00e601b40528ec11d8502966f28dbf1fe60294039806d086e131c11e8e291dd601b4039854b02de09fc42b863484ff0314039806d00c600942c9856d0b1a408c75c82131dda3b941288ead0812143413f423d9fe60d746df84c7014a3794039807111aa08f4474850f089e23b42c68526847b3fcc6df843706ba131c05288c1072e08f40b7806f00da393470980cd055d23ce1288cc691ab0d746df8ff3086e0294460823d0c69230625680c300de01b401380230c360fac988921f089e1d5c472443780da008c00b85d1021232ba157c0851fe60d746df80a5089e23042028de508ae01b40318cd91c62336c1eb84370c6a23cc157858d1df9230603684671dc623541be88c0998f095c75348e980de01b472183b31c9908f6037806d11d208f472648e980da0ecc7138857a21241947c3423d889e0314036802510ae08f47188e13198e424c75f82131d6508f600b8025047a070a42bc44f0c6201b47188e8f0a0a424c42b81bd11d137966df835d00e601c40368e9b1d320ecc7514dbf80e601c484390f5078244bc87a83c1210e004c7f980732202131c6f28fe71b7e18d46fb91098046005c0814df7802e009417e81c31bed3796263801300e6008c00b8de51ffe18d47c3810320cb119c83244378046005c21b84a90209440687a83c1210e01cc0f6859322ad43d6039835d210e01c489281f121e9201629a853b1016201487bc56b1b7543d61ae908700e64602877c7a70c01421e1dd83b5014a0d740378ffb208d0d767f980a500de009c00b835d071e10e484383bb1ff63e52843c06d004e005c1c7843900de3854718844f08ce15044794f8d80de01b40b781791c690d767c68ff3210e131c039806d0a96425482286350186009c01180171a720e3c233835d20ca04f2873c0c300464872387c70f07893e3601380171f1a0e3a847c6e7054d3e367f980a500e601bc21c8fe71f1a3fee22787f69feb1a7436084b69fe7423c0138023002e12a4253838f1fe6042c7fa4ff38046005c085807300da3fec71483bf1fe53fee1dc83b11c4d3fd6039806d1c5a3fec1da8ff4a177484c2fe50b980da152c31a50b3876e0ef476d50ad9c5a0edc71850ab87760ee4804508f814a20ce25684c8887710ec8bf83c3230110ee1df83c1231d0ade1da83bb07724612052c2b7211e20cc05290ab076a0ee421d8e090776004c8c290450c6a01c40128cc721ee07a489a443b8876130c8c150aba11e20cc05283b9077601c489a81ed22b5)) (q (ReplayFast.packedGroup 6 0x17ea8c1c4a3082610f466a8367230301741c84a558a6a295481a517f81f2366a3cec56b0f39425684a88c0a2fb1dfc39b85148ccb19942fe4979861a25e2699c55f1a66372a8adc5670d29456624a849b18a945368ea8dca89cb13948dd51358dce467a320c5730bba1902884c40f19b944061488b5d241943d60dc91b4a1cf157c66d4d7d9afa10ba861c0fb093a3e1c4604513873e14d422e85ff0f4e1c0c28950b988ae3742851c2910bca197a6a6c4d10ae6353284acd9d054d424e0de908f9e46468a843c2a7054616a42ce842d09d617f283fc5e90c95379e2b88de6a0cb179429793648f3b1e741f24db987f636e427a50638c9615c42a94f3d8bae3cf282fc057015141460de904f85220a82824d08f0c45410e348870d2069408e2af90228f3b00cc00f879ca06b13442b98552a04f0e0c1fb4cdf99be188a62fcc5f0ace159456a4c5f95ee15a462f465b837a196a811c5630ac22b4a693c21304c6349a3cec37506ce1e7280cc0fb1bed28ce5e4849f146533161488cc49ff715c47f9c2790b293e1e3b987750dce1c7c7c382a49f3b09e41214f9b8a5e37326fbcd7f1bed3e360f3833a9f0f16a42164f7da42217ea713ce2707c93d361b383e49e7b14bc2fe4f378be2193a65bccb7085936462b08d909e530e0c2b28cdc9e470a4480c4efd8c26133c2af8de68a5b03ec2964ef98256291a295c52b0bfd2c2e37985d516153bce17c88fa9dd303b40814ed3861a2d3a764d1fb05ed2c6e0958b1a9d8300c49294545818e151275fc17f06653af6018801f02113ace07c82a29d4f0a441524a958abe2a5273bc5e1061a190a738c5db0bf906ae0d58a0a9c930c249a291f7141538fe38f877299971ec465f874f1995389e1ba836709f906be0d781a109fd34de69b87c49c1f116c22f8c1c9c1348043214df78bfe37d63d0920f0e7633da6f6c5a90855379680c86009bab18446984a558baa29543bf435f8d2a1a1c3d091f306be17f26dfc4d51b6f17ac2914d9189a232fa295c52b0f4135e607d8a7c9ae303ec4994d43881a350a6b2c01f039135562d68634996b103465a4d53963606ac99947bf8f7e17fa6a6c39f0a25156e26885730ab5351e1c091e49a8703ec65a46678cce10a265ac5d91969350637382a2969f2d3c8d14d378f464d12698c6950f424d1265fc613197d34be18487629a5b184434a87a11b81349e13785949a0f17a43274cc1881a33043bf4ce98c26157c6744cf7996e10aa674c4cf197d336e30885d5162533669b18600800b094c0024ccd893e36da663c5e11a0d1ed606687b4814b03440524cb3819a0d72315c62b1ac932b679e8d26901703440c6431d84b20c7232dc55f10151956046865a886f036c21b443b80d2195215bc2b7087504d60ba81348ca701043294ca9882233323c3c2590f0d1e0620187808ef7096c3bd477980d61de23b8c0390ee11f560c087d48e37010438d48c18abe34ba3ecc0f11be9034e0698d368daf0c343a3452d892a32b2100c0870c36022c6a791df1a9a02246a18d051a8208046aa85bf0b6e14b2039c61b028600c4936925302fe01ea036c0c300da01cc2a5861b0c3223042608576890b0604242455d8c2e1f6216cc18105b1069e65981a7010a022c2b6856b0aba07147a9455d8ad615b436b43f9a5ea0f9420983670885069e0d38cb3010a02242b6856b038a1b5c7a641a78ada069c1fc8ca904de0f941b6855c995332bc109455d8c26157404580890a4e32a44064cb39966331a665c5a508fd331e2b6856b1aee015c0458089198e1b5c86b4cc79aee015c026801d034e084c13186d70116438474481ed219932ce2b68b179aee23b600f83e48daf06ec0db885a87f323b42ae808b010a022458b856b121e06f411486d70e2a0fe2657c03307c932a62688cbe8a5b1444296880c962f15b442f49098c2218544844b11837a08a252ac7a30bf928de0cf81dc91db15ac463856d0aba02140448851037a232c1148cbd162d23a6233863c91ab104c67d488586461a9a42bc5330372159c67f437984ca078a006c02f00360722000d32b000200341bc4827833e078240dc05b0215201624a8804902f45c48bc854f2291202e1c18d2e900b127424d8a5484bf097c6a390628fff129c21f45e38bc617642ef8ca88fef1fdc24a849b136d1fde4e2849912711fae2f984d50a451f8e60680fb148d19f673c8e131c9a02ac718448581ee121232dc06d110918b602791cc878f1284209848a821b0604086425189ba00d20d3c1a70cb503167cd81ed10ad02960b892650d0102061998081065901c60db81bb140d01be2b6828c804f12a46744025833e0792011c56509dd005e03780170046009401383b90776413a013c06f00da39241db8e4c802f008c3f58025014a009c1da83bb00e218c400b407180e2131c037806d07d618d4822904680e301bc84a8d2c802f0eec262806f002e01c40b7905080e301bc8124017877601bc81283bb00e201bc00b8d391e4501c6068862d0076131c037806d07d601c40a887b50436202c41380c503da07cc81340c580e601bc33e402780de01b401183eb004a32cc01387cf078e37ec037806d004613147258f8d1c6a029402080cd02a23934588806d004601bc0388e39104e07ac71b4027a08a23a2011c0a50fc600941dd83b5004e008c06c84c5217a) (q (ReplayFast.packedGroup 6 0x15ac17d84ab0c6a186c997d2f500f510ee2b5843b24920164673c38f09ae13fa36cc2430d060d3233bc1cd0ced10ee09b82fb245215ac2e780570952415c36c827b21ee10ec1728d29005e070c14584af069a4c4c18f858a8db3339c122443ba6de015c17d83370ad6173c31a861b0a8609ec23b83e700924cbc0e1821b05164bd4257807b0a9a093c94b835708e6057c979925d0506035c21d86d8a65f0bec0af9311806600bc92e9305a62201ea1b9c37324a5454e2e086348dc31b841504cc38b8a123a64ac5e319292e2e952856919b6126c24b8b8a9957188c66e86e726664c12380c2590e012d5619d821d1c9108ce13881de826f08cc09b856b1986015c0e184d909f91c0617687008ef732ac58246bb976a0c0c5aa433d86120cf232bd32f246116be70785631ba908ce09b90f7245215ac2e7821b05fa4cd425490570b7e186c2819253046608dc8a9854d00f611dc25785af065e195c12780a10a9e0aa4239854b03321dec35d820a9dcf0ecc773533985d245d2661c137249104ee252841b027643a23ccd04f0f32330a99ac56b09ae04dc27e53318272122a997cd950e092f0629b854117813d1e29b8ac6826f0164046856b0b9e3d1c7b584a9048a0bf40df8237047e339c2ca806d0712161401a80c901fe04da673cce70b9e0bf411f91e100f64974946532b84064b82994c5bb239d2c862f991230b952c5658a8b20a64f311c2b08c80a63b0c24584474b86121d2a790c5410a6e2dca75ac569045530de29b8c369d033ad47408f2121914c3620992e2a60306dc9804b5b96b64a8e0db933281e70b5c07985ca995732ac1018bb48fbb15043ee4f479e8e091290ccacb0fbb14e457e4397872e1f72891c29b2245454e90c8634872f454c1cb8aa30ae62a92575caeb1609454e9518ab69d6b4c3475a4f479e9a3d1a891c29d00693d1e7a3823705fa15ac2e7931c9daf454c76b81ed22454c8e726844f1dd54c7e13981dea63b415c2ca9219a43201ea940c5d525011f762ea87dca637415c98cc2e904f52c865b2831316413d1e02c8f46a62b12b49714137826e057a952d2a517094c360f981e71d293d1e17e856b0b9e13fc2df84d71e8d4c2e96b899ea41310442589208a6133b2c8a881ed22354c1e25591a1006a03fc21f530597262e1c1be8b76a6032e2463582931bc93ad68818f211d690a7e14f836a800301ac00052ff80ba042258ac30d06122c5297dcb5f092e2d62974c4a911f54b9614e82d2a5bf4b7c88181f11d694b8e2528488a5c34ccc18481aaa403480473b522d85d248b264bc5d7192d4b7e0f781f91d29369e22d8da6a0af12a431a4d379a6e415a96dc9cf136211644ed52d79326116c4ca52d5938a116c4e852d388320f925efcbc708ba2f7a962d2c513992bae5758acca5a330ec22e8c9aa59f117c4e14adb95b6117c22d8ac095b72b6c22e8abe9c1f383c608845d18e54b361c0914ca58b26bc22c89d8a0f341e41504dc3899e370a8e1c1bd238543b64f18497137d32562ee8c94a1d30f9424750d5a1aa43b42a790e8a587133c2a952c187aa314295fc4950936316295ec49716254aee308861319014ae6186833aa56f0b7c30352b196a6192a380c0db0e0147ee8f88350a363184c24b91fa89b746c4278425189b609428ecc37723b14abe2d4847aa1eb133c2af90f48f7f17543df50efa1de13c27c4cf891181364e2af8d92a1eb14f487a4af795ee184c5738c5f16894ab62c18dcf142616528d9c70b0ce943be36a90eea203176c8804ae18ace157c5704d938bf646cc6c9527ba4f61b721fbcb1d07ed1eee3dd876a9b4b369421652a98246057a6f6c68723a61cf46f646d78dae4806900904ea54715cc55a514d8c264532411c5a910454a867c48d92a53f18543098c9e9bc7378c2a9529d8a6233fa94dc3d507ed317e8118c5ea53301fc05052939c7e13da66bccd70ea94a360af816125130154084528789fa017c0e152818bfe46a43214a558ae212b483f446d88da2952915d22b0e2549ee3a7847aa4ef00740178108a4df18543098c58a4d716a48ee526780be4896912838e9f0709f47c152618c22184c655525b86fa479292cc1b71bc9418e2569062a4ab09cc0ee46c7832e19643638768968b17645a252518ad63daa927c6ff0e7d49361bb92498ad61412922d2450ad215845705245988a158c567523f881e46b291ec01d00660e3a91dcb13241b166c66e4d0f8b9e13546874ca58c263292591cb230dce483415052398a6e48e2333c5a90b3a199a91cc541181d48de30a861318f12cee2ed85d7167548ce14885db057148c613e833a802f005c3f2522fa3a2149a5a8c5d50bb6175c5a8522d82360b420b1c08f011a058a90bc9d707aa26d2591c7ab164548362d1859d1625481607e9241031947ee3d8874f23592c0e58185610ac62b62581cb030ad231a2633cc670ac2158c56b4c67960215a463351f788ae1112759c40b0b523aca8f5c5bb086218127bdcf7b0c8547760db82a0a3b3102c21e51d58962415a236c535268a37543cf91a708da19028e7d1d10a513ace7598442a39b06c49784ca58c22185465251c9836e413a884c6152211470e9a291b9a36a1e842d39010a36316747c451ab8ad6389a8d2cd9d19fd467e2c28527230f09942ca44dd8be613742e54c8b8baa17646455185a366) (ReplayFast.packedGroup 6 0x83c22b833f06220a54633879d0662145419c8556867f0a54962820e852b01b41078457095215ac2e7833f06221e7414a8339882633540ab848e852b01b4107829517be12a422b92d115d61324174898d0406130406392c1030e085489c9143067242a219fc29525b6083a14ac20f08ae12a4036856b0b9e0cfc18882950826335467a8157071243a214ac56b00da12a4107845706ba0a541cb8f2109920c2425692150f8e1c2419d8279031316540c4858a844f080c1134397899212b441e8d3706124a9457e8dd5092e2e7214ac7dd052a0c24419883c8623415c18885c119f50d761ae87c5036e2f049a28dd50f42365497d433f841e115c254806d1c1e2b6c2b192d7072e20cc19f4397a472116c22f853718350cfe6ea883d1a6e0c242b992a509362e3a188d2232631083e036820f21ee15ac7b592670712017c0e1819f245e164491182e904474b7c984420f841e2c0c036833112c222041118bb1072d088e036820f16062c8c19883110f3a088c254833e872f48e45d9433197ee2c145da877b04fa06dc19892a286230e5c440831116020a4c24b83f491033194603853526010fd66518c290a6a4962188cb89175e0c445d1439795b22bfc57a83118bae4af2107c20f0ad612a403681370f3a088c1fa837711020c442ab85148623107c0a38311072d2206209848f02ae110a1fac06d041e0fd428a8c951102155c4c58309036e2d52440cbad1725208e10192a30e6f37842aa45578aae195c5d08b87092e1cda2abc61117e62fc45b28bd317ce080c2b983d5092e155a1fac06d0f3a088c107841f0ad612a409b8147072e0c4419fc413261a123c0ab84c519a90c465fa87ab0e120fd44808bf50f561c243d0920f0da2175457e827d24620cfc18881b70a560a841158297019a01049024667a48203f21facbf50f42483c3e28cdb25464bea1cbcbf50f421bc43ee8397095a4c341ae8cab052b2a9454f8a9915460a5454b435d95522ad45588ab715560a562b0846c841f01b409b820f06ba208c14a435d97ea1e84378835d0cce2fd43d587090f421bc49078ab917ea1e8436885d515fa336c0db827d0a5608ac21383f516f5199e5fa87a1241e1f145ac8cda86bb1f741ae8cab0ccd083e036820f0a2a208e30888811046195e184865687bf12bc14083de92030c249408ffb0675199e5568aa906fa2aaa1aeca9b15320df454b42238b9e15ac254806d154e471498d420f895201b409b820f0fba17542ff87a1241e4a8c790420f8f3a24042ea85ff0f561c243d0877d241e1b440a38aaf16b6199c1118afd04fa06dc19f92310456083c295816d019a0d7424d83f1206a2e3a557c5d50bfe1e8439d86f10c220e5c55784ad091a048c5c58bd985264c5a5c5caa515362a6454e85611b4d2a9e2b585cf20ae16fc5538502920317542ff87ab0e121e843be920f0da2051c4808b5b0446199c3108b8b04fa06dc19f92310456083c2958de502da03342d3835d07e2154a480c5d50bfe1e8439d86f112022f64655d38905263da498b4bd99536114c54f4aa7954e3d5482b4bb3976618043d0920f25452ece5c48b950ad22ec624d8b00975b2f1429c8bf097272f145f88b65036e4ccc37186ed23362f725aad3330dba469c3b1920302462b8e25683c6852b2b8c56b837d1595083e31093450f561c243d0920f0da24ccc150829504fa0cfc918822b044e05b4187820e92032ab42298ab08caf06dc32b482397262e1c2b4849b036e1a1c4118caa91032f645b28bd3036e0a4c2b4849b1201083e0668881041d199e1848b552665088e696856917ea1e8490786672666088c72446678cce2dea5adcbf50f42483c5d68b5996b6126c9518b58975b2fd43d0920f1a5a15a45e486678cce4772557caad15522aac24d91e5155d2c8e30b861317652c060db8b228f27185c3c94afd8ad2158c5c247378c222ec45c38ba1036e0f5439b4ab986120cec10ed333043a282a553cd2300f618d23e2c5690ac62f4228ad2190a291cde39b85630f621a1c36591f3206a4ccc5d6473797620c2432b4515954e2ae457e8b010612177426885730c861f0c3e287c7241e1cdc38493331f1a14527b6c30924613d4e7a990e1043e435a7b4c12301f2056a7aad2230ced1f763ee8f46844b08948a08f6d0442438a112cf55043a08947b44f559eaa087c86c531786120bca33bc4af00f619dc238531381820a32981c26304291bbe31a86ef02c14bb62b590f724ce3daa960c0c705194a1e2b584fe80db04dc2b585cf05f612a482b816102ca01b4992929085030734140821f08ed01b62e782fb0c6a16fc036850305f605840b293110e99068e2e381a3250d32660bf921c8f5b00bc3d64c8999124b0464c52b580be13f2036c06d02c20594047931101da4c9402e807b06ce00d25cecb9f0ae62e7221dd25309ae0d9c281400b80161c8a1f9c0d902250766145824a833b0b947d94137826e0bec914856b0b9e10ec25586350b7e186c0ec8f6b0a06016497a807b267611c417d8345095e19dc1219313075606720ecc13708764cd49a09229026e173c2b582fb095618d41f9936f08ee16fc2db85c1066e051c1a29297095e11cc98b92f303324d1c0aa938f05ca4bb4154831f2626063c35a9303256a07629a3c56b08860e248e79343a3fe16529a0c05726773ecc6bb53358b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54407181111f2610147c7411182224e140a8819113b2150480684051ffd06461cd901503a5038e3ec938501c606440e983bb03f23f9c1a28fde83a740342278ffe81c71f649c28301066e038c0c8cf8f022b0eec7ca40e380ca0334042819113b21ad435892b30e46044c08a854103a6038c2ed85fb0cd20ae2731cc952446019c0a3814b02a2129c70b82d9098a051c0bf8f4d05590b6625382d89cb70f0c1dc904a992b129c0879223028e052c0338439099204347318341270a396c0a58c9507724212731c4a7087213240a3810d0ba2043c911814b07ce019c0888351270a3ba47318e5e9dd3398c83e8ee903da4a5c83a411186862c1a033c10f2446129c0338111087213240a3810d0872052c9c28e632109044608781510296488c9c281111fc7385c77acfa307763ea2088c147094e044416cc4c905b210fa088c147094e10c426281111e42050c7a684888223129c0a3810f00ce0d3c1a582f90862131498180cd24461f649c28151010a0cdc7a68489055a050c0638167005e035c0c886b1202e1eb492881df022201ac7fd872304ba09647e641119f1e3bd40884067a446051c0a583e7094e17446c384a700ce1324911810f08724e140a88337202e3f8c7148fff202b07e47ef4fe3819a02147f18e2f1c42101412990149fc701ac0b680cd010a0eec8068fe3080a094c93850179c4a3fb41dd8ff0a02b01ac0b692709ff70e6c1ce89d480cf043c0a8814b028e488c25384c500ce10fc9c282d91f46385c1dc8fa680cf051c08681470ba2129c087922302960f9c6c3834d00ba0be431884c5066e3fec08187ad09fe019c26a83aaa02705b480a406781ae03ac0334ffb80ba399e1c880310205398e73183b9076e399a731ce630776425a033c0cd010a37bc033816b03221ad434f92b302263ba4225839b211a420412982aa9dd3397c83481f320f937be719901b0772405a6c3c347160d0f9e03983d8821f361c31883e70296488c0878def069a0d449c78ee91c66404c0fc901e9fd3460c2474ee987ce01740a38ee89bdf361c3188625094e1744583410f87ce10e402e814724460cdc20f8ee9021d2b062258460821f05ac087814b019a2b040c886b510821c945fb846108964e1472f4d87894e488c0a583e7087213240a385d1021a0f648ed8ffa992b051c6f74bf7807201da560c0cd1cc6406c01c816b17ee06421f3c1512446129c2e883e71b0e1ffc22b84672152476c0a88ac11fd2435c64a8b68a1af026c64a8a96a15315b47fd50a5960e2a9c1a64ac197f6026c5604ffb9342026c4a74d87819a488c0a8814b028e025419b84a70862105c26482d91c2e00e403b86730d3e42940c88d8702ce046a7f4cacb013630127c6c09b12bd3c8600d8f209ed30a641794f55830a047a6f0c05f006a0e246f046df81b21b7a790c03107210a7e0198031053d1b7e0b581510082199e3338190822305ac36f81109def22143b34ef5a2260ac48ae4ee78ade13f276fc04f02113ace0fb8e1c857b019c03482bc82bb15b40ae4e09894212ec2454df784e6078a6f7c15102963fa4086908889b737bc2cc84da9bdf46e42fe4de581f612746fb402584e600926f0c05f0395372e26a925121ee489c6d0c05f239e076c0e14d518b8a37ac2474d3795b6257a3aec4b302624a0c3ae4211a2f6455c7c08211043e452a67ac321069d1c3e38785fa99cf127c6ea4caf85f24a425d1c49f19b11e6622d8ba317e917862f087988ed31444286916c81470d6c1ff806b011605c43449321028a4b7497383db0ed204ac0514cab84de32bc10c477b8076036c0a480d102621dec03b4ca3880a37ba64bc3ff06b60e82175c3bf07de0baa405c16f101503c607887d48d1b00ec346471d8e761c7264ac5d91b41319e07d8d9a98370a4c1794bf7a4e601da5f8c4ab23d92f7e37882f0978312742174bb58c2e0a4c32f4bb3a41e185c149865f0d2a124c7594bb19aa217ea5d7c29906060ae25d6c56d051616525d1c7a10e76478a13fc27f0a052e760d68218863b05cc18e4b938abe4b0a5c7c61919dd2e2e2af8dca8cab061c32a4653819a194a0dfc56f037d2c8e3088b2296cb477c03d4b5b80ce4aaa3c6c0870f192d660b583f296ab0a140644b01892e1a1a082c05d23c2041257ac5e90c9609d46834aeba3c24bfa55cc4c9094e12a4083464d85fa415a2c4c5ef0b12193255bc1fb04812ad62b58ab1a55a19c2557c0fb266d2ab624d925a955701741c74aa9892e2c7a553c327064a0322551c24b04920a1410c4a9f80b201740ad4a9b811e024c2474961856e3b7c7738ef6920346648c683bb1de9220626b838909f91fc606780048fbb339c28247c7892a44223e2c5c70b720b523bdd2830cdd147e28f85ca8d770bec2bf45e3881e10b22abc187066514562f9852887eb104c20b921c8673494c03d41bf89b206fc27f420f9a0a04dc29241af835e086209bc585043101b603682e9041e0bf409b856b0b9e12a419c81c123821fc21cbc16502c203b4694435d853a487219fc6bb17ed0ce62b582870623136494342958bc6325a143c24904960a1c10c420f852a43dc19c83890ad63dac02f84d5041e115c254806d0b9e070c0cf8f4d0622473c2dd85f30ffe0b840ab92f9091e132426092c104450ce6976829486630c247049332852b173c2b5806d0952) (ReplayFast.packedGroup 6 0x1c6a5d7c4cd1abd2aa62af914c952306f44f549078b0a1652426c93b01f6270a3f2c29305ef080c17b47db83764e323ddc56b086e16523dbcdf706f216523d4d11b20820ac48b0475b81da1f52387c303233a0cec0fd8f9c8ddf12748e946df8c2e46fa056c5d105fa02b235cc1b920d503ce16982d7030603cc08d46b7837a136a334c1bb09b5199e0d891b48cb315bc27f457b8af61ea4747457b8af607b40f490e48af743440f9910c8a2318a431282430ced12de0fa81e71d4512d686881ed1d1d118e2ea8567238511462e8861b094618d221bd07f142647f220bc0d902d648121f8c62f0c66091a1f3c0571aed0f8624a840f099e0e0c01183d50f750f4602e843c85e30c4c14c82f0822b10443ed410f87a2043c08a43d38956110a1e8c15102290e6e0a881491e4d0dce8ae850f221d0c562258b5884df09bc10c42d98bca07545d74283954e193a140c37f0045098e24e86948423119c30241fd83a644c48c48511232d074e0e9912b0a1644ca0e9c50f0a1a462a0cac195029e05247a141959e62054482e419183223c4a0c7c18f1e0d064e78b8fa702963eea0c8cfb702963e8a0c7cf9902963eb208acf3f02923cb2087c14f20b1039e0dd81b71521029642680c880cf07b47b24003821e029403380cd2446025419b81930d6a1acc95992e71e9a039c9c28115031e0644001819500f612bc93f8280832b0654253818f0ba2476c066922300ce0294087833703261ad495986b325ce3d340739385022a10e4264810d0322000c21a848f012a017449e8103125a1eb47a9893707aa250a0e6c1e303be0b2c0d44195831e129c2e891db014a045402e8103005e085a001c5d1094e0174001864504c611c48ed87b70425000e253843900ba17440e6809d0006074c1458194839b129c21c85d100ba086c0e641d38aa248d41f5854b0896044a0e6c1950aa2152c1db83d6832b16443cb810312861eb486a4191808606dc04e418f822a3d3405284a70872132431885d10c4a2c1c1a68187208a10d402e810d091e15ac1c8802d214a13020c5c0390139045625380a50872132404a80dd0ba20bec0c086ef0ada129c052843905f6174404a84c901ba06043779045103e03fc02e811509f6241c6f04115894e029421c84c901fe025406e85d105f6060490f8b070dde47d41a8881f270a039c19b8067019a064c35c86610d664b9c35a8725021e01749118301208a025419b841f039a0324126831f04e209d42b583910a4e00cc17285f70316089408a846283170274141895912b6010c29990e4822b025408a821108960ee47264115876e0f0c84f8eb88223038408940e78222033419b806703261ad44208bf70d664b9c25380a50872132407c9223012a0ddc2e889350fca03fc17d80dd0302487c3778b0723ea34844d680e72129044603380a5012a129c21c84c90ba226a449a82fb01ba06042b586ee821f129c052843927361322073c0430316426c04e40dd85f60582052c0cd2446019c04a86bb014a010420f83370dbe039c087893b0326251435a86b30d1e4b9c07e809d01ba035c49a410f866e129c20f8467240e132416c8f551c6605a406d866681cf107c19b80cd014a1b7c0209223012a1aec03384a71276064c35a86b310821a3c9738bf701fa10dc04e80dd01ae2514233920709920b649c28f551bdd035e22e85d90a8217ec90891dc814b019c04a86bb126a033491180950d76019c19b8377014a1f6416c845708ce131406b8111031e039c35a86b11c2a38bc963875b080a113c25b8a750966175423585ff07c61e9c71586ed0ef214d41e440e781ae24ec1dd87d9270a038e0e98f9481af1f649c283771f1e3ff449d89450a82114438740a5a70a033491180950d76019c0428337094e038c0b4818f0d6a1acc35892e70eb602947148039013e02742b480d709920f1c7fe845708ce0f8c7fc8401021d035e10d806502d2129c2628191087e33547c7837301c23fe449e83d1079a1964391819503fa09341098fda814b0cdc06680672446038c0b4818f0d664b9c9bf9283012a1aec08a8301014a035c2628191082d035e1e38e2f07c61014715835b08ea0f84098813307b6000c07383f11a7a0272052c115066e033403384a72446038c0b4818f0d621d6c35992e725061ad495980950d7600e41dc809f013a0c5426483c708ce0f8c052839b03060f9c08d80d702610e6e2b481691f263e44202810e814b15a41dd83b902d2349407080a50c2e04c41e985e71552251218ac0cd00ce0cdc0c786b325ce00e404f83b90d721adc04a86bb094e13140c3843f19aa13041b9893b127a18dc324900107360e7c1ea857b2015045619b80cd00ce488c0718169031e1acc94183150229105e7168e15089624ea08ac11501c204c423583e307ce131485590ac822b045470a431580d60cdc06680672446038c0b4818f0d664a0c3589385012a1aec0428191078e0f8c80b83e714da04c4099839b01ae1c8c08e83151b8a2a021f3c3e7077638bc23a8e2a87cf403423a90048323129c2628185087e105c08d410f88ea0fc453f8cdb0969038e9c28fe280cf051c0a58151021e32549c28e6300ce0b647d383b91f45019e731810f192a4e1491180670296054425385d108ae119c2628ef502a21f64071811182de05ac7c940e38fb24e140a3814b07ce)) (q (ReplayFast.packedGroup 6 0x4984468831d0ad6356c92882990ac203e414682350c6a124c8e941919d5a143c74840979ab6003c08b80c103224adc2f480970b16074c7c7419185c2030405f832d0056079443988ab112a246c181837281473ccc0c8409981460262155ceb90a1e3a4a051c0c1017e356c1964099801e024c04680830122023c1d7811709721f344398925115635a444a8647060639747558e071da23adc72082050406081c06783ff06b605c407080a3055649d41ea928f013204c225cc4b91a0e1a5e2628dd08973003c06084b90b161a262b5859483a703042c5802b03ca074c7c944b9818215ac25c46478122023c7568ecf1cbd074e28781d2897313542f58529146e3daa248c83f0a7220aa1d7c08d01221d9c2b782f9048d0e9e06080bf0ece0cb218ec873018202fc046808f066a35a444a815b1a92211a158c093011e16ec11ec4a1091d04d644d890b11a6219c6ba884a801f003c08bc0192381003e11e8135001e20ec15881171f310b3e048808f1d220bb472a41178a16143c31b82a90182023400c80910056023c6d581df039239ec7488e551c063a940cb8221022e3a5c18e86fb0f0d045e31b82c70c9238e408b8ea08563030400c80910056023c486891b1116482c45281df039206ec9998e531cfa39ec90782ed03de23ba11ec135001e030405f823d12362484445920b0666229418480c1003200ac0ef81c91d2e07ac741423d826a003c41d850f0a66030405f802b1226245c444920b0666228c18481df1d2d051673f8e7a826b003c41d8135028a074e060858b018200ac0f280931d3a024408c8ea50a16246209ac135028b143c4074135901e00a405f80c10056079409a81211c7104d6060802b03ca18dc08b8ea1026a112c2628e9e826b22d429888ea822f023c72a817101263a741ad83ff005a0064227847509721d7c96383a107660e4474c4097818200ac0f280bf0052025c2f4891b024223dc287850b1c723a9422786471d41025e060802b03ca02fc19a809710e2246449488910a1e0c4c74b40979ad2030401581e50122162c04b81170232143c43789210626222a08cce910a9e3a9208bceab0a9e3b6204bc0c1005607940498ed11c8e3a740e982b110dd003e08b8119012e003c736883b018202fc19a813524160cca09ac093120a249447b844f1dde04ce1ea88d0822f003c7368093011e128424785bb0b8a14a47c88607122614fc45e40978a0e20ec049808d005a006404b81171bf6391c08c846b1ae604cc1c98e4282670d6c1ff83b307de40e41d141199cda3e5208bc00f1cda02fc0498029011e048426082cf0942330c28a4097801e024c048808f012e395c7578e3b1d6211d408c4097822e025a08cc0bf00520484049808f0be60b1c16785150b8a12443038904822f02fc014811a812f20ec725809704b6093c72785911c79025e0498e4706b6023c719840508ea02346fd8083022e025c1ed411782ea101403581450d12033471a40978126391c0468dfb005a006404b400f9cda20ec0358093011a020c01680190122023c7668e6f1ad23b547548697022e38cc6fd8e3b1c96391c23a840506b6003c1ed809787de0e44721400f84b211d4176872b0e52051493c928f0d1204d40998097001e1e1a08bce6f1ad23b54283808d0052024404781171c22399475882ed04b2046438992dd2506344c6928e8d028e053c35f8e2e8233024c777835b07fe00b400c83a307660e4477041178bd6141c049802d003202440478405089e045c7308eaf05da096408c83a706aa3b7410883928233023c0498e6101223abc0468e0d0e264b749418d131a4a3a240a38765075d045e283808d011e1de43899283022e08f46fe82ed01c204d208bc7790e2e1a948eb844f080a05dc048808f1cae038423a811702320c4c25c423d8a0e1de4963840502ee01ac041808f04b2044c96580cf1cb221a411e4ed58a0e024c0478ed11cba3aa472081131da93aa62f584c50c09044e0b880e1089e1de438b91d7022539be2f58607241639bc76d8ea9111214fc43b4ea9803200ac0e48091011e0c2475488a29db7006401581c90122023c48b889b1d5306ec7544e6f803200ac0e480911d5602347038e8304420aa40608029003207ac0fa8e971d6e0b24146806f1c82092473780ab05fa040c7124ecd92260064048802b011e22540e481bb1d063aa672982ed1cf939b67368670800b05cc0a580049cdb3b6c6d58925012602447548ec50b06153c76641198122023c72b8e3b1d621de408c813481a7023473680d31c0939b606780cd1cd93b6e2c180c100564a54293483b90763b6c4924f95817e1302767c2ed1d9d3e4606080bf24ad3b6e0498ee5122623447ca88bd06fe3b6a41dc08f1cbe023470580c1003202440158f91241607247438f9d048201bc1248e7305fa052c0dd883a9f3b4c4c0fa8eb89f23030401581dd1d3600647c84f998a66244a7cac02d003223441ca83d51ae624127c9ceed0a1a3a6a7c8c1eb03923a1a7c7c0911d5a024c7728eed0a9e24946df89189ea7184c2b0849f0d2935065c58d330eea16746a04f43a30a2e2a798c6210cd314f43344f2d8c3218d278bc96901f624ba77ac76d2022169c2794ee98aca136a751c5db25de413a731c4f31c9b169c1504def8e221d22096c12d192d37869b18f3c8d6f159c35b4c95a5ce) (q (ReplayFast.packedGroup 6 0x342a183c45b1831004600883a080cf019c1838e0503de380a183c1f103f23d6a033cf6f00ce384a155c181090649b20a2c02107260aac33e814503da0c1a0a2c1451ec90aae15581f103f240bc0558f5a85570aac0f78e390156380a155c2ab1c0a05444a04393995a3d0473c41a383460712196d30f012d0c7618e909903e239a218ec1f703d639aa010cf2b004238c40f68fd6860f3dbc055903a828b02ac81b40f581ea04f2010c02103de387204bc57b060e025c0a2430d861a4c72185c2df0c190c1e2bd81f503ee07ac74943058aca2fea167c5650d290ac617d810684bf007401983928493127424f8c42840f15848d8408389aa160c2f780830a4508162ec8da683a7103422d842a832703ec377419184be064a0b1c8c5106e125c41641138226127445f41139b0a20c2002c163011a023c00281d3116e044c0ad81911055074e24b88ae800b15040024191893a23146b987f482c700a400c81911ae6074c0a3810302c6200c3f783d51025058e049808d011e0c2c0b1906102a23cd20e9c08d011e1f4c0ad851501f215743f08293022e474a0c8c08d00520064047810902b61f4c00c802902120644046808f02b636340028d5d02c6202440986130a921a5434c91d30d0e1e8438f829323e6421c43e4191803200a4084808d011e056c6c688130fa6058c6ae856b0c26152434c91d30d0e1c7c2d4829323e60a9c0d8850506ee10b443e416381260234047830b1f49049e2548f2c822f233442941139ae600a400c8108814b0f542b08de308f1020e9c290f680df00b4014841c804307c40fc8fce800b001401691d0801f0be43b34005800a0304046802900320244015808f001e045c01081f10226020c6cf806f049207240598103014a049c6c6818f0fa5049e0f880210bda045c06081130106367c05980190052040c037802b0122023412481c9014a049c75d831d011e35cc24880a302560eec45b41279ace1f4a052c0c10056034c0ef40838042045c060828d03ee07e40328093011a020c00c80910056023c0e180a521b6438483390df1e9e434c0ef82c9058a0ffc1ad83bb0196141c81490dd074605c412c8662822707dc0fc80210bda045c0608019012200ac04786070fc2044c14681c3014a419c86982c505da4372089c2fd022504966cb8f9682333ce4829814f1f55044e3e980190052040c046808f01460eec3f440218042045c16f40a581820064015828d0386025a010c021017e030405280930052023c6d58da90c0e0ac409084c10b1607c488c9031222a41c4889911d0a16044a08bd20b1ab5025e0f881f903ee431a007c00f103e249400281f100ca030405f8021012602340418091011e22ac04b80a510e622546b4832d060643fc8398f5f224240cc88f8207040a032c01c817101c20ffc43540979156003c492800503f207c403280c10126023404180910056025c44a8117051a219410190fb227e44f47b3913b03be0eec1ff835b01960c1c18285072591045e00980c1011a0064048802b0c56045c037864c822f0bf46cf4097801e249400281f903e2004c04680910056225404b82fd022e0fc4120824702c615bc364411785fa023400c8091005618ac060806f20ad025e0608091051a219410190fb058a44e2007c895108e249400281f703f207c4060802b001e077c0ee85f3012e358c43280998ac6089c3c886d2812f22ac99986dd241e1d3c97e8705012e026460d8d2f060224ac430864f11ee24142568499082211ea04cc2ed0675025e9708d53125604ac4308904801f211c04b8099001e02340148091011e41b47ac90c5029e1afc7e6409981260234014808f219a3d8c83b814f0d7e3f5204bc08d0052023c7b090752196053c35f8fd2801f1524002800f011a023c04b8f5b1e4e0bb40958f5f120a0d146b988ab11c2127436f409786b60ffc2a78207040a0194041808f019600e404b907b0b2241ba04bc125024e49d2007c065012602340418091011e44547ae9071222643f40658039024a049c1ff835b040a081c93a4005818200ac0078097000a077c08b891b075e003c04b800503a6045c48d856b112a249401580c103be173c049808d0122023c0c882ab040607bc25b88d110ca11cc74e82cf07aa0fc46b181191d2e193448280990c92123208bc56b0bda045c30284b9011a00a400c802b011e056c28a874d021210e428246478a1e3bb20e9c005012e03040e9920b022e0a3428a84b9901e00640148103005603040ef84b90921145617e80b2863b222c29c887683a722540e982e904f200140e988ab01820c7448d802b03be023c28a9113210a07ac176891f26651456285850f0b22447225cc08d011e37fc7a480a2875f023404792f902b6211c051850f1ace063c0a48333829e3cea18ec005123600ac06081df011a0244047819125f235740ad884683a7001448d8925005603040ef80190122358c44a8865040647040c84005801e025c3f584d50a2a0014069c5910fd5001608b85f3018202fc04680290122023c2b590f724a2160c0d88d6f1ac6091c199862905fa026430386bf0582034c68791eb0009026606080bf0666023444a892b1156211c14983091a5e381c0a586e0800b36347128e211bf2387c70c80051c2d025e0078099012e363c2e780c1017e00840528ebb0bd617bc4398925112a) (ReplayFast.packedGroup 6 0x29d268ad0af1ede052c84148eb8bb223aa689c4a708890e1e2128049070d342e5288a5d14a620145a2420b8872041a0ccc19904ae082a0bbd3231df505c6685817102d605dc82d4d0b9a1605a40b990209a17404c8074d01893a03ec82440f582fe03d2279c4cd037613ca67ed37b0bf5338e8d191a91ced33869cc82da9997184466f4cc382de05e48124cb9893e126c5204cad893e26ca3b4d1790ed2446a242c15b1be62332155c0d101963d12086c485021a0aac21f4ca38b7a171c2924c8b83763f1c29991a4988718ac1fc471d8376177c19843c588b2479438e83c497ef0bf44a24bc98a6213341404bc78be212ec3274bc1895a46f2279c53309e52e7e1c085aa973b0c345bc4b6794d215845284b4f8a6e2922409c78910250906046824084d7077c13582650481209e018801f021509de4138276968f04ac93d933696832d0435a47198256126438c4b41a566044258ac0fb138912de18084b69623273407d89449617185c66c4ad9a34e34d2551c5c7035124ae07a91ef027924a61498921837622d248fc9c70abe272a48ccde51441245e5e48de51461244e5858bd8862f0c5c5fa490d945a03ec5c8425984ba096487e490b9bd6122219ec1490679083e2de85b50b8617245ce41ad8b8e16f42e185c9035a083a477c713091d115620884b108a923ae2ed85d5168108be0b4822e8ef705a43bd46e1807e1b82113c563044d045624b81148fb714f43ed44198b8a1062452c8a50ce1239e24e8b468fe305cc3f8489187fe4072434c4a710d116c62d8889087bf49fc1ef48e581962fda0aec28b02b923862238ca2852b17dc14a41d98ada0762469c4a316cd23360be9246918b185466547a581b21e9245fc2f9154522d62af92a08a27176428948af8aca36e220cc419265122ae2b38b10914b3c7c95642958baa0a520ecc2f903b1228e40792c489bb0a6c26e41a580b60692117c0cd045d226e081810700ba2352088c1710221062e10f818a8c7f05fc6904581868618d21d7c3b3075d05ee0bd863f0b0122462dc85c70b7e4a620f1c27103c520de266852f08b620da444c52f186502b62b680ac90fb16549a493850a4d21ce2c1888490e315b4145877903b121be2f58dbf1d763dac1398a36906f20dc8f1486b8bbe0c240d98f73240521a6233843e90cf0bec680857c90cb03e4954485389521322425c5cf1f61211e1818f6902922d3a41fd34f0ca120ee2b691da906f38fc27748318ba233f218bc317067920b629c81d5225d20ae07d8bc08457026c24f91af0455204e1378240901f203c22e92ce901f268c22d89a48213017421c91e1021120262f6821083530b5416b827103510bb687e82ed221d200e233860c8047133401147f58bb64d923f7c61705322d72278c6910c461b5437384f08fc3159c0de876d241e13c672684f08f9b4dec5fa47918f221dfa1fac3f502b51f068f884868ef307140e4856d27251d9620685d917611d7e0b5818c8e570a4c83c47298abe4b32392c52f0bae4bc238cd2150f861bc43a892af05e51c4e09e81430302122203fc07f23a108b64a080fb139101461168050816f11843a487250e221ad41d080b9016e0632382c405088e0e846f784608df71f0432746ef86060c4c5e346e1877e202c939800a8d1b036c34646df880234aa369c16100aa057a364c6870b3e13ba35fc5650ac2329a28ec2f90a3904fe076813e883b12f420e46638376198c15346a58c2e2c4a1bac37524a51a760dd829325e11a062b2855f18b1008e1c180228cfb322c2ec85d711ca3214473867d156a320a33ec5d90cd2157c64346639b3a13ca326c49d148918ae018801f020517be81a84d122f915f617d834a8af70bec09e43f7892e15841ea83f70229157620985d519aa110c22b83771e8515262b785028a470aec22487468a43116c2068383093610a228fccc524a114762b684508a37171c2dc82d287d303541f4448785f60d32165c50707590006000930f1bf207e478d40019e163c6c002930f1bf200040f882ca835306a40ef405180a24d621f4c25525950e8e1dd8d0a86d7121c92942cba50a3c1a0b3c46b24a503de28d851e818709a4064400b81a201da000c001261e37e2000cf1b000207c47834001a61e3c6c6fc80c703ee3c147868a3705920b1477f80011e05001e2538442800337e40688f0f02ce031c06180bf19c633840058f1d01ee07dc7828f0d033e28dc69f852105960b0415485070a363c4c2e583bb00023c640c08f011a361a046a2869d23ae3c4438c867306d601dc20d800707460ffc68f40f781ee37e2005cdf9001603de0fc8f0a801737e406883e91e02060478c84090aba3c3c0b380c7018602fc0328ce319c207dc7828f0d033e28dc0008d3f05520b2c1608f130a3a172c07b836b1e224ebc6a2800b0cd9148606385211a75000606881670776113c202800104c2094c78e85911e150fa62ae8df90a463c4c203854907d1148e6fc85230a93067c2a445238aba37e41f484030a450fa6070808702ce031c1f4455d9bf2096c12a8f091e1619142a4c1f71e09148e31c8f1487bb0d5c1ee436b86d6345228ac25b0af912e624392f4896f32e460d4491a4621c1c8ee43f18c260fc2241c5670aca2b62087c10f1b450cfe58a833e88f7254c07d892c883b129499843f18c2a185c5cf43af86aa)))) (q (q (ReplayFast.packedGroup 6 0x310c1f24b558526080c5aa419383260bcc5bbc5e904211a1615086e30e1a1a145d64b73899e159c37986f50e620d8438684f511560fbc2ac4b6f8ada20c25b6c323195d2d8e2e88bf096ab0f54208812b1d9211fa179c9af13520bcc3344b5386ee03e48fb4b45852642ea596c4a71bd5081e0958411040d2c8609591ac9597126424f8bfc957f125c51f4ab5943e12645b743a786460e9c3e34ab199324874553c4bf0c9d2956255843f088a10541c8805902c9293690e80dc949712fc19280c894872c248498a96942712fc290834c925703ec49a48b78b221942459ca4d08b6290a452c853097e03220d2c5d926c9005e00b81a48c7f005c31f4867802e219a128c01704a11f0600b87c09113005c67540c3802e030a42cc017164120de00b8be88507005c1414821802e2ad221bc017086d1eee00b87ba8fc7005c5aa47c7802e2a9a3aac017260d1ce600b92b08cb7005c891464d802e47ea2d9c01716c516b600b8b528b57005c42c452f802e284a290c01723e1032600b80c8806b005c01a44e9802e4682177c56705dd106e1c189a085df06f4680419385de1284177819309d217a42e686190976193c6e781e502fe04f420d892a83cb12ec0f28e0889d3064c1778017094a17a425d88610c9e4ac40bf841d03cb4b4c24641cb8e3e074a0c9c64d05de064c60681cb002e22cc30c84bb0942373c6e28c0f164e133414c8aa7050619442dd85ad182215c42c68e0923b6048c6b08abe83972fe42b28c13039632e46a587a1097612846e78c0f1f36115c6f541cb98262ee460888b30c3212ec2d98dcf0ba6009c6078b27157e0a641818f3d040613a20c9c01703260bbc30c84bb10c212846e78dc5154e0a0c32885bb0b5a161c2c8858d0912476c1f28033003e07940e5832c89d32f7c3d04427802e0bec25288610b663cb42c98aa723e9064e21384e709d2064c179c5650abe300a0c9c42709ce0bbc274864d0f0e1a1c3d8829323e61cf497e86cb0b560bcc2f8819285e7128425d8def0c9e15c41808b931bd20bca0c9c787032637cc5268521147d13a66178c190fc632d2273c49d093628fa213c64d05de186425d88611b9e139c2d980270ba6317c274849b180a2fec6018c010bb214bc21345d3802e17c4327832b256116ce00b8861097616cc2d6841d256113a627487870d0e1ec439e92fd0ba62edc5e285211775174e2d58203233a196c59645ab980630e42908c1c89d31e1c5658ac720ca2a32273cc2f17fe30b424d85610ba51396156848c89c71764206829909ce139427184e90b55139e2ec840d163e17ec3d0873b0fde139c8f146858ae22e4a32dcb250a422ca22e9c7870ba519363268b7116d22dac3c385650706126c6e8845719ba10345b6464d85de2dc45b48b6b09360e0c2b28b770976373c41b45f98602306a2e9cb451831142624a864c88f3292c80c8c38884f0a4c699842721750f8622d8b2885df0bbc5fe8b6917f22ffc601855f092a1e1c34391f31f8d0bbe17784791816303460883e117820f5424b868520fd11e600b82ef093611e41c185090ba622dc61285f9184618f4558867108ae15b41808ac30cb610a42d48d3c8cb71cfc36a865a8bf3174c6128383093614cc55445d3870615945b9450996de1ce45ba44799842103c23c8dcf095a46f461644799842103c24d8c2b185a134423c8bc120fd11e61ea85610f0e379a177c2ef17f22ff424a8bff180a300c2af8e050a7a37f21f0c41118110bbe3c382ef1842302c613856509361a1c39e8521182d0bbe52a8497104215941778c111166304c1ea84cf197e080c55f8de10ada229460742ef85de373c256840f0706159424b878707c20f542fc8479117a1d54452870d0ada360c56543e19872383c3e342ef881e1e1c1f085d3187230d426783d50aca125c65f8efd040e0bbc28491ba8d0b15c477e45d38aca1e1c2fc888887c3103c1c18565092e1e1c6f183d5099e0f845c58d21095a1dac36a85710c961d3c36585d3247e156417786849bc71e1c5d78c329a430f546904de18f0e3782410c49714aa1e1c6068c2f081e30b42b083d5040e46f42568dcf1856175c26888211b2129565b88b7716de2dac1c185651bc61f1a39cc3d5092e0e0c2078dd108ae114c39f87390e1a1d3c5c98a5508f138162ec8bfa8bf3133c1ea840f0706126c66e8aa9040e33a42fc88209bff116c5b64dfd8f0e37f458f4b73a1721f1a41bcb73106e2db26fec45b17f537ee1b484889bf3116c60f4df39652290c6338c089bdf12ec3254deb897613226f1cb6d08b62daa3c3c6170c262dd2021c0430442065c04e93810f0d2ec62cb85a1176136e614987249b4f0bec1a84da3895a214a6cfc4a71e59365e0138d769b1f1a0c6574cc9894633226c6c1e9205d361610884670b761ffa18ec31d213a39e40f490a69aeb0e4c0a880669adf057c69c815a9ad30bf41214d678ac24d92580c615160113962728cdc9ac715949b24d5d82de063205ec0d10179352621c92fe84db07cc74f420f84da083a6a2c5c5087934d62b892009a5f12ac2224d2b89b2067c27f4d258526483c9998b5d0362132c9434d21971604966788b928233049408c815102923c923f8c14b0fe1347e7bb8151216d02ae7bf90bd0156411a68dc09b00012ef6517812b17792a2e042808b1e6929d65458a7f0962) (ReplayFast.packedGroup 6 0x220432d8d0f260a49fc2c891d10fd50b5e00d838b05ae20da217c499093e315a115c5f705e601b42b58063094e08ac3df8611085e0ddc92487ad05ad10be2a08b4f085e33347a3442f8a6e300216bc8810b9e001427e85c50b7e16e4271422b8ad622042f990f724a213546d04137858601e2069c1bf10261412031c0630bee0bcc03687cd05e615ac1b481bf0bee17cc87b925109aa1ebc1b28ebb0fd604dc8e280d30f12091c3148d0f0582228c2348ec722d20eec3f740d385e643dc1b280d280c70bcc2b58a4505e615ac97687af09b2290c16b80630b2a162c063822b09f2488c04b422b85e61e34924406384f20bcc2fb806d25da1ebc2b584d9148610bc3df86110a560ddc1c78aab00a6018c2a0822b116614dc0fb81eb181e03ec70e442f8a820662031c611052a2c4c031842f248a103407d8a030ac629ca295c27905e617dc03692ed01421efc30892490362471411584690a5508ae2fb8e0f0a8222cc29b8ac71802158c115452b92c2066466d852b248a03ec51742d78ad6136452185b90b8e0b5c16d8a1d26852916019801f03861f72217c42f0f4217fc5fa859d1606474a295c5d50a5510be39d8695085e4912521c1df263e461a520c4d903be146a51fcc790ac230fa031cbf519b61e840319244945f27f42b48a3e8f5f15ac7dc87af09fd21c621885ca90cf498c123483d86020d1499f9280906f001428284ff071620da3f7c935134a0c344d147cd8a6e15044d5478d8f5a046a16bc2d70f1a0b523e4c26503991efe2a08c368f1b34ac11947778be20cac5534317862e274a3b0c49b13751c6624d8a588e0f15841ea90428ddf128431a41c78066007c0e346eb893e3102171c61705c51b5e17d84a502720562109c03304251b361f286c18826128c352c8ef01da123a0e7cbad0ae2073c940466b892e298a317c2f910e10f7e01e83de8bc3174427488588afb1afc630452986520322291c6310b290bce2fb854105e50c1e2a0853d060d142697c827a89cf3d4c5808a6287a30f4421f44e3802e110a259c9db08b6273a246c18701911136258902a883312645a3432189421064477431788b6271a186c49d1a850c16999870703650bc63088613194d0b8e3098ba685770c8406442b9945e127c5db420595962afc522419989ce32e45fc4179852247320a6c2e50af9038615c820501c20b8c0a68179033225ec4d4845705761d1c66a86dd22fd0aee4d383130f0e1c64258830516ad0ae6102814d148e1f6c50f419997ea1e843cf86f1126a06641898f690e8e04ac22686ee833306645b841cf860232ba0ccc1990a3a290a0cccab521ce2dd20bcc14d05c608140bc88b303320c1c0e78cb9093a2fe20e7c2990626176c0e782b90dd61f0c2918c088573352c2b28bf8839f073c9078c66839f1e8429e934483332dc45b5849d16d2159429e8dd482f3053417180e1040a0aec1868bf50f421bc417887610256048c14c879f0dd2176c18982b9039e331c94084091aae05e4256831703321284246848b0c72102c2dd85c50fde14a426684cf186506662ed87870a12302c352915b09c6157c0cc84b30d821b3218bd20f18ce3032186c20501c20b8c0a682bb17ea1e849078c6716d50aee5fa87a1148e287c18992810ae22eb4520878713fa139c8ad414d85c608140a640e1840a03844b2814d12ca176c0c9830d0576115c18b8457094e178422b84c9095a14f441e45e1894e291c26484ad021a1c6461084131fd10c5e253878716e2287c26484ad16d2480c2b2849f0cd50aee5fa87a10f3e1bc44bd87471ed22ef45fa87a10de23da43cf8747062e04ac4d3414d832630c452785db0f0e301c2b2849f0a7a4d92070c20501c2053415d8193061a18bc18392d708ae1e1c36b8bf90aca32e42f046d788ae1e1c22d849d060a1782183c307181918be22b87871482291c5178a3f09ce15942f0c695237e1ddc3e18279095a39dc264857107c318bc2ca42bb81c2064c6fc8c14829b03841f08b2681c308142f081930bb60c344d88bf50f7e4a043d0879f0f561024378873b0dd21c244bd82990ec20bc415d82b9010e038412b898f1da606cc49a89a30f9205340a481d28bc3064c5978b2b1612283459385d5093a2f04352457d85f612a46d3857d1f66340c0bf815982b20372226c31317ea1e8437887cd2126282c0d885e11585081610289650f1a1b5c226845705ca219a36bc5db06020c4c6578b7117d22dd2226cbf50f3e1ba42ed87870f7e25ec14c82bb135226b44d284cf089a44022f0c1fb02b90b8e0c98b2f16561f6c584420592ca25ec0c9830d040a1e34197898f028e26a418b82e31b7a02b44a789a5037a178422486d68f1b064c4d8420597be25945f88204862f0a648d18cc719c60c5c6ab87a10f561024378870905e24c5c0d9824f0f192fc625488a3198e12b423484c897bf25945b88b6b17be15945b44bdf9bfe2f7a5f4d0f5152d2f7e2ed87871626126c5b44205832630c460a82050aca301a102cc1f0f0e08146034bc59e9a234a5e0c56516491d1e18991a725fa1d1c2568f6902460f1a3c6c0d50f192d5e095849916ad2e7607d90ba96af1ec497e876090cf207c43388529633368c41e46ef9df23082284c5090dde2902459c8b314811bbe24e849918150c361868b19061a1bbc5ab430d973a0c0c1868b2e9777)) (q (ReplayFast.packedGroup 6 0x1e8c3b686c8925f12846f547f58b4a10b2387d2291d29139e2b084e68dd315b46b546c785222e72332c5611799187e310861e8cbf15845c0465b99a22e4c54a825b0d8d147e2b08a9884ff18cc318827e81eb03d42e544ef8c26133c27791d90cbd0b6620990e8808f011c16c81b5948226b2023c04705b225ac22e8964808f06d416c80e1008e17dc69b84238bb617f43d0920f23910d6632d8ace857b158c2b08950836b011c2ed82d901c217f43d087a3241e115c91085631b3603e466a81b508ba26d458089d0836b268458089a6808f011c16c85db01c217f43d080df1ea603964da845d1341037e49d845d1269011e07082d90a3e19942ed85fd0f561c243cf86e90f421bc490782fd028e0a448278d9b057a06c402380df0b9e15bc093870f12fe25f44c684230ac2375206fc613138e26e421185610fe9011e02385fd0f421df430984cf19a234cc0da8b5d01be0d6407288968ccb176c07085fd0f42483c22b85d11b3603e43ff85c1004d147e2fb82d915164c2a16cc2d912e60b644ce80e10bb617ec3cf86e90f42483c4c483030a3d0b9e0dd904e85b30b6407082e7129218043d0920f2546258a173c0e105b218043d082e7125e3d4c4b342e785b217dc17380e10cca28744b748478ac22cca332c4cf0abe06ec877451f8bb6413c33281e72465145e91492f902c90b66533884701c2145c2ed85fb0f3e1ba43d0920f209e06c4928851f1ea625f416c89ba8a3f250416c89308a2f176c2fd879f0f4e1c0c3d0920f0a3e145a4cacd711325145e4ca898f149e266c2d281d5073e145a533c5db01c217ec3d0920f198a17dc42380e105ce287492885db0bf61e7c37487a70e061e849078a672392256c26881d505b2145c54b839f1539299e07085db0bf61e8490791c9129928762e78dc9004d211e0708a6914ce28742ed85fb0f42483c6cd86f1127e211c4c24a1d81c22a345338aa70bb6184c8118a1d16252a9e2fb82e71b92371c0134a8d94ce03842ed85fb0f42483c1488a8b23ba2562545c5f705ce295e17e856d14ae20c4911827a94af12ac17e856d14ad29a64cc8a6781c2176c2fd87a10eda06ec8354a579062170413d92f90885242e24e890a949f184c4cd84d12145291e30c80ac8b7b2bf455242eb81960baa22ac5df08a906b62da81ac8317032c0c540f58b7a03d209dc03102751a760438a8a850f18a43128286809f18a4313804d009e05922f7c5730bdd14f629e869c85d70114175475d82ea1d723d2c03b0f49029624b80a4948b25fc22d8980948311744eb4a3d81c233645d89236946726f424f894281eb172407a8e08872b01741ca4a2f87020dfc4d94a1d938e126c4dc4a1388ba276a507ca3d093e2f52506c6132576116c64d489b913629f424b8a5a9137126424f8c588df712a435d80ed01b911e623c86fa839f335444d81ce88f3127c23c490b893624da30fc8050c3e127c38cc499187d092648582490e3119ae3358a690936296a335c49d093e311230fc61f100a19ac685489b81da226a433c291060d0e6e2ed85d716910cce17c856d10ce05720c7c18f07360ccc82a46eba2b2310424b8c768813102437549798c92284a375c6eb14c9242e1248a66920f103c590487da4464922438c56b0b9e47b21a4c2e5069120de41b8a6b0936297a41bc49d093e311a3f7ca33093a126c5184409893a126c52b417b881205ea3f5cae115be158c63e47cd8f9a2cc424f8a108f9b127424d8a0e8f7f285424f8b328f1b493c1fd40e181c21f322a0c4a10f190c864338242860f127407d8d7c85e72e3c03640e186420bcc26a865901c215bc0df91c50bee018c2a082e104f620c41838235044515063f78320833b17dc0ce43218bee0014179882100da1504070881324a206c487b837700c61e743df832108ae1fac10286c18d823352190c54105e6001441080e121ee49440d885f700da1e74409838b03861eb40cf8321040a336c5bc8a4f159a30ec61482030256354a3dfc5f700da1efa409c813157a158456448138ac615a460147eb8f0e337a3dfc787151a28346668b2481eb12ec07a864e8f33125c5aa46fb94f2125c52b4479893231520e7c4a708262eec2474139956204e425d86fa8333091435d40e181c2018c002882124a206c40e781990a822ee460a8b270f7e0a4423c8978833303840e79251036243dc00288210ad6018c0cc845f08b621f496b8b291a6a307a23cc1ef0dba1ba48f3419981c243dc1bb85f7000a208403685410f0e066423c923b0ac22fec3cc8c068b43168421441cf8fde073a3dfd04f164d17fe25088ee860f4d2448381dc839f4bb407041cb955e03ec0e586e481c303842a0819281c30c1c03188eb0fd615b4070854118622cac0e78bbf0bfe1eac38487be8fdf3ecc03193508fd7018c070854116562b140db908e81c3018c2fb853b01c11efe67185711fe64ae23d7c5cf09f221c21aec7d906ba0b6a3c6c5c50976242a32dc49b092e2b722c3c2fd1095015e02b805b02c914de26a8ebb06ca473a295c3290eee0322031c0630eee0ca400280c886530ca42c386a684570e2411544e9895247b20d4c5b90b8e16fc2e285cf035203ac08d80c703062902271c5d715fd0d061a08634845713541c585e080c70bcc031822b0ad6129c16b85f700da497c3e6856b094e0b5c00281bf09d2) (q (ReplayFast.packedGroup 6 0xd4145815d020a07342f8832305f615ac928831114864924943824515d6171c24282da839b04140acc5f700d904d625482fb02b104169288035051600d40828135015e038451a4135868a0d1c09a4105806a0a2c082924882333d3411e4105839a478491e8105006a0574144922303be04641a1851b250d04662b58377015e057407085cf06961bbc191814307e2201408c41cda3c248f40828377006a0d141a39223015e057407085cf0ad61bbc144814307e2077c40281190a52171c9434035a4a200d2086c6cd199100d62fb80350d8e00d408681918ade0be412585cf151a16fc3c48548821b0574086819106460d3a0c8c15d006a043410a829501c217ec0e687a1241e06420d4c501035209fa10acd730f99073610a85d509c504360ae810d06521ddc9878dd3012d04362b58035094e173c3ce930f0cee0d0408680e1052a17ec3d0920f039a064410acb23149e0af49b241cd8f3a1314469419183220a5459193652546289a0c8d2a30a3d043698780af006a04d431485cf094e1324086879d0d8213040638215044a06440e68d450a0107361368435039906460c8892c826b15ac4188451087601ea089d2e527320b4201ac2f70069018625486fb149900d62b5899b0a06136401a82f90db100d64cd850309b2085c08388b313f6266c0ae85030b8e136401a83290646077c2944035820e140c26b84d901c202bc9878061006a044c08b8d2d026927ee4cd850309b2085c26b85c5094227ec56488b3815e006c8e088b293f712844ff499b93360bde17d82f6933715ac91e899b1b66041491e9223042e22ce2fb84691165046608c8946900b17546e087a10e762012459c22508f63f8471681f31f91212e24f80de905726cc22d89b48f9b33d41a7831f01911b1e17d845e82bb057417b82fb008d1a1e17290ea88bf12ac17942f78ad6173c82b85bf250d057642580e124a2057459d82f70f9a2cc459e86131acd0bde17b884b101d0bde02382f703b21ef49288311051607842fb8a6285ef0384928884b02ba2cec2fd87a1241e0bdc500849f01c217ec3d092450f461a1a17bca61159d057617b845b08be057459442f7a4a20c440f080470bee0bdc14581d90f7a298a183c0fb060d0bde425815d0f9a4944070924d05ed0c1e6bf8df50bf50bde17b87a10bf616742eb8307142d0bde907873b105610a493589fa82bb212c02386c701c2176c2fd87a1241e319c39d831114c20bdc6c7815c8d8f17dc22f88b301c2176c3634a8f81f60d7a343c6871a9629fe3098b9094c70b947404a618bb63df48e4484b894e011c53082f90ade212c2df84fe94c302bc02380e10bee0b9451aca35249122de29084bf116d28d651a8f768d9b18ac3664951893e254252ecb7b23c62df2508c49f07f5280650091c9142116862d0869493371e2445f4805900a2b2c922845315a2158457842bd857a25723a3c5650ace2a3a2ded3450f3e175430885bd18be4d922dec479133610243a387be8a3f16f457e851e891712842454a03817e03046e991c1012d14a62f88ce11e6d137e015802d09bd0cae195852893ff0f9447749fd93c60f544df4589818a3a6c0f38eb885ef28044ff8a03155a27f214cc29905ed0de61bc8486864b0c942c4465b8cb629fc24b8a5c8cb7127c24c8c5a881f103c530841114c50dee1bd865a881f103c2068a6c8fa7043c3e94acba48a15a42b1845318b1155e13a855695930f9435243f987f23c842ff42d58be20b549cc864e958f028c1dd8e5092eb49b40bf81810c9d0c0e4c5830312e9201658f85fb09cf19ac40287a10f46139a55fc7770b59120e2418abe8aaf3afc2ab848a94cf299c4d44ac58bb2175c6464ac3840627d255fcc610ad22be255ec49b1e512aee98185228837268c20d89a8956b186c79746ef8c361bba558c265025d296604d8eb48233046472849618296010a15bc961056e42cc52c4aa79aea00820cac0a31ca20ed40ca8001154e052c7d04aa79f6a0ed47db483f8f8e20fa08cc11903d2063a54ecc5118d612c462d4a9995762c1254ac9d913c612c44fc4a8d894e476a545ce9b07623a62286ca8b0a1a143c8b74a8ba226142c88e46478c8e3a6c2858ea492030644480893b127a12c44a349778cfe34741a6426d84da3e2c74581ed21c509b6885826d219d25264ba8973129225dc2b18d2c8c8f14343234a818196034479f4a7da1923d7411090fc94d33a7c89383b522590496092906a94b30adc8484a518726000c0334a39a32646242a7914a946b000c85b41e589420792507c613099e2e7a3fdc3812526351a1e2c37d0789129630d84a510951c663fd845d0fd110be1028a1d0e3210bc5078a511a9a126452f4a0f989212645294719892e127c5408a6d1a9a29ea217c42f14b10ae650782b90e32127c51a8d4d1471294662e8bfd1a9a315a38ccbd517962edc6a68bce89cf139c38c8a5094cf11744e94a4f949e127c24b8a04949f27fc24c8ad0944f293c24f8497144d293e5bf8499144128762ec867d0932125c529499b9702127c51444e58eee128425d84e507ca079409ec031027921662f88dee891f104c16c8367091d0946688825110b1190631090350c820f2c98a433d97b20cf499b41398f3a079497185bb027125be59c849b1665258e9998b0c908f157c4234951892e29f2364c5fd0f42) (ReplayFast.packedGroup 6 0x2b9c0e58ade868b285459c81cb167d0bde5038a6514de116c53042e794522e345cb845b060d0b661c190c2859f1e843cf827f86ee2eca0d9c27f03650af624d82ce821b129c20986cd07f2043215cc5650cd109fe2fb828b03b23ecc657922905ca0b1404b424385ca369a115c3d50a9906ce01a822b0366120c33441b3845606cc01a806308c64d143d0876d18be090c0dd906b15a9090e0318463268a1e843b687db037613dc1bf8a96845700d44f681b3006a08ac03193450f42483c01a92a3130908ae115824315be018c9a287a10de2483c3d182fb0956317c42e8ad315422c0499b8aed01f21b5c0af81230bf21f02121cad309362bda115cad300c6317c11541b381c206ca10acd9d1b5906ce2fb81b303761a1a0d9c1b3006a2d342118af8836708542fb81b305ca090c6d341b3836600d423185bc84874c3c13d859316c506ce9a287a1241e00d40d9422b99ce281a10ac0350456118c9a287a1241e08542b48dd5239225ba115d3450f42483c0d9c1b312b108961c184f6842b472459941b38cd20b9c3a341a99bae06f423d415d85f62ad206fc2fd094902ee2e7861b1ae6104c46a84dd045500d6928815d03521ddc2f880350b9e17dc19492870176037a0d4c15902ba00d40d982150ad617c42e785f709ca367c0d4838b12ea0ba42958029011a040c3e942178652032210ac215039a0854072803501c24d143d0879f234e1eac38486f1241e06cc10a82171096375210bc4570ac2073c10b845d16ea2f0c2268c24842f09fc17b4215842a06cc2b5803502ba03842fb82170a0606a42df8830842f0a542fd87a70dda0ddc10b8c5318ca466c6034217842e2c8c5d18946842f15844fb4215842e16fc0d9856b006a05742fb8215106206a617481a8842f15ac281821583660e2401a80e1052a17ec3cf87450f4e1c0c10a8dd5042e129c14a85fb0f4e1c0c3d086f105b2048c112849f132228cc12182b90ae635343b7830916d10ae63d587090f421bc4907833d1705090e5ec8b7c844b0a54112824305720af42b98d4d0ede0c2450f42bd97b228aa15ccbd91449090e5ec8a2c844b0ae451d421583660e2407085fb0f561c243cf8745234e1e9c38187a10de2483c01a82250486264410a82bd068a15cc6a691d517f90d165c1844d18ad0af6214833d14a5085610a8c0284870ddc2fd87ab0e121e7c3a287a70dda1e84378920f0ac2090c13f82bd233626b215ec7ab0e121e84378920f150a0cf45d5427f94e60cf4214424385ee2fbc5e1920917c9089625385fb0f4e1c0c16c8123044a15844c8891316fa2e0c6a68b68844b26744898988842f085c21782150409085e2178950842b318c62c9209189d037e17480de83a7074c3d085fb0b2e48320e9c73b0b4106ce0ae85f7036608540e9815d0366089407082170579089630b8a7e842f138c11282170822139451f4217844a17642fe82170f41089661e856118e5085e30e8d2483a706cc0ae85f703a60856272861e83a705740d980e103a6116c10a82bd0c2e184c5cc421588b610a427282150dba1b9c3a787ab0bfa175c33e8c9314e2241c6264215842a15845578a52842b2abc53941d381c2085410b85d90bf61e8439d81d319b2185c309890c842f2c2c21d421584fe15bc07084510c021e843cf873b042a176420691e306ee140c2658bb4842b08542b0830714a508561838a7283670a5401a80e10bee08542fe87a10f3e1bc48d381b32576089430f8217147e138c1218485089a4b5a121c4e3147e0d2c63a8c810a8e139a112c457094212cc96b8345148906ce10a845b052a038401a85fd0f561c243cf91a70f42483c22b827f044a103c10b842904860d1431981b284872abc53b41b38ade03840d98279048607ec724442996fa15845cc440f88ae12845228345096508963f782f704490d16419902a85ef2f6c2b08bca842b09fc14a856f006a03842fb83450c3e0bdc2078a3f042a138c0958b66881f03842fb861f05ee17ec3d0873b08be11441bb8503099617ec3cf8307081e2ed21a2c4292491085610a834509c6244c99344e3972215845bd445188761d944868561123110a614a80e10bf61eac38487a1006a10a427187ef0cd620dc2288b7b1ea6288a271c377052a03842fd87ab0e121e8439d8035042a0d14271932708a309fc0d982790f122adc22844e39722158452e4429852a10a43f7866b0492126c41b849d0ae61d2c510442986ee17ec3d0873b0de2085421491e3068a102c2d4843b09c60464091931689cf10445da44e39bca29da242cc7118da30f43838c7288bf114c8f1830714d911460708e4888770c1c512434b972a31ec58d8a6a868b245c2b08a3b060e2f5a13fc5f7114615ac01a85cf0bee09fc30f831185fe1bba13fc0e1062205746ea8cd904fe184c27289f6862318849228311060e24da188c5610ad2257217bc60109ce09fa15ed3650bb2175c5388a8f18e109fe51e8cd90c2a184c6bc9236844b1a546ea8a0c842f329410b85d50bae20dc5438a8f18fd085e2fe84e726c9085658f8d2d0c264aec1838a8883230e7c06285891d0d037e2e285bf154500d60ae803501be1ddc19481058e32032206fc5f700da041414580de820b17dc03681050322037e01a922101ca15a406f849f01c237540e6ca13136104162fb88a3006b17dc08282fb08be))))) (q (q (q (ReplayFast.packedGroup 6 0x59c09841dd86ae0fbc36f91b3013d01a62b68d68807b02245744013803e00c401680330c32186c00991c103ba11cc03492f700f6153401e832f0d06326404584af066e23cc288922704364bac13a85ab152615dc95392f308021b6a0eec6250cfe4d340ee4529966e239a291c623226a4d920d5c1ab266d147e91384d50bd6473c51b827323a236fa217c49d085d146e2b188228a2b06c406b45098ac6080c39b9336886709f421944dd8f4206c46ca446380c6118a21ac0e11ba910ce0db8098867b1c2437386f906790b9e9998b7885a7453c8af91471eea42d43f89088851f0b7c2f682e8833b16e42e3819d0f8907be14782d31dd607bc74d42d383f207b4897428fa2ae3ae40f8910683e72b1c728818f03da34520edced703b607e40f8910483b73adc0f78e96835b01ac04583ff259505960b2816101da3b7a0cbc1b715bd03ce07080b38a0217cc00bc4e101620bf400b80b301ae0a2c02f8779015a48a41eb40b3816217dc1748a56802f02c417e856d002e12ac2e89153088502c62708c5f0cd1005e00b82fd05f617dc17484e1038a06ec8754017820214042e884e10bee02cc21a801705d202c428484dd03923d34280850721d603cc0d682d281e745e48b884032292205c0cb86b70a2902c62fb84e10a0202cc21a801705d2174408084ab1b92137405881c901e643ac8a881f31d9503ce08091c0802f03fc2e882e70b0a005a059c501095613842fb828f087a170405980d7015a0712059c4ab087a10542e081010ba20ba407981db01661d52147c0b30202140428d85f709c210cc17382e90a1203fc2e88251051e115c07c92130c010b9e17380d68a37174428080ff086613842fb8585002e0ba408085d1238209ec2c69056802f035c6ac801708360aec98245018486011a27dc0e11a6113962bb844f07d5079e4af8203131500469458711089e1014008858e818b139406284fb03ce16242258e3889f73a1c2258e36818b03140f981ed1f3d1396272844b2052363471e44f780ce0e4c6598020886f164421b44ed929e26c44b28f83131d139e553893489cb162486f44e383c637dc8fe44db894e173c079800709f6160416887d9021d1296068896089472a444af40f38b7603ca247c2a922c245247f587012115121688984052231120e0b58169207e1f64844423384664c7c8fe445fa582130222ec95f137e041c58880af1a362512228c5f31b9510fe988928c85ab257c561898a853706ec3fd402f805e0a6c16a443b8c2e184c4c440f38b8a1724079429984060a643f242d38d063414169442d8b8616d482b4423818e162a120c0910481103e90786f107f1005e20d8016850b16dc6aa427f881e0a1413f441b80663592207c81f10a6292c24343f9a66e219460d4317847e0e5a121c5f7062e0a2c1218104862f1384186c1c501ad0b9e5d681c482f3176c0bc80f4820b038408280f50362136c2af8ea31669041607080f503623ba207ac035020a26e4082803507f2103c03180f5081211e424f84e515060c349a240f5881e03d40318317034a0b9a07ac105006a185c30782f101ea4a7a173c063062e375408280351922323c30987b126ca1b2c2cc842281eb17c40318105006a03d417343f9806a035c0828998862f00d4082856113d10c363cf91a70f421bc45378a2917b21134815812315c629e2167c4b101490ae61c1842c820b0c5c18684a70572103c031843b138218642f880f507e20fe420d8a1d059e17f424c87a1020a1e7a21dc55f13790fe666c83f916a60d7a18bc30d0572103c03180d7268a1e843d5920f0de21c2421d8dd5268a1eac38487a10de2483c3cf85d5020a12644c8833d170a0c5c5bf410594b60414510443b8abe2f4452d833d17090c3621d82b9081e17dc1868a5f14b61394309855f1a150c36334855f188a0c34627443b8572103c0318f31268a1e8439d920f1baa157c6228a5b085f03ec15384ed196d10a633e8d32859f018c272867d113617f469984cf059d108e2cd85f109ca19f41ea906323790c5e366831681eb174407a441b8ba2289c07ac4130a8203d2207c0d7008d0fe636485990b2e357a1e8c90b195a24e21cdc9b9138e0df44d4438b945e106a1c4c0fb06bf0d7c2cb85a321750d2e29183a706990d2621f83d11cce10f21a2c4a3091d0cce04780c881a715bc069432585fa29520bdc26102f50c5e251855c85ef0a2c1994299837a2dca13fc81f114906ce2ee85ee827b04f41f2419d8f920b6a094c019140504960b280ed1931035e0d980e101ae207c09283230eee1f02092c1b301c2035c2fb8129103e0bec4bc81248253207c14c832705f60b943264125903e0bec41f4105899e09fc69940d781ae06cc5b6819d01af06cc17b80d703760ca44398323178e1ddc4428571024a1f843d08129116a167408285fa82532624149872513dd049618b88b5024a0a4c0944317954a36e457d42f781ae06ec2fb86868533194425f85210a460d2206bc0350366035c4428dc509ca21cc2b884ad05322b14194877712b206dc0828cfc85332e9c5c08ba5172e2e6c0e5c4d1014b104405240d783661d9c06b83250ce20c9c06440d7806a06cc1cd81cb130a0a4c4ac81b7254633f436e845725fa2cb414c80d703250a665378c8f167e320c095829883971024173834505ee072c18b8a608397) (ReplayFast.packedGroup 6 0x14c7ae80b7028e084a05bc4b92232445c85083e5008a3f441a9836706da444488984250762111c05b4053a142014c88c814b097241c20a5d0a100a644640228fd102a2445c0be818501961a3c0ff40cb8d6a082a029c3cb019601147e89117019a05bc0a8818d00a61ad488892c70295032e74a80cb043f445474a8f4d222e01147e8803b22220efc03b866d0e22052e470814a8263062c47287710cda1c4409891030b2244747a69115043e444c1b2922f0755087e1ad83a28263086c02f821f26b243f2088c3670cf2477a085c0410f1e105a04fc1312141015685091131b12362c02a809f1d2a131488c81111eba01346bb80270f79027e02a9113008a3f44068810b0cda19cc388869f013e051c0a88f5d042723b492f409f8426444488d83af223a1644288807d2206222409f809e82631314098421386ce0dac098cd5d2231042e06880451fa200ec889854900ed015688980451fa241c406d814902d2042c74a803b01a2015435a86b310824a0c03b813103ba36c202ad11302163a5406880451fa241c40b48054821741c402284c52232131c0858f5d009a35bc92f41ff808a3f440a480db222e07fc44b8e9500a64442105c889008a3f4435183a90416440c31d826705d9082e0228fd101b605a4351813108d6222403e911d0416477c889420b82d2021c035840707d101f61348275220604fc887405386ce014c03e41ff808a3f44068868d22224e141f1911308d60ee43bd417d82d201147e880db206205f474a80d10f4a1a3435191110262077623583e282fb01148188fd101b6488c88888970d164a2c18a814b8c72444a09fc0d5056504b606c844f1fea163a088d0a1010a101403580451fa205bc066815124d2063412686b511124acc0be9031089e0fca085c0451fa20104042840500d6036c0ba814f2142033411787b524d21acc10d824d250604c41d4846b03fe494c10990fc81df2384915889680bb01147e88185030240c4850907102921d7a02ac14903190116077911323a203bc889805d00aa01141b78cfb104d03c61de911a807f00fc00540ef80ba444402a9117008a0ec4078841f094e10f4077810b2062112c56087490e224a2c0088c97022244642959114821703c4253805d00aa10f4077841f22220d5488b83b10e0a164a078c055222e017488883b1008a286c7ae80f1222a0fbc08590310c5a3a5417588e50b1219b4223870b223222448508185027d042e0789115008a286c7ae805d2222015488b83b1089604b42ce40f1808a286c7ae839900aa445c07890310896042c24290a102961d6c838414b968208ba078c055222e017488883b1008a18b474a88e50cda1c44470911901e20ad2085c04500aa445c02e91110762112c3d9871723ae1a84088846520e203d4076881a813f05fc887405d80aa445c022938522261e247ae805d222a488c74a85a10b1101769c2911300aa445c9118e95077201549118e95008a1e247ae93852226017488b88e50cda19cc945869f0d42027c20f810b01d603b481890710896044204fc055222e011456084612062111c07591190faa027c838405580aa052c2ba911082974be474a820b1eba00e406584c521424464187911508020d5c1f7814b20e207741d0872683bb03b488a804507b611ac0a1414b82960772187c63900a9082e0228a1a80ab011402a820b2221015685084c5223205bc97c8e9501a21214889806b076a00fc03b866d0ce62104008869f20621bf4075935302360c6c3f38777221e4b2c18789b0808b362c6c480451eba01546cb418ba4463a52022c5b520e2055c850859b1d2a011488884a91b16062c88b843907b9062e04780cb028e4e1488983b911ca19bc33992e70d3e0634405816d2232443c31f852f21fa062c88145b5a142166c74a8045222208bc35a884111ca04242a291168b3701142bbd22322210f76677838c808b011406690a0808b011481892f9028e3a54850875f0d6a0e8642093af223501160229117028e03ac9cc91190e823a54850816f031a1ad4420857711c901161d09031008a0f7415ad071077e2394339869f013f08bc8504045874240c40a390a1013e444c1d8804507de44543a08e950dc212e488c4045808a0ad41eec7411d29027e850808f008a051c2cd809f0cea19ec385869f031a02e40b7816d2232443c362863f0b5644546d783dc87430e842259113008a051c2cd809f0b6a19ea1d0c045028e16dc38b867b0742027c889859b87de166a2dbc1470b6b1a7c3af90a087430d541d880450742325c05c8407222a447485087b50b22440c10f8cab21f90ad647280cb05691686223844b22324e6c818459da5f23a522cdc6392229166690b89d08b274e6488c4589877204b609688e48b0b16448814581a70a444a2bbc0eb1a92444401c80751b6218e48e887d9222a18ac838814703b904fe0a5846b027e41c22b4d07108d62334818455d82a249945ac45498776446a2a3c3c1223515161e1911a8a571f54838451182de11ce2629118887f34ac92a40e981d22aea1efc07b07be4a5c13d41fb8a8a487a034c6170c461be43c981b1237e282c13c81fb00d108ae914822a865f4cbc31a42a5854a3e1c37284f5062f1c7c3fa405789520bec0ec80570c5d07260068057062e10fc0e44317862e0712136c92b13450316062826c82cf)) (q (ReplayFast.packedGroup 6 0x2e26185cf160e15ac0c284bf258208d411c8659037e494407785c5033a09ac00541698ad6173c3dd84c3098a2c1c2608ce5046a4b020b3c14102ca15ac2e78167098613143cb860c82cf05042e7856b0ae2052c0b284e9051626fc4af898b13b225144fa879913c5059697a852f00f5052e97a8035029628648e283de829700d42b585cf029608d48e3414b8296011c2fb85cf09862c1c09f806d05fd052e01a9227029643dc02f81c3033e48ba0a5c289006a191407092f50ad6173c69f84c3019214bc3cb81850f520b4440b8972829312fc29041418ae21a2209fc4bf042d04ce2538493026307342d78ada825f23f4464888b092e1e4a090c43f044504460bb8e5b077211248c840ef81420eac07740fd87aa3f52078c5dd1ef503be1b8850281b749442b885ad006a27c449288d1120a072c47b40d59c4e37ea066c9bf1f1a2512065d161211642dc8a491510fe23dda061c50d0ed102f60d08d26817304bc558934c807f06ec01f40b785c23a0205ac49d060d02a630885df081a369204fc1610da6346204ec1870669024e91481648123033406790ae80ef036435a86b310821a3c95992e700ee03f45ac871b0ca62ab46bd91c880fb0384699407589aa13f49c2886e80a315c403a81b100a201f42688a0914f6080c3c891b680fb01f428d8a0480fb15841ea87910aa501d694384cb0a3624b202ec4d10a3501562e284f90885014e6dd8f6b10de017c48e4051a416147c928404d81c20692022c2790609010667f87750dce0a842d184f0807f06dc4ac403d897637bc13a864e8023001404982e1008e45c448281331249002e17089f1067e0dcc8b04009a142002c888800902de014c88a80451fa2004401f8f5c8023002c0209113002248a46d84011802201147e8800b22220124004816f00a6445402a81ad108201dc01e40419b12362c8e8801f1a32497c69c9056807f0fbc6594011802200f69878e948023002c8888547001601d401f80b5008a3f448888049001201dc339869f0022444c8e8836f013e001c0a3826c802301147e88049016a01dc3368053222a10041cc8579002240c401e91030b22143488d403f9d2a44440228fd1222e10941df8d13134500f6129824f04aa443c87e911d01221e52005c00b24463a5488d83bb0b01002e005818b001205bc0228fd1007602f2005c0451fa2051c0a887891eb90026029911500120ffc889800b270a4442005d11908e6014c88a800907fe444c201911d007a445c0228fd1007e3a5401d800b0ce61a7c337869b0cda1b0c05c842506ae0e141f783cf079a3d743bd808d20e206046ec80c9018643f403e9103028e343493190c8807f44642398053222a00241ff9113007a445c0228fd1270a4444212803f030a0eb48e8860b0062110488d8c1300c6048201fc0451fa2445c2128053222a40c406c80b6807b445c9c280f12221002623991170012151474a857708e6445c07880098012447401e910f02da44640299115011601147e8803f1d2a00ec068800b013a19cc12c869f00ba376201fc009223a00f48878473222e44640299115008a3f44020804d007e094c12c91031bb201440c090c920e2036c0a49223223644442758357112e0e1c35e8692809b11cc0359113222e01147e8938523a2444422084251161010606a8584807f4464004911d007a443c0b68053222a022c0228fd1267a1c8c33086b100823d74046804d007e051c0a480a920e2086c0c080c904d20504881403f82da014c88a808b0e461ac401f404182da01147e88151007f04fc2c24009807a443c0b68053222a022c0228fd104c20024888803f1eba010406680cb03160276032809c819700248888473222e4e1488983b722350276921800a807f002488891191b12362c122878905fa15b48e34009807a443c130816d08e6445c0299115011601147e88425007e3a5404e8009016f02dc9148f5c816f0fbc157409d80a644540458473222e00f4887816d04c200fc74a80451fa248a47ae80cd07de3254990403f80ca0efc0689243007d00f623991172232014c88a80451fa2061c1d290fd013a4444024842506ae02dc74a8065077e034401f866d0cde2104385869b070a0fbc7ae808d0b56447401e878102d205ac2b440b7808a3f442399117013a4444212911900a6445405b911d0caa16ac7ae808f07de0abc06d9070816f01147e8809d2222012488c8187074a43f42398053222a096c05b852f011e0234838815b021e3d743e583ef0f1502de87e8053222a153c2b880451fa2445c888842522360ef41f08445182102760c58473222e02741dc8580813b03440228fd1007644640c383a5001619bc97380b71eba054404e8a7d0262446a05bc66d0d8621040688065030e0e9487e830100a6023412285ab091a14bc10d911d1b5e0934881803d041a34340b4876280ab0334068870f1eb9014e029863900a9014e02280531eba052c02680ef016e044488840b782fa051c077836d016e41c4065911902ea01147e880db222e225c345819b02cd05f60298f5d0f7a052a077c0531eba052c026925f0196446488b9113088e12140228fd1016e41c406d814701de44440ee875c8297032c88c83cb1d2a087c06890a0819723b47a6911100a63d7492f8147214201147e89117016e41c406d88970d1e032c0c2817c816f) (q (ReplayFast.packedGroup 6 0x15ac2e780090a0a43dc27e85b90c0e18142df87cf0022165426391e90b8a0eb404d800b004a3bcc90584e906820ac41f380b91a0e019a012c56b0b9e002428290f709fa16e430386050b7e1f3c0088595098e47a426c83ad0136002c012821b004e08fc52192b7020e020c8ff80678b160934045806703de2a9c1c981db00d60ffc49a894102da49a429c809081070aa468382c7028900962b585050f5a009202dc97307aa25b2012c56b0b9e002428290f709fa16e430386050b7e1f3c008859509b2171c2b58a43256e070c00c8abf23fe108c6ee40118b7216fc2e28235068e1eb49608d23256e046c0ce4009801215ac713801109520bcc17d82fd01d20ba400782d522890046004800f0ad6389c00480111622228c0414011813615ac71380251cea3b140088009094e220416b91d124be3b9470689af07663b7400182e8804b0024008802500b5020e08384692001016e32d89af13ea26fc4f189f907820eec1e1856125361ccc39a845513b10096008856b1c4e00240418025135e0f041dd91630756459a012c00b004a0ba2008c00b00b6032c01280cb00b615ac71380c3017a002c8ca8009002206fc657868305ed004605780111f09032e174805a8187002400740bd81360f5c2b585cf09d20ba202dc56b1c4e00248b8800f93fa27d2004c09b001615ac2e7803501c20f5c007821b004e070402a82e91d9642dc8bb816f0012498c01c8feb020e040c41880ed046a08c406540399eee00e485b8d1f0f69002601a800f0ad6173c04d80e107ae009c02a82e91c4e002432282350b2220c43e788171c1e45d2004c0350b9e026c07083d7001e009c931856b00aa011c00481c1001616548ff90f70be6016c31984c90a6e11a421882cd01ed016e2b585cf1062091c107807880ab0be4657828b24c649f2004c00f037e173c04d80e107ae009c005856b0106290c71380091f6600966e282e4801318dc070856b008e0ba42f883291d9642dc8bb800922e225d40d7806502de0344200808b2116452423a825703a1003e01a81b101c2002c02a8083001e011c2f8864b07e215c455f8117025e175c01284a90992115c2fd87a1241e0592012c16326c9003e02a800b1b8a356c41f8633099211a402a80350b9e15ac04d80e107ae13a482f800b1b8a020c418800f0f8e0a0c32888b70b72009452884fc80ab00d4036805b017a030c5a8806d006a06c406d85f500a9036e07087f7026203842fd8f231291015601a809b01c20f5c005856b094e015426484fd03461eba061c0bd006a01b482f856b01c206c400584d521ee03041bb80c3094e220426488eb08ae04242fd87a10f4e483c37680db07920a9c3d682e5023a050c85b8f77021e2a04085904081b7038410288131baa0b9a061c56b09aa030487b9225006902f6228806d006a026c00580db00b602f401a806d20be03843d69227028602842349009120209b205ec035013603841eb806d0186016c2b580bd066e417c2e784a71062015406081c30f5a067c0a180ef0b2a0d0c3cb84db091d03be2b58035094e015407784fc80b7016c42240c380da026c07083d70016036c06182ff19dd030e31980c32671036e070845702661322061c56b0b9e1f3a060d2b509fd026e8e2887c80eb07ac701402d9eae3d940f48e12802329d454c809b1539002e01680110ad6002c26085b30b5a1652005c0c125ea061c03d802d195e01d400885910296002a060c5cf005a4bd40c3807b004e32bc25f8181037e01d4008856b0b2a108c26280d3238e498c26a81c1238a08c417482d31146048444085e080eb00b434b84c100ea061c6574075805a004497a856b0982061c03d8075084605a42ca40758ad6173c92890f70c7a17ac6d48075038214dc23382c100f100b60168ea901b615ac016869708be0622016c011018212fc2d6802d01b6030c97a813519120ba48b94135895a030c01680db0182020c4f88135027e13440a080a515e610cc5d0414195ae10cc5c3413f8182020c1d680c3005a036c4f88c39073e0ba48b7413597e62f9c5ee81cb17a5030606d845f00da00442b585cf0b2a16ac26180c081b704fc06d802d0022030c97a856b0b9e130c2ca84c10a5e0604262807b026a02bc3cb860d019a3de209fc0db09820604211925121ee017c09a80af018e1644911922708a228dc528838e81b7004425f81490b5a0d2a016c4c3006a00442b580db005a13040638181026a417c8e2813f0846052c2ca413f806a489c87b845100be28dc1c7922f01df1644528402d8ad602f404184bf029200b206dc011008e04fc2b585f70022173c22f859500da16ac060c2ff065d00b62d683a70192221413b4011817e1304008802d110a356a016c0bf098205040418019005600b498981c301dd00b60a080110ad6165405f802d0981004605f84c102820304015808303be00a400c84ad01b619240e18caf245a00420b2c2a12666169c43b887f0a26222a0a0c0bf0d2e1302061c0c3017e130434b80c3017e13040a0857102ca3bdc9894165818602fc2608141005b020c30c84ad0ad6173c8e38235006a00b48e8808d011e246c48288f7117a2fdc44a8411073e3ccc20c40ef818200ac0ef802d23a200648e08035123623dc0c888bc818715c40a0814b02ca059c0b4852f00164a142608083027e27c41d682e10185) (ReplayFast.packedGroup 6 0x562b580010276173c37782fb01be128425d88610ba604e2005c5cf0ad60004377800b05f6011c00a8861157e216200ac1590017000425085cf0ad61bbc01a800b09fa35442a080150b8a1eb471385fe802b15ac27e84d90b72171c2e290f705f208d45218047063216542ab82da8017001c07080350bee173c2b580010942186c083800b0436015411f922305d23fac85b8ecb08d2228c2418038801700d402f9225000f0004209800b0d9a001a005c0010016004626281ce80172f1400040098ac24a6a000c00b0ad6002400883e300024a1c06080150732009400c84a708ce1322012cda90bd6009475d929700f500662b580090002004491e8a430076173c1f180c1008600a400a83770136002c00c8051006e014c1dd8c33184630040f880fc80a738bc2278e14806f0e7c01b4051934a0eec7158e1d0a1e020a01dc5cf001200441f1856b00020304021923d23c2026c005803b00a200945218009002215ac00080c10016026c1f191e10b9e010c01d8051004a00a400a89a5077616644ea850f1d39014607c86270c5201ec92e875702be2c545364043a3c2046c021818300f500ee00a809b0016139400a8051073e0024008856b00020304012923d250e00ec1164051801200442b58001018248f4943826d007712a467681c2806f00844d589a7134626b44d084d10a16125c2b080a50aa6111c6604029802a0e642b58001018200441f183770012026c00585cf07ae009400c8d85071e0d4c0148037008600ec029802100a24652029c39f13de277c4dd83f707aa0146227904c807700ec4d24043a3c2047467c85ed026d00ee035859913aa275c3fc89b5232a4304778904d073a15840b7803b01a2036468b812d0366075c32e4037a3c20f5c1f190051fd6180c03c803705860472014c0110012026c1eb856b0002030401280191b0a478400a839907c6002c2648605095217b408e8029200a00de0718598805309b4116839f109900562b58001018200441f180090136002c00a83d7004a0eb400c91891b0a47840108599005218148c785ed023a0442014c01107c60054004856b0002030404d83d7004a0eb48c490bf00323ffc7758d85071e0344005919102de1004045916d0b9e180c03c829f05520b0c15f82c1209645ec89780d904ba2d6a012c56b0b9e36a431e85eb08ce14dc03c82c100a500562b5800101820024943801107c6173c00280151b5218f42f584670a6e0da402991e1252e0b0403d8250802b002400580191b0a005401284c9095200da012c0090ad60eb404d854b003200540088d8523c200941b480010b9e180c2e58029085a00da014c0010b9e15ac004809b075a152c00c8d8506d2005400891e1004a180c2e5923d01824a1c01482c1038608d40f740298ad6000406085cf0012026c1d6854b0032361400a801123c20094301829f071d009604d854b0ad60004060801107c6002400585cf0c1a33e48b390b11d8645ac08e80d1007605bc81e87cf1a723dc40a88cb30ebe01dc02d40198022002c0848ab8802b026c00483ad00223614714923d0ad6290c0f88fd2800300441f180090136002c2e785bf0b8e16e426b84d909aa13e48f485b100f2181c55591e100b2005400c811b0fb2492c08e80c7153e086468382c9084600940518029006e00047148fc51f463fb47ed82ab008500de1368539045900a651c936d00510096012802904da08b41cf8598805300047188fbd1f963ea47f884a51fb900962b580250a1e08b402880671c3500960c78025045a29241dd8e1c804b142c3238fd9077609b200cc015002200248f485cf0b7e171c2dc807900b200dc26b8aab09aa16c427c84d90136002c2b58019004a00a40288e2f1c2a113c041850f00c9020e6498c8507aa3132033c1eb00cb290c70e40518ad607dc0f88a431f7d00a671481f71f8900962b5800b0136002426c84d5002213e42d885b909ae47a455585cf0b7e171c03c803700b2005400c859900420094014839f13de277c1ea89ba8053382c7398e451d0e05440b587b5043608846938eac804b0eec0fb81f11486432a010c9a7135a0f544d040198b3205dc071801921f207a452191368033330c00c844f1f0242fc8798151036e1ed200cd02d03d2290c81b4015801216e4303801123d2173c2df85c700f201648f084d7155613542d884f909b20f8c04d800b0ad60d8c0108019200a465486091891f0a41346618014804301641b1811b0fb2492c08e8a9f0d3a341c164842303fa08b48018e2b1fde401c032817a803300640f881f71486433200cc3631cea3bbc7158ee51c1a391c0b78015889e1572008c0090136002c2b585cf0a0a43dc27e83ad0b7e16e426c91e90c0a181c3e784c70022165400a8d070682181c57a8d3b256e2afc0478019005202340e18d2902b6086c0414015804a15ac2e780090a0a43dc27e85b90c0e18142df87cf002216542b884c723d20dd42e384cb075a026c8ff84230b160824139805105b60d7408d80eb002a006c6b7925f004206544a38937127a0b3c49d402184da0082028c0090ad613f42dc8605098e16fc2e7805110764ada028c56b0a0a0f9c2e7800921ee13f42dc86070c0a16fc3e780110b2a108c08f858b04e608248ff802506ea13641d6809b0e9a4adc3d684e90af600540b884e703e613dc0288930804b)))) (q (q (ReplayFast.packedGroup 6 0x23e4b584e313b60c4c0324081a40e25ac0098d9b0dc61b544ea837709e600044e94013802624ec07c80fb1b0a270a03ed22325f21112009c63d00262752033c49b037615941c182a4803f078c1bc40138a0e019c165801f2382481c01981e10026269417d85cd00fa21c420d8b07012d01f600f91c109560adc000838c80cf141c4d28013014212a4008c2fb10e2145c67682b7071a4604008401385f6481c30d86270026494c28b85990a99012e5348a8b077e0ee4892403d8102019c02589e10c2a00f4070807d0bb2358c4de407d93ae019e2af880f007a115c0708aa906ee019c689404b8096001c25981b51056158401e8434809706d422b88d506ee001c0e685d500fa020201ec80f007a001c22b80e119aa03e404780910095026e99b80648123115c2ea829511d602ec4f6408f88ae00f446a837719aa03e4070808f1a8229044d2408f8bb2012e5a28064807b00f424b80e4807b0204070867d011e278403e85fd0f421db422b84930f3e00f43b6906b00960ddc267877d0c421ae43fe89b717660a5c1f6837a811f023c00086ea811f023c0488495092e3112048cc8708b631e2047c0e1011e108424a8428811f4b5424b89b28107127c4db40818002299a02cc4a70ffe344c26484150722060402c83f480ef188c3dc86e71c9901b6148879b1b350196010897d1312019403c898d00da01ac1bf8aa91716126c24f84970ed625fc4988983234e1b2c23384130c8201da03cc06b0bd201e4108897e80f300840008985000e260c03684950e522622036c02100da14e44c3406d80da23a403540778c7a261a036c06512fe14cc4c3898100d618f422b840d08762af44be406b800226144c4898b0abe19a2033c0f906bd0196000898480bf03842fe4009804200244aa805f12b60eb4298839f09c206ec0e290f280bf002401085eb042225744a9855f070206ec29f872b129500262e684e10012129c233805f004e0c942e0843d2302488c20d81bb08e1017e25384e108ce017a004c5cd0012009c25482fd09c20084517838d0a2e150a004c4e1004200241c68a2f0ada06ec29f8065261e150c8789165046a0a3c47d84c70c090196010853f03761384004838d145e041c878916522aa3fdc93191c505be3b8c15481ed01560b248944009804214fc0dd85cd0ada0be437787f7145e01940228943126e24f483587730e2a0022032ca2f0a7e06ec270891f0e5625fa022c0fb007306ec1538663062e1b92010c9ad00ca17340108045007215b40338193136215cc4d5863d00d616fc3e7406b804215c401c856d00ca019c0c989b10ae626ac5d6863d1b5217ac02285cd1b6e14943e7861b1a122d92033c0210ae201943f487bb136215cc4d590f7270a36fa01cc039129e008403284e10372064c4d88573135617ac035920b12ca0a440338f8880d713840c989b1129e06e44c7932b12f50116010857100ca173431886290c6601140008193136215cc4d585eb1b5216543cb828d04ca467c651807e808b00e44bd82f9131e18c4010857109c206ec0c989b1008a1652010c001032626a44d88021131e25ec38e89a4804325ec03285cd00d60be42b686ef000226a40dd829300421a12035c0011352133c4a7851b12f5019e108838a80cb26bc03380650f0e064c4d489b10abe13ea032c065135e03843f4878700da20844d585d726ca15844d04067800226bc79889a880cb24d44d780e10fd2019c4d88193104226ac2eb80650bf9019e49a80e1268a01963d08f5313410186000805f869216ec108405b8652182202ac03f2665014e30d81fa80a3126c15c40498ba22a32021c4950bc500f62af84ee8077186c0098338807300044d440378002064a018c063268900a62b08d80804b06f426785630526080c9998d531f121b8c36e804906c21c3497e88ab044e15542ac8a0b019e053c1f78261080605cc96c4019836203d2003c8610976001c6838af5019205fc0f24007800e24bc25d846911a63d346644007800e006425d84a10b76122431583e4800f4be425d84a1003216ec2f485f10912382420e8157050a0f940128001000d00962dd841d10c216b2003c00709761944040826704e215b40e380b6803300f425d864f03ca05fc19940078002109c08684a1084e001a00acb2d10a612fc6bb806080230664697400b846a1652003c4bb03ca001c0bf8d0708d224ba003c13d055900068d58001094215ac00c8489097600042b580192356128400a8007006223ba003c001094215ac00c91ab0912474400884bd1536005430d85cf098a00a404d80070b6617fc35281cf0b2a034c8f0823f056e139a003c001235612842b5801909120044262809b153612f401491d1002a002c0578007004a0adc1c7805f19ca1172012c56b00321224256802509d900a62b5843f250a1652012ca9b0a421a942734007802a001a008c56b0002006401284a10b9e186c41d8015091217fc00d87ad00221f72012c2a9000212842b58019153600542e786ef004a086c0df8029075a290c7138489047a17fc35284bd0632006c2d98d3923820512014c001094200542b5861b21ee343c08c8e27053a1c4a012c56b002a00042e78310802b15ac00084a1002a009403685ed0c0a084426280d4804b173c2b5801500021bbc17d80df00da1e7400c92e3098a0c2a00cc41306d1) (ReplayFast.packedGroup 6 0x14744fa89bf0ac2278c876800f08220fec58e91ac806315841c18cd7247d00b600b899f05f612a40af812313ea27ac4df895f053201aa015c1b100561dd4373801e805700044f589f5036223044df802986fe26ba012cd6d13b1007e9998064802f26fc01289f5000227ac2af8017003e278c30a849707aa1a4434c86ff0e4200a481389cc8053278c52389d9152a0452012c9f5003e278c4a289bf13b2081c0324017803e003c87689bf13ea257c2b1806503ce005c3c98d9113d606c492889f0802f005c4af81bd13ea133c40a806503ce0094995804b0a1227e42b883010d4e0c0a00fc01f000e27e200fc06b137e007c2b089f4803f0c24149849112be00a424d801f0ba22732014c3090c22188c034833d1289007e2b6849f17ee1bba00bc0750052232c03c87a10e5a005c01688dc802f1cb43b680750052232c2b2802b01c2007c19b80470116021445c8bc906fe203450885f3002e210a014c07500560384668877f0f46018200fc02b00520004070801f00a639c4436401f8056038402f8029003e090c02c8031010e249a02fc0010056007c044824310da176c014805e811306ec029408790e6021a029c02b005200c40318001003e014c48a40879e7a203203ec06300c1014e439803d1b9a2032014c01f0f42000401486d1010a0224029851d00fa216c62f81b7045101f63be86d1010a0224668807c80a71bc404680530de21cb40168cb110f100b604580850aca333a014c7a10ea21df40168087011223e448788c7235a1694014402d8efa1bc4668802c811b32c4443407d9156217a029ccb110f500b6658888e803f00ac02380011142014c414802b010e022c453802d19a2213c3bf8783012602b43d18721113a00c4446801e80f300ac0708061807a180202cd06b19e23342029c02b028e03d40d880870112354c43a402b80a600ac3eb405380020232015c0530056018402c8079106a125441740798932127446c405980b201842498467099212b4029802b00f2209424c888280f30164043808b196232ec37b80f90e4221a420584811001018602c8053010e022c03084a708ce132425680790eb211f4400407980fa1be4658807880c3021c04580610d521d3c97e809100a632c4441406180561f4403087f28123223423f841111ad01f640e807d00a62424043808b011202443c18721013a000404b8499118a33a42b088c6812f014c045808911f233a424f88c2812301640298091013a000404b409d810e022c47f8ca911e1025e043808b011233442ad88f9101a22342f5809c8123014c02c802b010e022c04280890eb21c843578001012233442ad88f9101a12642f581530422375a048c05311fe243c24c86990aca232a029c0070122014c44c40918056014c04880071091024602c809119e603e465d4091800e014c043808511c614a4658405380a6021c0448091111e229c17a86f323e600047e3890e8123024403e808b011232c4000888719d2127c43c409180fa022c04486f50dee1c343568cd10ab6203404880590bd6021c04288e7012e027610888da812f021c044856f012d01f6015808701160224412884300fa15b437a870d19a2156c41c880d012f3dac0d88d5280fb00ac02980870112209417a8828805701f404b86cf0d960004015409780fa025c4318053115202140008db51221025e03e8893119e01f447a807d19621bcc39e809711be2ab445d409780fa32c437b8721012e240c30d814717ee2dba04bc07d010e022c47a841108fe125c467407d895201f4676809384024c4430d84d30d064cba048c001110d01f604280890fae1f7c65886f506c222ac03ac001100d014e02c800308ce01d404b82fb0952024c029885500fa4ba40d3849b10a1014e04580890122186c10084770a9a3b04029409780b2025c03a800308ae1f5c17c87ed0b9a126c0d386ef0fa214b4400409780b2000c23387f280eb000c2338075012e000446d4097810e02240de8d5310f501d6001845700ea086c23387d105f612a4049807d25d2069c24d87ec811b2044016880680fb0224100932d08ed01d624e80610d5647cc39e80fb19ed0186043808511cd01664918001122233443c286f91962224a016c0850112334465e88aa805724446688922803f227c00388ac802b0c7c15d4013a726092a008c02b011a137c14385ca8007000c00884a700c1000e00884a70b9a0bec42980130202000c06e809f1aee0574093921b195d000e00880130202000c13f80148007000417d85cd0c1a004425388530302004c07f921f1b0e0d340aa810100fa481c260809d11aa09c43bc800280270bec00884a71a2621a40af81990b82161c02c40118026481c2e6802d05f6207c25488530a2e0284008815f0302032431e80010512007c1d681c901890046010802d0952481c00980a105f6145c75e91d1012e0042016c63d075a004c903802d049208b401089bb12e22724148837d08b235f2016c013240e00841e88075073e14e491e802d03c220b203ad30f056e0082016c967078a25a2001c31d000600b403a8e0103e23d2a03ac1f700e9028e0f58eb281433d5426440978aa20fac225854a81231734013408f8b5a47f2040c21520a1004e31e801280db06ec0db8ad2809706ac0324013875a481c4b589d50bca0754009806d011e2694040930f0095)) (q (ReplayFast.packedGroup 6 0x1e60358ab480eb01ac1a0402780d6009a037c06b23b501660358b0680ab01ac11f405380d618d2016c1bb032d00ae023830d0056038401682f900a603e42bf8059014e369c24383011632115c68c883c80a7038401693450f42483c1219389161e1454753402d8056090c029806b194e12a417c856d0dde009c657801100aa4bd41158c608057090c02982f101c203d40d88ea316961efc4238522802300444cb89b70056000c22b802d0042119c4b689c513a20a442f3849b081a27845078074805b00ac9058997002300ac0088075005a255c0de827d060a019201ac65700c900b610d802b000200244ee401193ca004403a402b8002277401a802b005a003c2eb85350bfa1e843b68bc900f227940038a470d6e2b4201ac079005627940078007148e00b401a853b01e61adc5774035806a01e401589e5001e001c523800101062f845a18aed193a01f433887a10f560c0490786f10e120cec10e8b9a806b003c041806e8057020c0078047001e00ac23180748057021c015808700f201fc17e800f00fa1e84378920f01064ccc0d8803517c212a4034408780f201fc17e808b010e003c03e87a10abe1bc490780791a96124c03480888117021c007807d0f421db45bf8dc3004101fe007800100fe2bb2043c001193e021c007807901e601f43d0876d18b232845e48020810f0004007807d0f42184464f808718b102264cb808381060224266800f0486018c02989e50baa035c34086668113003c041824300fa1e843b6806300a62794308807901ae06c48358ca118b203cc043c2bd18f101fe03e87a10eda018c27081bb20d601fa041c001001e014c4f2807905f612a404180e1268a1e846578b9b0602103a041c30d001d01e603a8079001e24f400889e5010e25b40448567037a020c665408980f20024007408780f2003c4048079001e00444f28611127a27141778008810b0e04010407981ea06c403c810500c63ba44db4079800201e403e87a1241e03d40d89333005501fe5788463193d006600c938c80f304145a180e102f101d600089dc80e71afc630906b18d101be154804680d74c3c03a80730b9e17441c6802100de01aa03ac5cd0ba211a2039c5cd0ba201cc2348cd280e717342e888a280df0f0c1df8dde80d7376c1e08df080d30c241fc40678006173430c856d05f21f3a030c2e30d29012e3328bea800f012c02f807d0f42001c194877700020bf437480c8800f019c031876d0002001c01e8c5f00c21a540e9929f070649ba030d2bf22b20184835406780c60004003876d0c6e1fac03386950c2a167c63b802d050230fa033c6eb0fc20d62025c05f00fa1e8400385f70c3e00f41f88695006f03d40d8807d0f42483c0319333054e012c01b40618dd6126c24a81bd15a1017e02380538002014a02cc23701ad015617d812501b9014e18682f90dd21f1c6574051908e2d2a01dc27b269600ea025c5611219007630985611bd9004e190826f003a497c0094049837a0092021c05500d500de5bd80b5144100ce03e87a100c61a546ea861513c900c629185970b464bc2014c3830376159403385a70b5213d471f8050804b159c2784011805200940089313086d00a631b802d006614c40148025002206ec01887750dce4ccc5af8011037618dc01680330a6200a427081c521ca0eb4879839f04fa2b92019c0290066009400884e117c62bbc0de81c504fa4392019c6370a7e00b2014c5e900661812012c0110c6e00b427081c5037600a429f8025017e0c9c21b834f069a0b74318930f0f6e12d48724031a0d6328442b8af0804b00a40088025074e356c04740298c6e00a46d440118d2e13845bb8d071b5600c416f8777057e0b1419485e90c321734008807f0b06149a008c5e90b9a03246ac806f002100c631b802993ca000c16e802d037600a40188033898a373a018c681253a00c41bf8c5680531dd437380288063230494e8ca0804b0b741918024805f119c001402d806e2792015c001173500a68278962804b17a4327802f0466044a00bc211051e200a007c001004a00b400b80cd001e26fc4a2849f13ea27ac25184cf005222ba00bc02d001e278c01289450056005c4cf80310ada0124039806502560f646a787bd24a600cc45f4031806200044f54031939a00944df894513ea06ec16c402d800227ac0dd800113d600944a289bf13ea0b6408689cc804b00044df89eb005200c401680f913d6005c4cf89bf13ea20640128413083a010c09180650532257c3f184b7090d010e012803108260d1424584c51b31009601680f913ea005c4cf84a905f626fc2b090ed001e00940b0809507f61ccc8f9809a804b00b44f58017133e00ac4fa812302aa00943a9873111820764251402593c626fc01289f4806300b407c89eb002e267c25489bf13ea27341c18031012a0374091804b13c6010c8fc923e809727ac4df89cd0706126c01680f913ea133c00389f900ca0a4c05489d8806300b475e839513d626fc4e6838301f200ac018813b251206ec7a84031937e126c4fa856113c6003c3c68042805b27d44f584cf002e267c25482fb137e1aec0af8095024600b402589cd09360e0c02989e3001e00c2029c065000e27e44df89cd093627d42b089d9081a177c5da872f07f9012e00b899f05f612a40af81230d7602544df802913b2) (q (ReplayFast.packedGroup 6 0x6c010c30900c9006e00580f104fa256200bc001003e006c005801700ba00ea00fc011003e00dc01085dd001606ec19880648043007c0088013188e00845ca401f8026007c4e081bb0a66126c020401f801617740dd853300ca007c19886e3005e1b5401140418aca010201cc49b081a019c0244019803206f403b4031807a2482010c5651915002e00085730a0e18442b88043261e0f5c4f481bb075a275c01890f30016124c02689bc801700040e2856d0016014a006c005004209f40068001036e0a9c37186d5007224fc01e80851b5900e60db82a70dc60d8424e8a59007226e2010c00d006e008424e8055007300f401c4055800200b2006c05b00be06dc9b685630c260f44278400380060032003c055000d00260048006808f000c4ca403f80061fba01dc00317d500de00189928067000c518402f80062642016c0031331008600189328037000c55940198006253200bc00316c1005600384571f5d00460018017000d00161e88007000200144e389cf001200f40234003802200040018015005a00ec0364015800607140178015020e006402f8033261e386a00cc1c5005e0054083801b1f95000e0038037038a00bc00a810705ba000c01f922304be00647e58f171bae020423d4019800e008401b802f002a041c16e805f003207e433f8fc0807f00bc00a81071f86017c8784021805e00540838e1b00be3a3a001c007002a00dc16e800308ae039c016886700e10056003803705f612a428b801500360b740178001071a071401f802b1f8643c47428ebd00c200840f891d112ee432a016c02f005900de02b80368073021401c403780b200bc00d8107006d016617d8351261e09ec254805880c300bc93b40198146006202fc03d00b700046eb40579b52001a027c63d000d01362b28075175d012e56c86dc805700ac1cd40379fd600dc7f283ab1fce00849118e22806f00dc1d68fe6809300ec66e401b8022006c01780011bae00f40d481c51bae0e3401590f0803712a407c82fb02be005435d8d77162e006c024805924ba01ea024c4a901f21aec00a83e705f6057c40f848702fe0324138832c805f00bc00340478c220122010c3bb0041010e29c8020807b14fc010403787660082019c3c1004100c61cf8020805713841c540199c3607c47df4013800a001a008c56d05f2005414580131759003e02d8010800f001c007400d98c22e0456986571799001e000800700660034070803d009e32442ec85fb0f422a0c6538f5318c10036019800d009e038400c8ba6801b00ac0198007009e0bc407a80370362003420d803107ca104c2ff4037807a03849a287a1009e010c2048037009900c607093450f421db4027847900c600c2021c04f14de013c7a98c4a8067013c023807d0f46010c008803300be2c045c0403380ae013c0038047008601bc17e807d0f421bc490784a9006615f4034804a8067013c003801100fa1e7c8d387a10de21e8c0308b0100662f3403c8c6080df013c008807d0f561c243cf91a70f42483c039806f089a3db45734073994e2be45d4843317d9010e30d80270086011a037c04f25462aca023c0070bee0534023406381c2013c039938d00bf197c5d340078002001c0318a4700be010e03e87a1241e17dc02140638002017c194877701ea35640644057802a0c32027c501037601bc02b806301c2013c0588b7d148e176407a803d0362364c5c2405780c6015c5c4406380ae01fc0318c530bb214f203fc10501ea137403e40638162291c02740578c6e022407093450f42483c3b6804f0162157c5c5906b06ee06c407a82fd0ada01fc01380b30022170401083d308da03e499b8b82809f140402b806300fa1e843b6804f036241ac622806f80c63ba202bc06300fa1e843b6804f036241ac04180070162015c03782fd0952021a037c06300fa1e843b681b100ae41ac39d920f00de296a027c0b101ea020c2fb802705d209ec02791c081132e143ed8c6880b70bf402d408780fa1e84378920f170a2f440348c688107035c05882f90ada01f43d0876d00c613840d8906b010631142b2807f0065020e0d8806300fa1e8477a83830eda41ac4de407997b240ac09184ad08de0f1c008407586fe0082037c42f093a0e2202bc565044900ce00380331e621baa01dc37d0041005600084a905f6145c02b806f002a0b7403a823b007623ea03ac2fb09520054017806b0a2e01d425783d703ea11c203ac4a90105005625482fb0a2e015c037881f05ca0a2c00a848680df12a46d3827b047601ba033c4590041016e2b6807880ab000400280211382126c02a856513b614fc14d405593da001600287770bd23744262907f0b2200046e787391ab204a2002c5e91ba2131400292b7103e0a0a002cdab1ba2131483f85e90c9e131c00286190b1a23ec03a82fe800b374402d91c50002119c02d84c70c320154033838d0009019e17e8396800b086c00284670012375a002c467020e016c2628089004200147188ff7076a3ffa002c4c50bd2193c0028067010d022683f83ad270a474428c8ee70835016e6e8805b098a164483f40538ada014a02dc0892396000c02d82410bd2130c327832b05bd016e02d8089848217a403384c50c9e021e19592b680b7090426484bf0192000c2f4805a80d701ac0e4408380d620ea03fc06b0ddd) (ReplayFast.packedGroup 4 0x800b0026001c002800318be0bc401c89d2800b00140168027261e005c2a1400780160214004804f08ae0014003800f08a61cfc36a87430dce00f40dd8e62800f0054003803500ca0a4c018895c800f001c005c0130016006c00e803d12520062005c0150016007c0108029002209f404c800c8043001400a82fd001e12a4013930f005e00ac1eb800d08e212c40fa886a801700f4010892900c9002600580230026002c01989f30376184401e800900161d8401240338016279a008c011032d00be008806a805b00441c6402b802231ba014c01115bd008e00889c8804300444e5401f802231f200ec0111901006e00889c6803300445ca400d80222e32002c0050022003400440058022375c2048005001626e44f3804f13d2115c00e4017802200aa00ac011071a00b401b80850026005401f8017006600f40224017802200b401b8047005100560088037010a00bc00a8027261e150a00ac011006e126c2b2808516460062005c01f00aa00440008013002a005c00f801b1bae2a0c0058a290612012c99b401b804e010c98783d6802b00540098001003e27b200ac011028e001407d849d003e184400d920f0e76098c63382a30b5210ac00a800100a1006e00585dd0f8600843214017803e005c009800113d9005e0008017003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35912 : (runProg 6 (evenMask 217) (s35912,get4 s35912 0) p35912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4019 u12 12) u76 76),Z7159,(R u1 Z4 1)⟩,⟨Z1027,Z4927,Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R (R Z5658 u100 100) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4390 u93 93),Z7349,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1199 20),Z5035,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2321,(R Z5785 u117 117),Z2321,Z2321⟩,⟨Z3384,(R Z6796 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z484,(R Z4636 u117 117),Z7572,Z484⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z6100,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R Z7801 u116 116),(R u71 Z746 71)⟩,⟨Z1726,(R (R Z5536 u93 93) u102 102),Z1726,Z1726⟩,⟨(R Z2850 u56 56),(R Z6396 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3806,(R Z7020 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4056,(R Z7193 u80 80),(R u65 Z24 65)⟩,⟨Z1082,(R (R Z4968 u93 93) u102 102),Z1082,Z1082⟩,⟨Z2147,(R Z5681 u100 100),Z2147,Z2147⟩,⟨(R u62 Z3191 62),Z6737,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z270,Z4447,(R (R Z7413 u28 28) u80 80),Z270⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5229 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5828 u117 117),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨(R Z545 u107 107),Z4708,Z7599,(R Z545 u107 107)⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨Z2658,Z6180,Z2658,Z2658⟩,⟨Z3658,Z6911,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4838 u12 12) u76 76) u100 100) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5564 u93 93),Z1787,Z1787⟩,⟨(R u57 Z2943 57),Z6460,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3859,Z7060,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4105 u117 117),(R (R Z7255 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z1123,(R Z4992 u100 100),Z1123,Z1123⟩,⟨Z2186,(R Z5711 u102 102),Z2186,Z2186⟩,⟨(R Z3232 u64 64),Z6755,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4518 u102 102) u107 107),(R (R Z7477 u80 80) u116 116),(R u71 Z325 71)⟩,⟨Z1369,(R (R Z5249 u100 100) u107 107),Z1369,Z1369⟩,⟨(R (R Z2453 u103 103) u107 107),Z5988,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3505,(R Z6840 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4746 u12 12) u76 76),Z7639,(R Z649 u93 93)⟩,⟨Z1633,(R Z5480 u107 107),Z1633,Z1633⟩,⟨(R u20 Z2686 20),Z6244,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3713,(R Z6937 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z909,(R (R (R Z4858 u12 12) u76 76) u102 102),Z909,Z909⟩,⟨Z1834,(R Z5593 u100 100),Z1834,Z1834⟩,⟨(R u121 Z2959 121),(R Z6544 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3881,Z7084,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z87,(R Z4240 u117 117),(R Z7301 u80 80),Z87⟩,⟨(R u7 Z1149 7),(R Z5012 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5742 u102 102),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3326,Z6773,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4584,Z7516,(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5273 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,Z6030,Z2560,Z2560⟩,⟨Z3566,Z6860,Z3566,Z3566⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4783 u12 12) u76 76),(R (R Z7739 u28 28) u116 116),(R Z702 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5515 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2780 62),(R Z6316 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,Z6964,Z3754,Z3754⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u57 Z3031 57),Z6632,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7124,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4028 u12 12) u76 76),(R Z7168 u116 116),(R u1 Z9 1)⟩,⟨Z1044,Z4932,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3120 u128 128),Z6723,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4400 u93 93),(R Z7358 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5053 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2342,(R Z5794 u107 107),Z2342,Z2342⟩,⟨Z3390,Z6800,Z3390,Z3390⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4647,Z7582,(R (R Z490 u76 76) u90 90)⟩,⟨Z1557,(R (R Z5419 u93 93) u100 100),Z1557,Z1557⟩,⟨Z2618,Z6116,Z2618,Z2618⟩,⟨Z3619,Z6889,Z3619,Z3619⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z7821 u116 116),(R Z754 u80 80)⟩,⟨Z1746,(R (R Z5541 u93 93) u102 102),Z1746,Z1746⟩,⟨Z2869,(R Z6410 u28 28),Z2869,Z2869⟩,⟨Z3821,Z7037,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4071,Z7204,(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R Z4973 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2157 u58 58),(R Z5686 u100 100),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3199 126),Z6741,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4463,(R (R Z7424 u28 28) u80 80),(R Z294 u72 72)⟩,⟨Z1341,(R Z5235 u100 100),Z1341,Z1341⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5868,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3451,(R Z6819 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z606,(R Z4720 u117 117),(R Z7610 u116 116),Z606⟩,⟨Z1597,(R (R Z5445 u100 100) u107 107),Z1597,Z1597⟩,⟨(R Z2663 u116 116),(R Z6196 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3666,Z6920,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5576 u93 93),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2947 57),Z6484,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3863,(R Z7066 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,Z7275,(R u1 Z44 1)⟩,⟨Z1127,(R Z4997 u100 100),Z1127,Z1127⟩,⟨Z2196,(R (R Z5717 u102 102) u107 107),Z2196,Z2196⟩,⟨Z3257,Z6760,Z3257,Z3257⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4536 u102 102),(R Z7491 u28 28),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1375,(R (R Z5254 u100 100) u117 117),Z1375,Z1375⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6000,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3522,(R Z6845 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z653,(R (R Z4769 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),Z653⟩,⟨(R Z1654 u128 128),Z5494,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2729,Z6260,Z2729,Z2729⟩,⟨Z3725,(R Z6942 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4863 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u40 40),(R Z5598 u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2963 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7091,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4328 u102 102),Z7313,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5017 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5749 u102 102) u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3339,(R Z6779 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z405 1),(R Z4598 u107 107),(R Z7525 u28 28),(R u1 Z405 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5283 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2572,(R Z6044 u80 80),Z2572,Z2572⟩,⟨Z3572,Z6866,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4803 u12 12) u76 76),(R Z7750 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),(R (R Z6344 u80 80) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3769,Z6978,Z3769,Z3769⟩⟩,⟨⟨(R u20 Z973 20),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5631,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z3045 121),Z6652,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7133 u28 28),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4035 u12 12) u76 76) u117 117),Z7175,(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),Z4956,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),(R (R Z5668 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6728,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4408 u93 93) u117 117),Z7385,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5216,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2347,(R Z5806 u107 107),Z2347,Z2347⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩,⟨⟨(R Z514 u12 12),Z4687,(R Z7589 u28 28),(R Z514 u12 12)⟩,⟨Z1563,(R Z5426 u93 93),Z1563,Z1563⟩,⟨Z2632,(R Z6132 u28 28),Z2632,Z2632⟩,⟨Z3642,Z6893,Z3642,Z3642⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z4827 u12 12) u76 76) u102 102),(R Z7830 u116 116),(R (R Z783 u12 12) u48 48)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5547 u93 93) u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6422,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3830,Z7047,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨Z1107,(R Z4980 u102 102),Z1107,Z1107⟩,⟨Z2164,(R Z5697 u100 100),Z2164,Z2164⟩,⟨(R u126 Z3208 126),(R Z6746 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4473 u100 100),(R (R Z7446 u28 28) u80 80),(R u7 Z302 7)⟩,⟨Z1358,Z5239,Z1358,Z1358⟩,⟨Z2413,Z5960,Z2413,Z2413⟩,⟨Z3469,Z6826,Z3469,Z3469⟩⟩,⟨⟨Z621,(R (R (R Z4737 u12 12) u76 76) u93 93),(R Z7621 u116 116),Z621⟩,⟨(R Z1602 u93 93),(R Z5454 u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2669,Z6206,Z2669,Z2669⟩,⟨Z3672,Z6924,Z3672,Z3672⟩⟩,⟨⟨Z864,(R (R (R Z4848 u12 12) u76 76) u100 100),Z864,Z864⟩,⟨Z1820,(R (R Z5582 u93 93) u117 117),Z1820,Z1820⟩,⟨(R u121 Z2951 121),Z6500,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3873,(R (R Z7072 u28 28) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4211 u102 102),(R Z7290 u116 116),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5002 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,(R (R Z5723 u102 102) u107 107),Z2208,Z2208⟩,⟨(R Z3261 u128 128),(R Z6764 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4548 u102 102),(R Z7499 u116 116),(R u7 Z339 7)⟩,⟨Z1388,(R Z5260 u102 102),Z1388,Z1388⟩,⟨(R u57 Z2518 57),Z6008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z6850,Z3528,Z3528⟩⟩,⟨⟨Z663,(R (R (R Z4773 u12 12) u76 76) u102 102),(R (R Z7695 u28 28) u116 116),Z663⟩,⟨(R (R Z1658 u80 80) u128 128),Z5502,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2738,Z6284,Z2738,Z2738⟩,⟨Z3735,Z6951,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1876,(R (R Z5604 u102 102) u117 117),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6580,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7097 u28 28),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4356 u117 117),(R Z7322 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5024 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2304,(R Z5756 u107 107),Z2304,Z2304⟩,⟨Z3353,(R Z6785 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4607 u107 107) u117 117),(R Z7544 u116 116),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5288 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2582 u58 58),Z6060,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3591,(R Z6872 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4808 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6360,Z2825,Z2825⟩,⟨Z3780,(R Z6994 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z4896 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1933,Z5645,Z1933,Z1933⟩,⟨(R u121 Z3057 121),(R Z6694 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7143 u116 116),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4044 u12 12) u76 76),Z7182,(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4962 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),(R (R Z5674 u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z265,(R Z4419 u93 93),(R Z7398 u80 80),Z265⟩,⟨(R u57 Z1248 57),(R (R Z5224 u93 93) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6810,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R Z4696 u117 117),(R Z7594 u28 28),(R Z540 u76 76)⟩,⟨Z1574,(R Z5431 u100 100),Z1574,Z1574⟩,⟨Z2651,Z6160,Z2651,Z2651⟩,⟨Z3651,Z6898,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4832 u12 12) u76 76),(R Z7849 u116 116),(R u1 Z823 1)⟩,⟨Z1765,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6444 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3840,Z7055,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4099,Z7241,(R u1 Z36 1)⟩,⟨Z1116,Z4986,Z1116,Z1116⟩,⟨Z2177,(R (R Z5703 u100 100) u117 117),Z2177,Z2177⟩,⟨Z3228,Z6751,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4499 u100 100) u117 117),(R Z7455 u80 80),(R u7 Z315 7)⟩,⟨(R Z1363 u28 28),Z5245,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,(R Z5972 u80 80),Z2427,Z2427⟩,⟨Z3473,Z6832,Z3473,Z3473⟩⟩,⟨⟨Z629,(R (R Z4741 u12 12) u76 76),(R Z7633 u28 28),Z629⟩,⟨Z1614,Z5467,Z1614,Z1614⟩,⟨(R u20 Z2676 20),(R Z6228 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3707,(R Z6932 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z877 20),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,(R Z5588 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2955 121),(R Z6528 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3877,(R Z7076 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R (R Z7297 u28 28) u80 80),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5007 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R (R Z5728 u102 102) u117 117),Z2244,Z2244⟩,⟨Z3321,Z6768,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z389 1),Z4559,Z7508,(R u1 Z389 1)⟩,⟨Z1392,(R Z5267 u102 102),Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z6022 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6855,Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R Z4778 u12 12) u76 76),(R Z7721 u116 116),Z696⟩,⟨(R u1 Z1668 1),(R (R Z5510 u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2744,(R Z6300 u80 80),Z2744,Z2744⟩,⟨Z3741,Z6959,Z3741,Z3741⟩⟩,⟨⟨Z943,(R (R (R Z4874 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨Z1888,Z5615,Z1888,Z1888⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7106,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4379 u93 93) u102 102),Z7328,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1182,Z5030,Z1182,Z1182⟩,⟨Z2316,(R Z5764 u117 117),Z2316,Z2316⟩,⟨Z3375,(R (R Z6791 u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z440,Z4627,(R Z7564 u116 116),Z440⟩,⟨(R u126 Z1541 126),Z5302,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z6076,Z2596,Z2596⟩,⟨Z3596,Z6880,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R (R Z7768 u28 28) u116 116),(R u7 Z723 7)⟩,⟨Z1717,(R (R Z5531 u93 93) u100 100),Z1717,Z1717⟩,⟨Z2840,Z6374,Z2840,Z2840⟩,⟨Z3789,(R Z7000 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z4903 u12 12) u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1948 u40 40),(R (R Z5653 u100 100) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3079,Z6713,Z3079,Z3079⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),Z7152,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4020 u12 12) u76 76),Z7160,(R u1 Z5 1)⟩,⟨Z1032,(R Z4928 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,Z6718,Z3107,Z3107⟩⟩,⟨⟨Z194,(R Z4391 u93 93),(R Z7351 u116 116),Z194⟩,⟨(R Z1206 u56 56),Z5046,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2325,(R Z5790 u107 107),Z2325,Z2325⟩,⟨Z3385,Z6797,Z3385,Z3385⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4643,(R Z7578 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,(R Z5309 u117 117),Z1554,Z1554⟩,⟨Z2611,Z6104,Z2611,Z2611⟩,⟨Z3613,(R Z6886 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4818 u12 12) u76 76) u93 93),Z7812,(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5537 u93 93) u102 102),Z1729,Z1729⟩,⟨(R u120 Z2856 120),Z6400,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3808,Z7024,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4064,(R Z7196 u80 80),(R u65 Z25 65)⟩,⟨Z1083,(R Z4969 u93 93),Z1083,Z1083⟩,⟨Z2149,(R Z5682 u100 100),Z2149,Z2149⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6738 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z271,Z4448,(R Z7416 u80 80),Z271⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z5831,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z6816 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z599,(R Z4715 u117 117),(R Z7603 u116 116),Z599⟩,⟨Z1586,Z5442,Z1586,Z1586⟩,⟨(R Z2660 u116 116),Z6184,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3661,(R Z6915 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5565 u93 93),Z1788,Z1788⟩,⟨(R u57 Z2944 57),Z6464,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3860,Z7061,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4107 u117 117),Z7258,(R u1 Z41 1)⟩,⟨Z1124,(R (R Z4993 u100 100) u107 107),Z1124,Z1124⟩,⟨Z2187,(R Z5712 u102 102),Z2187,Z2187⟩,⟨(R Z3233 u64 64),Z6756,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4523 u102 102),(R (R Z7484 u80 80) u116 116),(R u71 Z327 71)⟩,⟨Z1370,(R Z5250 u100 100),Z1370,Z1370⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z5992 u28 28),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3517,(R Z6841 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7643 u28 28),(R Z650 u93 93)⟩,⟨Z1634,Z5482,Z1634,Z1634⟩,⟨Z2722,Z6248,Z2722,Z2722⟩,⟨Z3715,(R Z6938 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4859 u12 12) u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,(R (R Z5594 u100 100) u117 117),Z1838,Z1838⟩,⟨(R u121 Z2960 121),(R Z6548 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3882,Z7087,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,Z4247,(R Z7303 u80 80),Z88⟩,⟨(R u71 Z1158 71),Z5013,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5743 u102 102) u117 117),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3328,Z6775,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z401 1),Z4587,Z7518,(R u1 Z401 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5275,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2561,Z6032,Z2561,Z2561⟩,⟨Z3568,(R Z6861 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z703,(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z7742 u28 28),Z703⟩,⟨(R u1 Z1678 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2781 62),(R Z6324 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z6965,Z3756,Z3756⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4881 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5627,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u57 Z3032 57),Z6644,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7126 u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4030 u12 12) u76 76),Z7169,(R u1 Z12 1)⟩,⟨Z1046,(R Z4952 u93 93),Z1046,Z1046⟩,⟨Z2083,(R Z5664 u100 100),Z2083,Z2083⟩,⟨(R Z3121 u116 116),Z6724,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4404 u93 93),(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),Z5056,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2344,(R Z5795 u107 107),Z2344,Z2344⟩,⟨Z3412,Z6802,Z3412,Z3412⟩⟩,⟨⟨(R Z491 u90 90),Z4648,Z7584,(R Z491 u90 90)⟩,⟨Z1558,(R (R Z5420 u93 93) u102 102),Z1558,Z1558⟩,⟨Z2619,Z6120,Z2619,Z2619⟩,⟨Z3620,Z6890,Z3620,Z3620⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4824 u12 12) u76 76) u93 93),Z7822,(R Z779 u12 12)⟩,⟨Z1758,(R Z5543 u93 93),Z1758,Z1758⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6412 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3823,(R Z7038 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4076 u100 100),Z7209,(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R Z4974 u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2159 u58 58),(R Z5693 u100 100),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3204 126),Z6742,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4464,(R Z7428 u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1352,(R Z5236 u102 102),Z1352,Z1352⟩,⟨(R u126 Z2393 126),(R Z5871 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6820,Z3454,Z3454⟩⟩,⟨⟨Z609,Z4732,Z7612,Z609⟩,⟨Z1598,(R Z5448 u100 100),Z1598,Z1598⟩,⟨(R Z2664 u116 116),Z6200,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3668,Z6921,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5577 u93 93) u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6488 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3864,(R Z7068 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R Z7276 u116 116),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z4998 u100 100) u117 117),Z1128,Z1128⟩,⟨Z2198,(R (R Z5719 u102 102) u107 107),Z2198,Z2198⟩,⟨(R Z3258 u128 128),Z6761,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4539 u102 102) u117 117),Z7494,(R u7 Z335 7)⟩,⟨Z1376,(R Z5256 u100 100),Z1376,Z1376⟩,⟨Z2507,Z6002,Z2507,Z2507⟩,⟨Z3524,(R (R Z6846 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z654,(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z7671 u116 116),Z654⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5495 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2731,Z6264,Z2731,Z2731⟩,⟨Z3727,Z6946,Z3727,Z3727⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R Z5599 u102 102) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2964 121),(R Z6568 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3898,(R Z7093 u116 116),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4340,Z7314,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z5020,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z5752 u102 102),Z2295,Z2295⟩,⟨Z3341,(R Z6780 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z4600 u107 107),(R (R Z7529 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1459,(R Z5284 u107 107),Z1459,Z1459⟩,⟨Z2576,Z6048,Z2576,Z2576⟩,⟨Z3574,(R Z6867 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z7751 u28 28),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6348 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3775,Z6986,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4892 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5639 u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4006 u12 12) u76 76) u102 102),(R (R Z7135 u28 28) u116 116),(R (R (R Z4006 u12 12) u76 76) u102 102),(R (R (R Z4006 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4036 u12 12) u76 76) u117 117),Z7177,(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),Z4958,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5670 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6729 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4415 u93 93),(R Z7386 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5221,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2348,(R (R Z5807 u107 107) u117 117),Z2348,Z2348⟩,⟨Z3420,Z6807,Z3420,Z3420⟩⟩,⟨⟨(R Z515 u12 12),Z4688,(R Z7590 u28 28),(R Z515 u12 12)⟩,⟨Z1566,(R (R Z5427 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2634,Z6136,Z2634,Z2634⟩,⟨Z3644,Z6894,Z3644,Z3644⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4828 u12 12) u76 76),(R Z7832 u116 116),(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1762 u100 100),(R Z5549 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6424,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3833,Z7050,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),Z7218,(R u65 Z33 65)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨Z2166,(R (R Z5698 u100 100) u117 117),Z2166,Z2166⟩,⟨(R u126 Z3209 126),Z6748,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4476 u100 100),(R (R Z7447 u28 28) u80 80),(R u7 Z304 7)⟩,⟨Z1359,Z5241,Z1359,Z1359⟩,⟨(R Z2423 u48 48),Z5962,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3470,(R Z6827 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z623,(R (R Z4738 u12 12) u76 76),Z7622,Z623⟩,⟨(R Z1603 u93 93),(R Z5458 u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u20 Z2670 20),Z6208,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3674,Z6925,Z3674,Z3674⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z4849 u12 12) u76 76) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1821,(R (R Z5583 u93 93) u117 117),Z1821,Z1821⟩,⟨(R u121 Z2952 121),Z6508,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3874,(R Z7073 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4212 u102 102),(R Z7293 u80 80),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z5003 u102 102) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,(R (R Z5724 u102 102) u107 107),Z2209,Z2209⟩,⟨Z3318,Z6765,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4552 u102 102),Z7501,(R u7 Z340 7)⟩,⟨Z1389,(R Z5262 u102 102),Z1389,Z1389⟩,⟨Z2530,Z6014,Z2530,Z2530⟩,⟨Z3530,Z6852,Z3530,Z3530⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4774 u12 12) u76 76),(R Z7703 u116 116),(R Z677 u30 30)⟩,⟨Z1659,(R Z5505 u117 117),Z1659,Z1659⟩,⟨Z2740,(R Z6288 u116 116),Z2740,Z2740⟩,⟨Z3737,Z6953,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1877,(R Z5606 u102 102),Z1877,Z1877⟩,⟨Z3018,Z6588,Z3018,Z3018⟩,⟨(R (R Z3976 u12 12) u76 76),Z7100,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4364,Z7323,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5025 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2308,(R (R Z5757 u107 107) u117 117),Z2308,Z2308⟩,⟨Z3355,(R Z6786 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R Z7550 u116 116),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z5290,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2584 u58 58),(R Z6064 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z6873,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z7758 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5527 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2836,(R Z6364 u28 28),Z2836,Z2836⟩,⟨Z3782,(R Z6995 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4897 u12 12) u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1934,(R Z5648 u117 117),Z1934,Z1934⟩,⟨(R u121 Z3059 121),(R Z6704 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4011 u12 12) u76 76),Z7145,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u12 12) u76 76),Z7184,(R u65 Z21 65)⟩,⟨Z1076,Z4965,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R (R Z5675 u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6734,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z267,(R Z4420 u93 93),(R Z7405 u80 80),Z267⟩,⟨(R u121 Z1276 121),(R Z5225 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2365 62),(R (R Z5813 u107 107) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,Z6811,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4704,(R (R Z7595 u28 28) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1577,Z5435,Z1577,Z1577⟩,⟨Z2652,Z6168,Z2652,Z2652⟩,⟨Z3652,(R Z6899 u116 116),Z3652,Z3652⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4833 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1770,(R Z5560 u93 93),Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3841,Z7056,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R Z7246 u116 116),(R u1 Z37 1)⟩,⟨Z1118,(R Z4987 u117 117),Z1118,Z1118⟩,⟨Z2180,(R (R Z5704 u100 100) u117 117),Z2180,Z2180⟩,⟨Z3229,Z6752,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z316 7),(R Z4507 u100 100),(R Z7462 u80 80),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),Z5246,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2430 112),Z5976,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,Z6833,Z3500,Z3500⟩⟩,⟨⟨Z632,(R (R (R Z4742 u12 12) u76 76) u107 107),Z7634,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5468,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2680,Z6232,Z2680,Z2680⟩,⟨Z3708,(R Z6933 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R (R Z4854 u12 12) u76 76) u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1828,(R (R Z5589 u100 100) u107 107),Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z6532,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3878,(R Z7078 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4231,(R Z7298 u80 80),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z5008 u102 102) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z5730 u102 102),Z2245,Z2245⟩,⟨Z3322,(R Z6769 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),Z4567,(R Z7512 u28 28),(R u1 Z392 1)⟩,⟨Z1393,(R Z5268 u107 107),Z1393,Z1393⟩,⟨(R u121 Z2547 121),(R Z6023 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z6856,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4779 u12 12) u76 76),(R Z7728 u116 116),(R Z699 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2745,(R Z6304 u80 80),Z2745,Z2745⟩,⟨Z3750,Z6960,Z3750,Z3750⟩⟩,⟨⟨Z958,(R (R (R Z4875 u12 12) u76 76) u107 107),Z958,Z958⟩,⟨Z1893,(R (R Z5621 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z6614,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7111,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4383 u93 93),Z7331,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u20 Z1187 20),Z5031,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2318,Z5767,Z2318,Z2318⟩,⟨Z3376,Z6793,Z3376,Z3376⟩⟩,⟨⟨(R u26 Z459 26),Z4630,Z7567,(R u26 Z459 26)⟩,⟨(R u126 Z1542 126),(R Z5303 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,Z6080,Z2605,Z2605⟩,⟨Z3608,(R Z6881 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R Z7780 u116 116),(R u7 Z725 7)⟩,⟨Z1718,(R (R Z5532 u93 93) u102 102),Z1718,Z1718⟩,⟨(R Z2846 u56 56),Z6376,(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨Z3801,Z7003,Z3801,Z3801⟩⟩,⟨⟨Z1023,Z4922,Z1023,Z1023⟩,⟨Z1949,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1949,Z1949⟩,⟨(R (R Z3092 u58 58) u64 64),Z6714,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),Z7154,(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4026 u12 12) u76 76),(R Z7161 u116 116),(R u1 Z6 1)⟩,⟨Z1038,Z4929,Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R (R Z5661 u100 100) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6720,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4392 u93 93),(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5047 u117 117),Z1210,Z1210⟩,⟨Z2334,(R Z5791 u107 107),Z2334,Z2334⟩,⟨Z3386,Z6798,Z3386,Z3386⟩⟩,⟨⟨(R Z488 u76 76),Z4644,Z7579,(R Z488 u76 76)⟩,⟨Z1555,Z5312,Z1555,Z1555⟩,⟨(R Z2612 u116 116),Z6108,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3615,Z6887,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R Z7813 u116 116),(R u71 Z749 71)⟩,⟨Z1734,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1734,Z1734⟩,⟨(R u120 Z2858 120),Z6404,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3809,(R Z7025 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4067 u93 93),(R (R Z7200 u80 80) u116 116),(R u65 Z26 65)⟩,⟨Z1088,(R (R Z4970 u93 93) u107 107),Z1088,Z1088⟩,⟨Z2151,(R (R Z5683 u100 100) u117 117),Z2151,Z2151⟩,⟨(R u126 Z3197 126),Z6739,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z272,Z4452,(R Z7417 u80 80),Z272⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5231 u93 93) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2384 126),(R Z5834 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨Z602,(R Z4716 u117 117),Z7605,Z602⟩,⟨Z1588,(R (R Z5443 u100 100) u102 102),Z1588,Z1588⟩,⟨(R Z2661 u116 116),Z6188,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3663,Z6918,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5572 u93 93),Z1790,Z1790⟩,⟨(R u57 Z2945 57),Z6468,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3861,Z7062,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u117 117),Z7262,(R u1 Z42 1)⟩,⟨Z1125,(R Z4994 u100 100),Z1125,Z1125⟩,⟨Z2188,(R (R Z5713 u102 102) u117 117),Z2188,Z2188⟩,⟨(R Z3234 u64 64),Z6757,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4524 u102 102),Z7489,(R u71 Z328 71)⟩,⟨Z1372,(R Z5252 u100 100),Z1372,Z1372⟩,⟨(R u112 (R u104 Z2485 104) 112),Z5996,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3519,(R Z6842 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4749 u12 12) u76 76),(R Z7646 u28 28),(R Z651 u93 93)⟩,⟨Z1637,Z5483,Z1637,Z1637⟩,⟨Z2723,Z6252,Z2723,Z2723⟩,⟨Z3716,(R Z6939 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4860 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u40 40),(R Z5596 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2961 121),(R Z6560 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3883,Z7088,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,Z7308,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5015,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5746 u102 102),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3333,Z6776,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z402 1),(R Z4590 u107 107),(R Z7520 u116 116),(R u1 Z402 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5277 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2563,Z6036,Z2563,Z2563⟩,⟨Z3569,Z6863,Z3569,Z3569⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4801 u12 12) u76 76) u100 100),(R (R Z7746 u28 28) u116 116),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2789 62),(R Z6328 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3757,(R Z6969 u116 116),Z3757,Z3757⟩⟩,⟨⟨Z969,(R (R Z4882 u12 12) u76 76),Z969,Z969⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),(R Z5628 u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),(R Z6646 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7129 u28 28),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4031 u12 12) u76 76),(R Z7170 u116 116),(R u1 Z14 1)⟩,⟨Z1047,(R Z4954 u100 100),Z1047,Z1047⟩,⟨(R u57 Z2086 57),(R Z5666 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6725,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4405 u93 93) u117 117),Z7366,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5210 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2345,(R Z5802 u107 107),Z2345,Z2345⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4676,(R Z7586 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1560,(R Z5423 u93 93),Z1560,Z1560⟩,⟨Z2620,Z6124,Z2620,Z2620⟩,⟨Z3633,(R Z6891 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4825 u12 12) u76 76) u93 93),Z7827,(R (R Z780 u12 12) u48 48)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5545 u93 93),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6416,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3824,(R Z7043 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4080 u102 102),(R Z7213 u116 116),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z4975 u93 93) u117 117),Z1103,Z1103⟩,⟨(R Z2161 u58 58),(R (R Z5694 u100 100) u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),Z6744,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4467,(R Z7438 u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨Z1353,Z5237,Z1353,Z1353⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3456,Z6822,Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z4734 u12 12) u76 76),Z7614,Z618⟩,⟨(R Z1600 u93 93),(R Z5452 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2665,Z6202,Z2665,Z2665⟩,⟨Z3670,(R Z6922 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5579 u93 93),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2949 121),Z6492,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3866,(R Z7069 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4196,(R Z7281 u116 116),(R u65 Z62 65)⟩,⟨Z1129,(R Z5000 u100 100),Z1129,Z1129⟩,⟨Z2202,(R (R Z5720 u102 102) u107 107),Z2202,Z2202⟩,⟨(R Z3259 u128 128),(R Z6762 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4540 u102 102) u117 117),Z7495,(R u7 Z336 7)⟩,⟨Z1378,(R Z5257 u100 100),Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6004,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3525,(R Z6847 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z656,(R (R Z4771 u12 12) u76 76),(R Z7676 u116 116),Z656⟩,⟨(R (R Z1656 u80 80) u128 128),Z5498,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2732,Z6268,Z2732,Z2732⟩,⟨Z3729,Z6947,Z3729,Z3729⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4866 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1873,(R Z5602 u102 102),Z1873,Z1873⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3966,Z7095,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4347,Z7320,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5021 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2297,(R Z5753 u107 107),Z2297,Z2297⟩,⟨Z3351,(R Z6782 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R Z4602 u107 107),(R Z7530 u28 28),(R u65 Z418 65)⟩,⟨Z1461,Z5286,Z1461,Z1461⟩,⟨Z2579,Z6052,Z2579,Z2579⟩,⟨Z3579,Z6868,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4805 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6352,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3776,Z6988,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4893 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1929,Z5642,Z1929,Z1929⟩,⟨(R u121 Z3048 121),(R Z6668 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4007 u12 12) u76 76) u102 102),Z7138,(R (R (R Z4007 u12 12) u76 76) u102 102),(R (R (R Z4007 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4041 u12 12) u76 76),Z7179,(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4960,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5671 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6731,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z247,(R Z4416 u93 93),Z7387,Z247⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5222 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u62 Z2354 62),(R Z5809 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R Z6808 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z518 u12 12),Z4691,(R Z7591 u28 28),(R Z518 u12 12)⟩,⟨Z1568,(R Z5429 u93 93),Z1568,Z1568⟩,⟨Z2635,Z6144,Z2635,Z2635⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z7840 u116 116),Z811⟩,⟨(R Z1763 u102 102),(R Z5550 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6428,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3835,(R Z7051 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4091,Z7220,(R u65 Z34 65)⟩,⟨Z1113,(R Z4982 u107 107),Z1113,Z1113⟩,⟨Z2171,(R Z5700 u100 100),Z2171,Z2171⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6749 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4480 u100 100) u107 107),(R (R Z7449 u28 28) u80 80),(R u7 Z305 7)⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨(R Z2425 u48 48),Z5964,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3471,(R Z6829 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z625,(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7628 u116 116),Z625⟩,⟨(R Z1605 u93 93),(R (R Z5460 u102 102) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2674,Z6212,Z2674,Z2674⟩,⟨Z3675,Z6926,Z3675,Z3675⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1822,(R Z5586 u93 93),Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z6512,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3875,(R Z7074 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R Z7294 u80 80),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5004 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,(R Z5726 u102 102),Z2210,Z2210⟩,⟨Z3319,Z6766,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u107 107),(R Z7502 u28 28),(R u7 Z342 7)⟩,⟨Z1390,(R (R Z5264 u102 102) u117 117),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z6016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z6853,Z3531,Z3531⟩⟩,⟨⟨Z683,(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z7710 u116 116),Z683⟩,⟨(R u1 Z1663 1),Z5508,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2741,Z6292,Z2741,Z2741⟩,⟨Z3738,Z6955,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,(R Z5607 u102 102),Z1879,Z1879⟩,⟨(R u57 Z3019 57),Z6592,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z3982 u12 12) u76 76),Z7101,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4371 u93 93),Z7325,Z141⟩,⟨(R u71 Z1175 71),(R Z5027 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z5760 u107 107),Z2310,Z2310⟩,⟨Z3372,(R Z6787 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z430 65),(R Z4615 u107 107),(R Z7555 u116 116),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5291,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2585 u58 58),Z6068,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3594,Z6878,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4811 u12 12) u76 76),(R (R Z7764 u28 28) u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,Z6368,Z2837,Z2837⟩,⟨Z3783,(R Z6997 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u20 Z983 20),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1942,(R Z5649 u117 117),Z1942,Z1942⟩,⟨(R Z3069 u107 107),Z6708,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4012 u12 12) u76 76),Z7148,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4047 u12 12) u76 76),Z7185,(R u65 Z22 65)⟩,⟨Z1077,(R Z4966 u93 93),Z1077,Z1077⟩,⟨(R Z2131 u107 107),(R (R (R Z5676 u100 100) u107 107) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z6735,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z268,Z4431,(R (R Z7409 u80 80) u116 116),Z268⟩,⟨(R u121 Z1277 121),(R (R Z5226 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2367 62),Z5823,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,Z6812,Z3430,Z3430⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4706,(R Z7596 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1579,Z5438,Z1579,Z1579⟩,⟨Z2655,Z6172,Z2655,Z2655⟩,⟨Z3653,Z6900,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1771,(R Z5561 u93 93),Z1771,Z1771⟩,⟨(R u57 Z2941 57),Z6452,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3854,(R Z7058 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R Z7250 u28 28),(R u1 Z38 1)⟩,⟨Z1119,Z4990,Z1119,Z1119⟩,⟨Z2183,(R (R Z5708 u102 102) u107 107),Z2183,Z2183⟩,⟨Z3230,Z6753,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z317 7),(R Z4508 u100 100),(R (R Z7466 u80 80) u116 116),(R u7 Z317 7)⟩,⟨(R Z1365 u28 28),(R (R Z5247 u100 100) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2431 112),Z5980,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,Z6835,Z3501,Z3501⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4743 u12 12) u76 76),Z7636,(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5469 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2681 20),(R Z6236 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3710,(R Z6934 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R (R Z4855 u12 12) u76 76) u102 102) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1832,(R Z5590 u100 100),Z1832,Z1832⟩,⟨(R u121 Z2957 121),(R Z6536 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3879,(R (R Z7080 u80 80) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R Z7299 u80 80),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5010 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z5731 u102 102),Z2250,Z2250⟩,⟨Z3323,Z6770,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z395 1),(R Z4575 u117 117),Z7513,(R u1 Z395 1)⟩,⟨Z1427,Z5269,Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z6024 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6857,Z3563,Z3563⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z7734 u28 28),(R Z700 u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5512 u93 93) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2772,(R Z6308 u80 80),Z2772,Z2772⟩,⟨Z3752,(R Z6961 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4877 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5623 u107 107),Z1894,Z1894⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z3994 u12 12) u76 76) u93 93),(R Z7116 u116 116),(R (R (R Z3994 u12 12) u76 76) u93 93),(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4384 u93 93),Z7346,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1193 20),(R Z5032 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2319,(R Z5775 u117 117),Z2319,Z2319⟩,⟨Z3378,Z6794,Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),Z4632,(R Z7568 u28 28),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),Z5305,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2607 u116 116),Z6092,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,(R Z6883 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z4815 u12 12) u76 76) u93 93) u102 102),(R Z7785 u116 116),(R u71 Z742 71)⟩,⟨Z1723,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1723,Z1723⟩,⟨(R Z2848 u56 56),Z6380,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3803,Z7009,Z3803,Z3803⟩⟩,⟨⟨Z1024,(R Z4925 u100 100),Z1024,Z1024⟩,⟨(R Z1950 u40 40),(R (R Z5655 u100 100) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6715,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4017 u12 12) u76 76),Z7155,(R (R Z4017 u12 12) u76 76),(R (R Z4017 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4027 u12 12) u76 76),Z7162,(R u1 Z7 1)⟩,⟨Z1041,Z4931,Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R (R Z5662 u100 100) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6722,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4399 u93 93),(R Z7356 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),Z5050,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,(R (R Z5792 u107 107) u117 117),Z2336,Z2336⟩,⟨Z3388,Z6799,Z3388,Z3388⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4646,Z7581,(R (R Z489 u76 76) u90 90)⟩,⟨Z1556,(R Z5418 u93 93),Z1556,Z1556⟩,⟨Z2613,(R Z6112 u80 80),Z2613,Z2613⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z7815 u116 116),(R u71 Z751 71)⟩,⟨Z1736,(R (R Z5540 u93 93) u102 102),Z1736,Z1736⟩,⟨(R u120 Z2860 120),Z6408,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3820,Z7026,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4068 u93 93),Z7202,(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R Z4971 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2154,(R Z5685 u100 100),Z2154,Z2154⟩,⟨(R u126 Z3198 126),Z6740,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z290,(R Z4455 u117 117),(R (R Z7421 u80 80) u116 116),Z290⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5233 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5859 u117 117),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3447,Z6818,Z3447,Z3447⟩⟩,⟨⟨Z605,(R Z4719 u117 117),Z7608,Z605⟩,⟨Z1589,(R Z5444 u100 100),Z1589,Z1589⟩,⟨(R Z2662 u116 116),Z6192,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3665,Z6919,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5573 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6472,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3862,Z7064,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R Z7270 u116 116),(R u1 Z43 1)⟩,⟨Z1126,(R Z4996 u100 100),Z1126,Z1126⟩,⟨Z2194,(R Z5716 u102 102),Z2194,Z2194⟩,⟨Z3254,Z6758,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z330 71),(R Z4531 u102 102),Z7490,(R u71 Z330 71)⟩,⟨Z1373,(R Z5253 u100 100),Z1373,Z1373⟩,⟨(R u112 (R u104 Z2491 104) 112),Z5998,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3521,(R Z6844 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z652,(R (R Z4750 u12 12) u76 76),(R Z7648 u28 28),Z652⟩,⟨Z1643,Z5487,Z1643,Z1643⟩,⟨Z2726,(R Z6256 u28 28),Z2726,Z2726⟩,⟨Z3719,(R Z6940 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4862 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1840 u40 40),(R Z5597 u100 100),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u121 Z2962 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3886,Z7089,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4252,Z7309,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5016,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 Z2280 112),(R (R Z5748 u102 102) u117 117),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R Z6777 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z404 1),(R Z4592 u107 107),(R Z7524 u28 28),(R u1 Z404 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5279 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2566,Z6040,Z2566,Z2566⟩,⟨Z3570,Z6865,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R (R Z4802 u12 12) u76 76) u102 102),(R Z7748 u28 28),Z705⟩,⟨(R u65 Z1692 65),(R Z5520 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z6340 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,Z6971,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z4889 u12 12) u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z5630,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3034 57),(R Z6648 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R (R Z4003 u12 12) u76 76) u100 100),(R Z7130 u28 28),(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4032 u12 12) u76 76),(R Z7173 u80 80),(R u1 Z15 1)⟩,⟨Z1049,(R Z4955 u102 102),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z5667 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4407 u93 93) u117 117),Z7367,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5211 u102 102),Z1235,Z1235⟩,⟨Z2346,(R (R Z5803 u107 107) u117 117),Z2346,Z2346⟩,⟨Z3415,(R Z6804 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z493,(R Z4679 u117 117),(R Z7588 u28 28),Z493⟩,⟨Z1562,(R Z5425 u93 93),Z1562,Z1562⟩,⟨Z2623,Z6128,Z2623,Z2623⟩,⟨Z3641,Z6892,Z3641,Z3641⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7828 u116 116),(R Z782 u48 48)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5546 u93 93),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2908 120),Z6420,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3825,Z7046,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,Z7216,(R u65 Z31 65)⟩,⟨Z1105,(R Z4979 u100 100),Z1105,Z1105⟩,⟨(R Z2162 u58 58),(R Z5696 u100 100),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3207 126),Z6745,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4472 u100 100) u102 102),(R (R Z7442 u80 80) u116 116),(R (R Z297 u72 72) u102 102)⟩,⟨Z1355,(R Z5238 u107 107),Z1355,Z1355⟩,⟨Z2412,Z5958,Z2412,Z2412⟩,⟨Z3458,Z6823,Z3458,Z3458⟩⟩,⟨⟨Z620,(R (R Z4736 u12 12) u76 76),(R Z7616 u116 116),Z620⟩,⟨(R Z1601 u93 93),(R Z5453 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2668,Z6204,Z2668,Z2668⟩,⟨Z3671,Z6923,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5580 u93 93),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2950 121),(R Z6496 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3868,(R Z7070 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4203,(R Z7288 u116 116),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5001 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R (R (R Z5721 u102 102) u107 107) u117 117),Z2207,Z2207⟩,⟨(R Z3260 u128 128),Z6763,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4547 u102 102),Z7497,(R u7 Z337 7)⟩,⟨Z1384,(R Z5258 u102 102),Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z6006,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z6849,Z3527,Z3527⟩⟩,⟨⟨Z657,(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z7693 u28 28),Z657⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5499 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3733,Z6948,Z3733,Z3733⟩⟩,⟨⟨Z917,(R (R Z4867 u12 12) u76 76),Z917,Z917⟩,⟨Z1874,(R Z5603 u102 102),Z1874,Z1874⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6576,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7096,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4352,Z7321,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5023 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2299,(R Z5755 u107 107),Z2299,Z2299⟩,⟨Z3352,(R Z6784 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4603 u107 107),Z7533,(R u65 Z422 65)⟩,⟨Z1464,Z5287,Z1464,Z1464⟩,⟨(R Z2581 u58 58),Z6056,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3589,Z6871,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4807 u12 12) u76 76),(R Z7753 u28 28),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R (R Z5524 u93 93) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3778,(R Z6990 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z977 20),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R Z5643 u117 117),Z1931,Z1931⟩,⟨(R u121 Z3055 121),Z6672,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R (R Z4008 u12 12) u76 76) u102 102),Z7139,(R (R (R Z4008 u12 12) u76 76) u102 102),(R (R (R Z4008 u12 12) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u12 12) u76 76),Z7181,(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4961,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z5672 u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6732,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z261,(R Z4418 u93 93),(R Z7393 u116 116),Z261⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5223 u93 93) u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 Z2356 62),(R Z5810 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,Z6809,Z3424,Z3424⟩⟩,⟨⟨Z519,Z4692,(R Z7593 u28 28),Z519⟩,⟨Z1569,(R Z5430 u93 93),Z1569,Z1569⟩,⟨Z2637,Z6148,Z2637,Z2637⟩,⟨Z3647,Z6897,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4830 u12 12) u76 76),(R Z7842 u116 116),(R u1 Z817 1)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5553 u93 93) u107 107),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z2938 57),Z6440,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3839,Z7054,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z35,Z4092,(R Z7225 u116 116),Z35⟩,⟨Z1114,Z4983,Z1114,Z1114⟩,⟨Z2175,(R Z5701 u100 100),Z2175,Z2175⟩,⟨Z3211,Z6750,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z306 7),(R Z4484 u100 100),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u7 Z306 7)⟩,⟨Z1361,(R Z5243 u117 117),Z1361,Z1361⟩,⟨(R Z2426 u48 48),Z5968,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3472,Z6830,Z3472,Z3472⟩⟩,⟨⟨Z626,(R (R (R Z4740 u12 12) u76 76) u102 102),(R Z7630 u116 116),Z626⟩,⟨Z1606,(R Z5463 u102 102),Z1606,Z1606⟩,⟨(R u20 Z2675 20),Z6224,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3677,Z6928,Z3677,Z3677⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z4851 u12 12) u76 76) u102 102),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1826,(R (R Z5587 u100 100) u102 102),Z1826,Z1826⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3876,(R Z7075 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4218 u107 107),(R Z7295 u80 80),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5006 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,(R Z5727 u102 102),Z2242,Z2242⟩,⟨Z3320,Z6767,Z3320,Z3320⟩⟩,⟨⟨Z387,(R Z4555 u107 107),Z7506,Z387⟩,⟨Z1391,(R Z5266 u102 102),Z1391,Z1391⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R Z6854 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z684,(R (R Z4776 u12 12) u76 76),(R Z7716 u116 116),Z684⟩,⟨(R u1 Z1666 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2743,(R Z6296 u80 80),Z2743,Z2743⟩,⟨Z3739,(R Z6957 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z930,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z930,Z930⟩,⟨Z1885,(R Z5613 u117 117),Z1885,Z1885⟩,⟨(R u57 Z3020 57),(R Z6596 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7105 u116 116),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4376 u93 93) u100 100),Z7326,(R Z163 u12 12)⟩,⟨Z1177,(R Z5028 u107 107),Z1177,Z1177⟩,⟨Z2313,Z5762,Z2313,Z2313⟩,⟨Z3373,(R Z6789 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R Z7562 u116 116),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5299 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2586 u58 58),Z6074,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3595,(R Z6879 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4812 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5530 u93 93) u100 100),Z1712,Z1712⟩,⟨Z2839,Z6372,Z2839,Z2839⟩,⟨Z3787,(R (R Z6999 u28 28) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u20 Z986 20),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1945 u40 40),Z5652,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3071,(R Z6712 u116 116),Z3071,Z3071⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7150 u116 116),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4048 u12 12) u76 76),(R Z7186 u116 116),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z4967 u93 93) u100 100),Z1079,Z1079⟩,⟨Z2136,(R (R Z5679 u100 100) u107 107),Z2136,Z2136⟩,⟨(R u62 Z3182 62),Z6736,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z269,Z4439,(R Z7412 u80 80),Z269⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5227 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2368 62),(R Z5824 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3441,Z6814,Z3441,Z3441⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4707,Z7598,(R (R Z544 u76 76) u107 107)⟩,⟨Z1584,(R Z5439 u117 117),Z1584,Z1584⟩,⟨Z2657,(R Z6176 u80 80),Z2657,Z2657⟩,⟨Z3656,Z6901,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4836 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5562 u93 93) u117 117),Z1773,Z1773⟩,⟨(R u57 Z2942 57),(R Z6456 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3858,Z7059,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R Z7253 u28 28),(R u1 Z39 1)⟩,⟨Z1121,(R (R Z4991 u100 100) u102 102),Z1121,Z1121⟩,⟨Z2185,(R Z5709 u102 102),Z2185,Z2185⟩,⟨Z3231,(R Z6754 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z324 71),(R Z4516 u102 102),(R (R Z7472 u80 80) u116 116),(R u71 Z324 71)⟩,⟨Z1368,(R Z5248 u100 100),Z1368,Z1368⟩,⟨(R u112 Z2437 112),Z5984,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3503,(R Z6837 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z647,(R (R Z4745 u12 12) u76 76),Z7637,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5475 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2682 20),Z6240,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3712,(R (R Z6936 u28 28) u80 80),Z3712,Z3712⟩⟩,⟨⟨Z897,(R (R (R Z4857 u12 12) u76 76) u102 102),Z897,Z897⟩,⟨Z1833,(R Z5592 u100 100),Z1833,Z1833⟩,⟨(R u121 Z2958 121),(R Z6542 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3880,Z7082,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4239 u117 117),(R Z7300 u80 80),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5011 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,(R (R Z5739 u102 102) u117 117),Z2256,Z2256⟩,⟨Z3325,Z6772,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z396 1),Z4583,Z7515,(R u1 Z396 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5271,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2556 u117 117),Z6028,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,Z6859,Z3564,Z3564⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4782 u12 12) u76 76),(R Z7737 u28 28),(R Z701 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5513 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2777 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3753,Z6962,Z3753,Z3753⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4878 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,(R Z5624 u107 107),Z1895,Z1895⟩,⟨(R u57 Z3030 57),(R Z6622 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R (R Z3995 u12 12) u76 76) u93 93),Z7121,(R (R (R Z3995 u12 12) u76 76) u93 93),(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4388 u93 93) u107 107),Z7347,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1194 20),Z5034,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2320,Z5782,Z2320,Z2320⟩,⟨Z3382,Z6795,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z4635 u117 117),Z7569,Z473⟩,⟨(R (R Z1547 u90 90) u93 93),Z5306,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2608 u116 116),(R Z6096 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4816 u12 12) u76 76) u93 93),Z7799,(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5534 u93 93) u102 102),Z1724,Z1724⟩,⟨(R Z2849 u56 56),Z6392,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3805,(R Z7014 u116 116),Z3805,Z3805⟩⟩,⟨⟨Z1025,(R Z4926 u102 102),Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R (R Z5657 u100 100) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6716 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4018 u12 12) u76 76),(R Z7156 u116 116),(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35912 ok35912)
