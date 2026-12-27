import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17744 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134703462858822) (lf 155653) (lf 155653)) (lf 136902151184567) (lf 8523800631) (lf 123159530176596)) (node (node (lf 1204243) (lf 7969687075554907602964) (lf 1204243) (lf 1204243)) (lf 126457260597442) (lf 3277079) (lf 134703328296968)) (node (node (lf 846763051944411276) (lf 7969885260326791331908) (lf 846763051944411276) (lf 846763051944411276)) (lf 9003002018649834406084) (lf 3252619) (lf 1130507970141470742)) (node (lf 162730271342600) (lf 15101313240) (lf 139649520484396) (lf 1103500666968145956))) (node (node (node (lf 1409359877) (lf 81366008102920) (lf 1409359877) (lf 1409359877)) (lf 8523341879) (lf 1121531563521802424) (lf 126458870415456)) (node (node (lf 14295474325) (lf 107764488110112) (lf 14295474325) (lf 14295474325)) (lf 14564270279) (lf 3457321) (lf 1130488178260787212)) (node (lf 10671579287) (lf 16711885001) (lf 3539327) (lf 1103473178505953306)) (node (lf 3154468903) (lf 13208400242012121219110) (lf 123157516910646) (lf 1103500667102363686))) (node (node (node (lf 581639) (lf 107757508788232) (lf 581639) (lf 581639)) (lf 106115624304824) (lf 140204511772894) (lf 126458467762266)) (node (node (lf 14564139159) (lf 855785095410728998) (lf 14564139159) (lf 14564139159)) (lf 6375989323) (lf 3547567) (lf 1103500665357533196)) (node (lf 11208532131) (lf 6510321693) (lf 116558702215196) (lf 134701180551200)) (node (lf 1581201) (lf 892973) (lf 109964048269376) (lf 134701583810602))) (node (node (node (lf 9961593105864873607174) (lf 7453151215494289850380) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 117111478853827) (lf 3260681) (lf 134700106678280)) (node (node (lf 86871888846994) (lf 999906881764573252) (lf 86871888846994) (lf 86871888846994)) (lf 14698586323) (lf 3539285) (lf 134700107169812)) (node (lf 94569074278532) (lf 140202699612367) (lf 8412580083304722071596) (lf 16442572832)) (node (lf 105015777091751) (lf 2023635) (lf 123158724870216) (lf 1130512370872401982)))) (node (node (node (node (lf 548883) (lf 1130525565817438282) (lf 548883) (lf 548883)) (lf 4228210715) (lf 16712130743) (lf 139652204838996)) (node (node (lf 10134659219) (lf 828752501322055700) (lf 10134659219) (lf 10134659219)) (lf 44535120453701) (lf 3195163) (lf 16442327048)) (node (node (lf 990895282651824268) (lf 999917870841004112) (lf 990895282651824268) (lf 990895282651824268)) (lf 9003002018649834291348) (lf 3449251) (lf 1130512368188047382)) (node (lf 11544125602) (lf 827491) (lf 9150611975841031946284) (lf 137999716040740))) (node (node (node (lf 2483134469) (lf 999889283538255880) (lf 2483134469) (lf 2483134469)) (lf 864796144030826654) (lf 25502253148) (lf 139653278580836)) (node (node (lf 1237015) (lf 828753601907441700) (lf 1237015) (lf 1237015)) (lf 6107553867) (lf 3424565) (lf 1103473177566429196)) (node (lf 14966579351) (lf 12765570287955625000986) (lf 100066027552796) (lf 138001058578458)) (node (lf 7449468967) (lf 15503777959) (lf 8265096208204882935862) (lf 134702523826218))) (node (node (node (lf 9887652997286160605188) (lf 118753162035208) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 5033746499) (lf 3187075) (lf 126458870415456)) (node (node (lf 118759605059732) (lf 101166210482214) (lf 118759605059732) (lf 118759605059732)) (lf 7449862223) (lf 3227975) (lf 1130485979774369812)) (node (lf 11476983971) (lf 14832853149) (lf 9371927859933582409756) (lf 134701583253536)) (node (lf 100067571941522) (lf 8523735087) (lf 1572928) (lf 134703463465030))) (node (node (node (lf 1433759) (lf 666609718046916620) (lf 1433759) (lf 1433759)) (lf 954873085387358340) (lf 3244301) (lf 16441933832)) (node (node (lf 119857371898002) (lf 972888582535184458) (lf 119857371898002) (lf 119857371898002)) (lf 981901281160872082) (lf 3490145) (lf 1130488178931875862)) (node (lf 125355869642884) (lf 1144037465621479582) (lf 9150485875051465343020) (lf 1103475378200330276)) (node (lf 135802102669463) (lf 1859795) (lf 116561655005256) (lf 1103500668712976446)))) (node (node (node (node (lf 1335429) (lf 138003608223824) (lf 1335429) (lf 1335429)) (lf 12684992669) (lf 2039929) (lf 1884262)) (node (node (lf 12013756563) (lf 101165404782618) (lf 12013756563) (lf 12013756563)) (lf 44535120453641) (lf 3244321) (lf 134705073340424)) (node (lf 4228128799) (lf 66526426865737) (lf 3219847) (lf 1103500666028621846)) (node (lf 11068532857727317475340) (lf 1876069) (lf 9372062976718496792620) (lf 138001058676774))) (node (node (node (lf 13221601413) (lf 108863999754248) (lf 13221601413) (lf 13221601413)) (lf 9371810785588483047582) (lf 2007229) (lf 123159530176596)) (node (node (lf 1252030385236402182) (lf 101166076264484) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 14631395522) (lf 3424567) (lf 138001058463756)) (node (lf 10625612834976808796176) (lf 9224371956933029675210) (lf 8486367050803601473564) (lf 1130511268944838682)) (node (lf 1564847) (lf 1892553) (lf 125356540198966) (lf 1130511270018580522))) (node (node (node (lf 95118293082253) (lf 666609712812425228) (lf 95118293082253) (lf 95118293082253)) (lf 15235326147) (lf 3318163) (lf 136354877866086)) (node (node (lf 1269787) (lf 8191327237512327004198) (lf 1269787) (lf 1269787)) (lf 122059683872966) (lf 3195211) (lf 1130494775867523092)) (node (lf 15235113123) (lf 1826911) (lf 7379517379178834346028) (lf 134702925594656)) (node (lf 20669825044) (lf 974931) (lf 136352327729216) (lf 16443179088))) (node (node (node (lf 1187857) (lf 101164465258508) (lf 1187857) (lf 1187857)) (lf 1026937276696404100) (lf 3211535) (lf 134701314785288)) (node (node (lf 15944730714125) (lf 118759604731992) (lf 15944730714125) (lf 15944730714125)) (lf 12544200349672429731908) (lf 3539303) (lf 1130493676490096662)) (node (lf 127005875298467) (lf 53332690018385) (lf 123156845821996) (lf 1103486373316771876)) (node (lf 135802505322647) (lf 2040053) (lf 136352864600136) (lf 1103492972534120516)))) (node (node (node (node (lf 1597603) (lf 666609712007053320) (lf 1597603) (lf 1597603)) (lf 4362592303) (lf 25233924184) (lf 126458467762266)) (node (node (lf 5704491029) (lf 972878684917268506) (lf 5704491029) (lf 5704491029)) (lf 48933166948361) (lf 3227943) (lf 1103463281961631756)) (node (lf 6375596059) (lf 14564368585) (lf 3441021) (lf 134700509429786)) (node (lf 12684992677) (lf 15369543845) (lf 8486403093894271664182) (lf 1130512369261789222))) (node (node (node (lf 882795696851353733) (lf 891817184522125320) (lf 882795696851353733) (lf 882795696851353733)) (lf 175926223028256) (lf 69826438225983) (lf 9371927890719907987540)) (node (node (lf 12282224791) (lf 7969903257133114802212) (lf 12282224791) (lf 12282224791)) (lf 5436465223) (lf 3350935) (lf 1130512367516958732)) (node (lf 1335331) (lf 6510321755) (lf 116558702215196) (lf 137999044706330)) (node (lf 1433773) (lf 136354878750920) (lf 8486529194683838267446) (lf 134701583564842))) (node (node (node (lf 94567664820356) (lf 828743704692031500) (lf 94567664820356) (lf 94567664820356)) (lf 15235375299) (lf 3383707) (lf 9371981940512506298464)) (node (node (lf 6107160603) (lf 972881985465417790) (lf 6107160603) (lf 6107160603)) (lf 12396644407632502259728) (lf 3244369) (lf 1130507970007253012)) (node (lf 6778363941) (lf 140202833862875) (lf 9371765739143089799212) (lf 138002265882656)) (node (lf 1396180759832092694) (lf 2007251) (lf 136352327729216) (lf 138003608961118))) (node (node (node (lf 2214731785) (lf 972878683977744396) (lf 2214731785) (lf 2214731785)) (lf 12027736546106405347334) (lf 3326223) (lf 16443179016)) (node (node (lf 103914386186381) (lf 999903577189777470) (lf 103914386186381) (lf 103914386186381)) (lf 121510330785989) (lf 3342703) (lf 1130496975025029142)) (node (lf 126456052433063) (lf 12986944728738600517664) (lf 8265096202707324796972) (lf 1103492970386636836)) (node (lf 9076626847213796245654) (lf 8523817079) (lf 9150611991234194735176) (lf 1130514570432561222))))) (node (node (node (node (node (lf 286725) (lf 138001997742150) (lf 286725) (lf 286725)) (lf 16711622839) (lf 7986798647) (lf 125358553464916)) (node (node (lf 1543675923) (lf 101165002129428) (lf 1543675923) (lf 1543675923)) (lf 126457663258823) (lf 3293463) (lf 134703462531080)) (node (node (lf 990878240020267148) (lf 972885277557784644) (lf 990878240020267148) (lf 990878240020267148)) (lf 9003002018649834406036) (lf 3375481) (lf 1103489670912180246)) (node (lf 368683) (lf 15101296856) (lf 8412724198492798189612) (lf 1103503965503078436))) (node (node (node (lf 2483101701) (lf 84664543035400) (lf 2483101701) (lf 2483101701)) (lf 106115691372703) (lf 2089211) (lf 136354475212896)) (node (node (lf 14295408773) (lf 104458973855776) (lf 14295408773) (lf 14295408773)) (lf 14564270277) (lf 3457325) (lf 134699569905676)) (node (lf 12819095707) (lf 1117015867454554312) (lf 94568469331996) (lf 1130494776270176282)) (node (lf 4228243499) (lf 15504007335) (lf 125356540198966) (lf 1130525563401519142))) (node (node (node (lf 4899086345) (lf 972885277557686280) (lf 4899086345) (lf 4899086345)) (lf 1597507) (lf 140204511772862) (lf 136354072559706)) (node (node (lf 14564139157) (lf 882806693175001126) (lf 14564139157) (lf 14564139157)) (lf 7449731147) (lf 3195205) (lf 1130525561656688652)) (node (lf 11476967587) (lf 6241820701) (lf 119857237147676) (lf 137999715434528)) (node (lf 105564794618000) (lf 7315693613) (lf 8265042170506912530496) (lf 138000118693930))) (node (node (node (lf 1302673) (lf 666609716033650700) (lf 1302673) (lf 1302673)) (lf 125908377182403) (lf 3326217) (lf 134700240912392)) (node (node (lf 981871590655615122) (lf 108863999836230) (lf 981871590655615122) (lf 981871590655615122)) (lf 14295916739) (lf 3391835) (lf 1130525562193559572)) (node (lf 125355869642914) (lf 140202699612319) (lf 8486367059599694495788) (lf 16845226016)) (node (lf 105015777091735) (lf 2023603) (lf 125357748158536) (lf 1130514569895690302)))) (node (node (node (node (lf 548899) (lf 138002266177610) (lf 548899) (lf 548899)) (lf 21072691242) (lf 17114783975) (lf 1785946)) (node (node (lf 10403094675) (lf 828753600833699860) (lf 10403094675) (lf 10403094675)) (lf 48933166964805) (lf 3244315) (lf 16844980232)) (node (lf 1302559) (lf 1777753) (lf 3506553) (lf 1130514567211335702)) (node (lf 11678343330) (lf 843875) (lf 9371972904725949218860) (lf 1103475378334548006))) (node (node (node (lf 4630618117) (lf 101166210138120) (lf 4630618117) (lf 4630618117)) (lf 1144019871287656622) (lf 2056413) (lf 136354877866086)) (node (node (lf 10256632915856606773254) (lf 7969759141945038684196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1486237360290619458) (lf 3473717) (lf 1130494775330652172)) (node (lf 14966841503) (lf 122610379350219) (lf 8412535038512355262492) (lf 1103486372645683226)) (node (lf 7449600047) (lf 1108012517094375590) (lf 8486457137089800208438) (lf 138001058709546))) (node (node (node (lf 1206980094371930116) (lf 999917870841004040) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 13356277955) (lf 3195139) (lf 136354475212896)) (node (node (lf 118759605059732) (lf 972878685722574886) (lf 118759605059732) (lf 118759605059732)) (lf 13893198023) (lf 3260743) (lf 134700106776596)) (node (lf 12013854883) (lf 15101305045) (lf 8412724189696705167388) (lf 138000118136864)) (node (lf 2523172) (lf 69826438291535) (lf 119859653066816) (lf 138001998348358))) (node (node (node (lf 1695903) (lf 828747003226963980) (lf 1695903) (lf 1695903)) (lf 1026930679425286276) (lf 3260685) (lf 16844587016)) (node (node (lf 1286173) (lf 111063023337546) (lf 1286173) (lf 1286173)) (lf 1744981) (lf 3514795) (lf 134700240994326)) (node (lf 1368103) (lf 9371954918371161129118) (lf 116559775957036) (lf 1130496975964553252)) (node (lf 105015642841239) (lf 1859763) (lf 9150539933640156676168) (lf 1130525565012131902)))) (node (node (node (node (lf 1597573) (lf 16442572880) (lf 1597573) (lf 1597573)) (lf 105565801250972) (lf 206716307161176) (lf 2031736)) (node (node (lf 14161240211) (lf 84667764310042) (lf 14161240211) (lf 14161240211)) (lf 48933166964745) (lf 3277089) (lf 138003608223752)) (node (lf 6375612447) (lf 66526963769417) (lf 3375485) (lf 1130525562327777302)) (node (lf 11611234469) (lf 1603340847750594596) (lf 7822320307239519846454) (lf 1130507971215212582))) (node (node (node (lf 11074183301) (lf 12348686344) (lf 11074183301) (lf 11074183301)) (lf 1144019320927797406) (lf 1810621) (lf 125358553464916)) (node (node (lf 10256632915856606773254) (lf 972878685588357156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 119860593516738) (lf 3522871) (lf 1130507969470382092)) (node (lf 10625756950164884652048) (lf 9224371956933029675162) (lf 9371810766343270563868) (lf 1130512368456482842)) (node (lf 11745452199) (lf 2040037) (lf 8486511180285328752694) (lf 1103490771766001706))) (node (node (node (lf 95118293049477) (lf 6051198665889813790732) (lf 95118293049477) (lf 95118293049477)) (lf 13624729795) (lf 3350935) (lf 139653412798566)) (node (node (lf 1946378259) (lf 101166478917674) (lf 1946378259) (lf 1946378259)) (lf 12396644407632502259728) (lf 3244363) (lf 1103475377126588436)) (node (lf 8338730055520019054755) (lf 69825498701915) (lf 100067101294636) (lf 138001460477984)) (node (lf 1499191) (lf 203417570787410) (lf 8265096213702441074752) (lf 16845832272))) (node (node (node (lf 1140957193) (lf 76971182915596) (lf 1140957193) (lf 1140957193)) (lf 1630279) (lf 3244303) (lf 137999849668616)) (node (node (lf 18143888187405) (lf 891817185193279550) (lf 18143888187405) (lf 18143888187405)) (lf 12544200349672429731860) (lf 3162479) (lf 1103473178237517846)) (node (lf 100067236438178) (lf 53332690018337) (lf 125355869110316) (lf 1130507971080994852)) (node (lf 7010591510958326464662) (lf 2007269) (lf 139651399532616) (lf 134703328395332)))) (node (node (node (node (lf 106663500726404) (lf 693631310173929480) (lf 106663500726404) (lf 106663500726404)) (lf 8523358271) (lf 16712130777) (lf 136354072559706)) (node (node (lf 10537312403) (lf 101166075904032) (lf 10537312403) (lf 10537312403)) (lf 48933703852041) (lf 3260711) (lf 1130484879725854732)) (node (lf 4228112407) (lf 16711885013) (lf 3359103) (lf 137999044313114)) (node (lf 11611185293) (lf 1099004218327990436) (lf 9150485880549023481910) (lf 1130514568285077542))) (node (node (node (lf 73735) (lf 104458973855752) (lf 73735) (lf 73735)) (lf 12953575613) (lf 1720444884563640414) (lf 9371954912317672259668)) (node (node (lf 100066162565266) (lf 8191327236412815376420) (lf 100066162565266) (lf 100066162565266)) (lf 6376005711) (lf 3408193) (lf 1130514566540247052)) (node (lf 2617548835) (lf 6241869909) (lf 1277980) (lf 1103500666297057306)) (node (lf 1581231) (lf 7315480619) (lf 9371981917422762115126) (lf 138000118448170))) (node (node (node (lf 94568470151309) (lf 7010429357724455305228) (lf 94568470151309) (lf 94568470151309)) (lf 1613893) (lf 3178761) (lf 9372063005305799114848)) (node (node (lf 6107127827) (lf 891820490707484740) (lf 6107127827) (lf 6107127827)) (lf 1513262256791027728) (lf 3293521) (lf 1103489670777962516)) (node (lf 827429) (lf 123710025195679) (lf 105564659515436) (lf 16442327072)) (node (lf 105015777091763) (lf 2007219) (lf 9150593972437638709312) (lf 16443179118))) (node (node (node (lf 5435957257) (lf 8191327223218675843084) (lf 5435957257) (lf 5435957257)) (lf 12027736546106338197510) (lf 3162391) (lf 16845832200)) (node (node (lf 121506572230797) (lf 8191327250706466537534) (lf 121506572230797) (lf 121506572230797)) (lf 117112149942421) (lf 3482023) (lf 134702523662358)) (node (lf 1035927981531652258) (lf 123710025212121) (lf 9150539918246993887276) (lf 1130514568150859812)) (node (lf 9076653869361651826838) (lf 8121147495) (lf 9372062992111659581512) (lf 134703462613062))))) (node (node (node (node (node (lf 548869) (lf 134703731048522) (lf 548869) (lf 548869)) (lf 16711688377) (lf 17114800375) (lf 126458065109076)) (node (node (lf 1812111379) (lf 81369229426708) (lf 1812111379) (lf 1812111379)) (lf 126457663250626) (lf 3326231) (lf 134703730999304)) (node (node (lf 990895282651873428) (lf 8191327254005001420868) (lf 990895282651873428) (lf 990895282651873428)) (lf 9002984002601856041108) (lf 3408249) (lf 1130511268676403222)) (node (lf 385067) (lf 1859683) (lf 9150593961442522431532) (lf 1130525563267301412))) (node (node (node (lf 4630585349) (lf 12348293128) (lf 4630585349) (lf 4630585349)) (lf 140200686117047) (lf 2056411) (lf 126459138850916)) (node (node (lf 117108525670533) (lf 972881979022753824) (lf 117108525670533) (lf 117108525670533)) (lf 118760746303684) (lf 3375413) (lf 1103472078054785036)) (node (lf 14966579355) (lf 1794139) (lf 8412490002516081475612) (lf 1103475377529241626)) (node (lf 7449468971) (lf 16577781959) (lf 126456051843126) (lf 134701315375142))) (node (node (node (lf 9740205138888510980100) (lf 108857020432392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4765294659) (lf 1148555360443547838) (lf 139652607492186)) (node (node (lf 12349259924) (lf 891813892429758502) (lf 12349259924) (lf 12349259924)) (lf 6375989319) (lf 3162439) (lf 134699570544652)) (node (lf 12013838499) (lf 15101305051) (lf 123155772080156) (lf 134701314785312)) (node (lf 12282388643) (lf 8523735143) (lf 9150485886046581620800) (lf 138001461477438))) (node (node (node (lf 1433745) (lf 7969660049559096819724) (lf 1433745) (lf 1433745)) (lf 125908377182341) (lf 3178765) (lf 134700509380616)) (node (node (lf 119857371906203) (lf 972886383511928902) (lf 119857371906203) (lf 119857371906203)) (lf 14295916691) (lf 3277151) (lf 134700107415572)) (node (lf 1026915284114751620) (lf 1144037465621479630) (lf 109962706092076) (lf 1103473179177041956)) (node (lf 101717107859607) (lf 2056419) (lf 136352864600136) (lf 134702925742142)))) (node (node (node (node (lf 9518817198302440767492) (lf 134704670638160) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 21072691226) (lf 17114783927) (lf 1835104)) (node (node (lf 10403111059) (lf 972878684514615316) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 3178785) (lf 134704670638088)) (node (lf 2214846491) (lf 53332287332425) (lf 3539321) (lf 134700241387542)) (node (lf 1417261) (lf 15369789635) (lf 9150620983040286703660) (lf 1130496976098770982))) (node (node (node (lf 10000375941) (lf 104465953177608) (lf 10000375941) (lf 10000375941)) (lf 1144019871287656606) (lf 2056381) (lf 139653412798566)) (node (node (lf 1252017190627065862) (lf 855785095276511268) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 13826089154) (lf 3522869) (lf 1130496974353940492)) (node (lf 999903581552459926) (lf 122610245066907) (lf 9371765730346996776988) (lf 1130507970409906202)) (node (lf 1433771) (lf 1892581) (lf 9150539923744552026166) (lf 1130507971483648042))) (node (node (node (lf 1206988890464952324) (lf 5534689831825006821388) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 13624713411) (lf 3252619) (lf 139653010145376)) (node (node (lf 14497022102) (lf 999900283486847014) (lf 14497022102) (lf 14497022102)) (lf 14966972619) (lf 3342663) (lf 1103472078591655956)) (node (lf 15235080355) (lf 15101304989) (lf 9371972895929856196636) (lf 16443179040)) (node (lf 2523156) (lf 13503584176538181550126) (lf 125357211287616) (lf 134703731900490))) (node (node (node (lf 1695919) (lf 693631313797922828) (lf 1695919) (lf 1695919)) (lf 8412670170696942895236) (lf 3326221) (lf 134701180551176)) (node (node (lf 18143888236565) (lf 118759604551760) (lf 18143888236565) (lf 18143888236565)) (lf 51132995624981) (lf 3424613) (lf 137998775877654)) (node (lf 6912663591) (lf 1144036915530023070) (lf 1409068) (lf 134702523777060)) (node (lf 100617327796375) (lf 1728691) (lf 9371900862525073948744) (lf 138001460871230)))) (node (node (node (node (lf 1335443) (lf 16845226064) (lf 1335443) (lf 1335443)) (lf 1564735) (lf 25233924214) (lf 2080894)) (node (node (lf 7748434236364146507923) (lf 972862187813208090) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 48933703852101) (lf 3326241) (lf 16442572808)) (node (lf 2080595991) (lf 15101272277) (lf 3391869) (lf 134700241633302)) (node (lf 11611234445) (lf 1603336999258325028) (lf 109963377180726) (lf 1103489671985922086))) (node (node (node (lf 13221666949) (lf 118759604551688) (lf 13221666949) (lf 13221666949)) (lf 1581121) (lf 137455329837244) (lf 136353669906516)) (node (node (lf 10671546515) (lf 999900283352629284) (lf 10671546515) (lf 10671546515)) (lf 1695823) (lf 3359035) (lf 1103489670241091596)) (node (lf 87046201075363972919820304) (lf 9224362949183415074970) (lf 109961632350236) (lf 1130514567479771162)) (node (lf 12819226795) (lf 1876169) (lf 9150593966940080570422) (lf 1130512369530224682))) (node (node (node (lf 774704907479523460) (lf 6124985642184786214924) (lf 774704907479523460) (lf 774704907479523460)) (lf 14161600707) (lf 3449251) (lf 139654620758136)) (node (node (lf 50029725442067) (lf 972878685991010346) (lf 50029725442067) (lf 50029725442067)) (lf 1513254010252492816) (lf 3178833) (lf 1130496974890811412)) (node (lf 1351717) (lf 105785658228184424664121374) (lf 100067101294636) (lf 134703328296992)) (node (lf 34638307581975) (lf 2023669) (lf 9150539929242110165056) (lf 134704671424600))) (node (node (node (lf 2214731789) (lf 972854491231813644) (lf 2214731789) (lf 2214731789)) (lf 12027628456416746422278) (lf 3260687) (lf 134701583253512)) (node (node (lf 86322065875085) (lf 7969885257028256448574) (lf 86322065875085) (lf 86322065875085)) (lf 119311307530437) (lf 3285391) (lf 1130494776001740822)) (node (lf 126455515504802) (lf 53332689952801) (lf 136350985551916) (lf 1103489671851704356)) (node (lf 9076653869361651925158) (lf 2007253) (lf 8265123239698251857992) (lf 1103500669115629636)))) (node (node (node (node (lf 1089541) (lf 76967961526280) (lf 1089541) (lf 1089541)) (lf 35738356211759) (lf 16712130745) (lf 139652607492186)) (node (node (lf 14295408787) (lf 101166210138144) (lf 14295408787) (lf 14295408787)) (lf 119310502125765) (lf 3309863) (lf 1103464381473275916)) (node (lf 6375596055) (lf 15101272265) (lf 3383707) (lf 1103472078994309146)) (node (lf 846771849111306380) (lf 1892455) (lf 116560447045686) (lf 134701315129382))) (node (node (node (lf 188423) (lf 972881979022753800) (lf 188423) (lf 188423)) (lf 12953575609) (lf 1720444884563640382) (lf 9150611997831264501844)) (node (node (lf 12416376981) (lf 972867686848200740) (lf 12416376981) (lf 12416376981)) (lf 7449747535) (lf 3440961) (lf 134699570298892)) (node (lf 2885984291) (lf 6241869853) (lf 119857237147676) (lf 1130525562596212762)) (node (lf 1581229) (lf 7449698347) (lf 109964048269376) (lf 1103500667370799146))) (node (node (node (lf 385055) (lf 7231790286609372577804) (lf 385055) (lf 385055)) (lf 55531042054213) (lf 3211529) (lf 134699569741832)) (node (node (lf 10404368998033204142098) (lf 107764488208452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1728595) (lf 3342673) (lf 1103492969312894996)) (node (lf 125905692565667) (lf 140202833862863) (lf 8043645201829859950636) (lf 16844980256)) (node (lf 101717107957927) (lf 2056439) (lf 1638472) (lf 16845832302))) (node (node (node (lf 5436088337) (lf 828747003763834900) (lf 5436088337) (lf 5436088337)) (lf 113263121064130) (lf 3211543) (lf 134702925594632)) (node (node (lf 103914386137229) (lf 972881980499361854) (lf 103914386137229) (lf 103914386137229)) (lf 119311307415701) (lf 3359091) (lf 138001058545686)) (node (lf 2617548809) (lf 123709958095064) (lf 125355869110316) (lf 134701180911652)) (node (lf 9076653868811560468630) (lf 8121147447) (lf 1736788) (lf 138001997496390))))) (node (node (node (node (node (lf 286739) (lf 138002265931850) (lf 286739) (lf 286739)) (lf 136352328261814) (lf 16712130791) (lf 136353669906516)) (node (node (lf 1812127763) (lf 972858889278324756) (lf 1812127763) (lf 1812127763)) (lf 1646665) (lf 3162395) (lf 138002265882632)) (node (node (lf 990895282651873420) (lf 972886377069412422) (lf 990895282651873420) (lf 990895282651873420)) (lf 9003002017000365523092) (lf 3424633) (lf 1103490770423824406)) (node (lf 11678351531) (lf 6913040483) (lf 9371954890327439704108) (lf 134701181157412))) (node (node (node (lf 1409392645) (lf 101166075904008) (lf 1409392645) (lf 1409392645)) (lf 140200551833775) (lf 893021) (lf 136354743648356)) (node (node (lf 954848892909928580) (lf 999903577189629984) (lf 954848892909928580) (lf 954848892909928580)) (lf 1663051) (lf 3391797) (lf 1130493675819008012)) (node (lf 12819095703) (lf 52232909840411) (lf 7084369465202851627036) (lf 1130496975293464602)) (node (lf 4228243495) (lf 16577781927) (lf 136351656640566) (lf 137999850258470))) (node (node (node (lf 1155085) (lf 972886377069330440) (lf 1155085) (lf 1155085)) (lf 5033730115) (lf 3162371) (lf 125359358771296)) (node (node (lf 14496743572) (lf 909828290939273254) (lf 14496743572) (lf 14496743572)) (lf 7449731143) (lf 3211591) (lf 137998105427980)) (node (lf 15235063971) (lf 14832853205) (lf 125354795368476) (lf 137999849668640)) (node (lf 12282388627) (lf 7449927759) (lf 116561118134336) (lf 134703329247300))) (node (node (node (lf 1695889) (lf 8191020978444014092300) (lf 1695889) (lf 1695889)) (lf 1026937276696404162) (lf 3195149) (lf 137999044263944)) (node (node (lf 119857237680274) (lf 111063023091786) (lf 119857237680274) (lf 119857237680274)) (lf 14698569875) (lf 3318163) (lf 1103466581167652886)) (node (lf 125355399856260) (lf 1008928926708908190) (lf 109962706092076) (lf 1130494776941264932)) (node (lf 135802102669479) (lf 2056371) (lf 139651399532616) (lf 138001460625470)))) (node (node (node (node (lf 1204357) (lf 134705073340496) (lf 1204357) (lf 1204357)) (lf 12953559197) (lf 16577781943) (lf 1867876)) (node (node (lf 12013723795) (lf 828753600967917590) (lf 12013723795) (lf 12013723795)) (lf 48933703852103) (lf 3211553) (lf 138003205521416)) (node (lf 2214846487) (lf 66526963769429) (lf 3187075) (lf 137998776270870)) (node (lf 1351139264859291684) (lf 15369789603) (lf 9371981911925203976236) (lf 134702523793446))) (node (node (node (lf 11074117765) (lf 107764488110088) (lf 11074117765) (lf 11074117765)) (lf 1144019871287591070) (lf 2007261) (lf 139654620758136)) (node (node (lf 1252030384766599174) (lf 882806693040783396) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 14631420107) (lf 3359031) (lf 134702523580428)) (node (lf 53330676293661) (lf 122610245001371) (lf 8412580074508629049372) (lf 1103489671180615706)) (node (lf 1433767) (lf 2040039) (lf 123157516910646) (lf 1103489672254357546))) (node (node (node (lf 86321394720901) (lf 5682263784414951669772) (lf 86321394720901) (lf 86321394720901)) (lf 14161584323) (lf 3285391) (lf 126459138850916)) (node (node (lf 14497022100) (lf 101166210727974) (lf 14497022100) (lf 14497022100)) (lf 14966972615) (lf 3162443) (lf 1103473178103300116)) (node (lf 12013887651) (lf 14832803997) (lf 9371981903129110954012) (lf 16845832224)) (node (lf 20669825044) (lf 974947) (lf 126456722931776) (lf 138002266783818))) (node (node (node (lf 113261375897744) (lf 7969687071156861091852) (lf 113261375897744) (lf 113261375897744)) (lf 1026937276495052932) (lf 3162383) (lf 137999715434504)) (node (node (lf 18143888236557) (lf 12348932176) (lf 18143888236557) (lf 18143888236557)) (lf 46734814781461) (lf 3457381) (lf 1103472078725873686)) (node (lf 88859811120685952352403462) (lf 1843297) (lf 119858310889516) (lf 138001058660388)) (node (lf 105015642742935) (lf 9224480056518695862450) (lf 123158724870216) (lf 1103490773510832196)))) (node (node (node (node (lf 1597587) (lf 138003608354910) (lf 1597587) (lf 1597587)) (lf 4362592311) (lf 206716307161176) (lf 123159932829786)) (node (node (lf 1220629) (lf 828753601236353050) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 3162407) (lf 16845225992)) (node (lf 4228112411) (lf 136903762026697) (lf 3416479) (lf 137998776516630)) (node (lf 103915460059277) (lf 15369789637) (lf 8265042165009354391606) (lf 1130511269750145062))) (node (node (node (lf 13221798021) (lf 122058139484168) (lf 13221798021) (lf 13221798021)) (lf 21475369022) (lf 2089087) (lf 139652204838996)) (node (node (lf 12282159251) (lf 8191246171619522560036) (lf 12282159251) (lf 12282159251)) (lf 5436465227) (lf 3391803) (lf 1103490769752735756)) (node (lf 10625756967207516225552) (lf 1810525) (lf 109961632350236) (lf 134700509823002)) (node (lf 12819226791) (lf 2040009) (lf 9371954895824997842998) (lf 1130514568553513002))) (node (node (node (lf 85771571798148) (lf 6272559594774731063308) (lf 85771571798148) (lf 85771571798148)) (lf 15235342531) (lf 3547567) (lf 9371954915616207143002)) (node (node (lf 6107144219) (lf 855777395071238186) (lf 6107144219) (lf 6107144219)) (lf 1513262256791076880) (lf 3211601) (lf 1103486372243030036)) (node (lf 368677) (lf 123710025195727) (lf 8412535047308448284716) (lf 138001997414432)) (node (lf 1396180759832092710) (lf 2007267) (lf 123158187999296) (lf 134705074077790))) (node (node (node (lf 5435957261) (lf 828753600296828940) (lf 5435957261) (lf 5435957261)) (lf 98531217785703672605851654) (lf 3293455) (lf 138000118136840)) (node (node (lf 103914386186389) (lf 972881979022901310) (lf 103914386186389) (lf 103914386186389)) (lf 119311307530389) (lf 3309935) (lf 1103475377260806166)) (node (lf 126456052375714) (lf 53332287299617) (lf 139649520484396) (lf 1130512369127571492)) (node (lf 9076653869361651925142) (lf 2023543) (lf 9371954905720602493000) (lf 134703328641092)))) (node (node (node (node (lf 872488965) (lf 693635708220506120) (lf 872488965) (lf 872488965)) (lf 69823350956087) (lf 16711884985) (lf 125359358771296)) (node (node (lf 117108525670547) (lf 91264834125856) (lf 117108525670547) (lf 117108525670547)) (lf 13490512069) (lf 3408169) (lf 1130485979237498892)) (node (lf 6375858207) (lf 16711950553) (lf 3441023) (lf 1130493676758532122)) (node (lf 1433647) (lf 61029808136231) (lf 1490998) (lf 137999850012710))) (node (node (node (lf 319495) (lf 891820483057057800) (lf 319495) (lf 319495)) (lf 12953559225) (lf 1720444884563509310) (lf 9372062998708729348180)) (node (node (lf 14563860629) (lf 828755801064947750) (lf 14563860629) (lf 14563860629)) (lf 5302214727) (lf 3522881) (lf 137998105182220)) (node (lf 2886000675) (lf 6510321749) (lf 123155772080156) (lf 137999044952090)) (node (lf 1417361) (lf 893029) (lf 7822320312737077985344) (lf 1130525563669954602))) (node (node (node (lf 647215) (lf 7305577262904345001996) (lf 647215) (lf 647215)) (lf 11953868501719538221060) (lf 3227913) (lf 137998104625160)) (node (node (lf 120407060603027) (lf 972885284000301124) (lf 120407060603027) (lf 120407060603027)) (lf 6107603027) (lf 3391829) (lf 1130514567077117972)) (node (lf 125905692565637) (lf 140202833862815) (lf 8265006130714777223212) (lf 138003608223776)) (node (lf 101717107957911) (lf 2023651) (lf 119860189937736) (lf 1130511271360757822))) (node (node (node (lf 1187981) (lf 693635711844433940) (lf 1187981) (lf 1187981)) (lf 1035941177416278210) (lf 3227927) (lf 138001460477960)) (node (node (lf 121506572181645) (lf 891820483728162884) (lf 121506572181645) (lf 121506572181645)) (lf 121510330671253) (lf 3391859) (lf 1103486372377247766)) (node (lf 19864535076) (lf 15101313244) (lf 136350985551916) (lf 137999715794980)) (node (lf 12953526455) (lf 8523800679) (lf 119860995244116) (lf 1130525565549002822))))))
set_option maxRecDepth 524288 in
private def p17744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184237850f091a27ce10b813092eb270c0e98069007627cc1de8179073a0ea44ba87b493e7074c034803b02f20e744ba83a9100527c6146827692830e740ba493b86ea0b62364c1b502d61bd44e186f900d6109438b83bd055e1c2a0b5c125024606d4085803b084a05ac37687010e2601e40d389f11282018434f846f003e143c232817d0de2277437c86c901ce03ac0c180488b6f0b2449d416b824605f44fb803b02fa1d74085812513e606d409183e707ba05ac0fe85b713da13d44f989f98902042c01d80b08b6f10ac211874313f210ac21187850f1216dc3bf49f993ba1efc3e187bb0b6f0dfc21c83750b6d1d0e3a589dd0e851d7603c807b0eb927be085803b084a02ac098808113dd27ce09189f303aa05f44fbc77313ba1eb403589f5884a1fb41de82af0fc527ce0da89410d3e007c092871313e2048c38081a70dda01e4085803b00d20184237850f091a119403184250d92039c0758131009208d40c681c28d9306d4376808b0d9203cc0254941836a049438989f102461c040d386ed00f2042c01d806108de143c246896b02fa1bc44a0898493e3109416082c50e16247438449ef81d6039a4d9c1230ea601e409287eb021601ac01d8061058225dc3f1494181d606d408586f10dda25044d949ed834204fc23a849b00c205bc1e3893b102d2546211895092b300340308959089527ae0f189b693bb050c4ee44cd897213324f4c19f13ce1e340d287a693cf06540c34997932e1e9a4f2c98100c11a4e03082d90d2611ba4f1c0790e8d278603f81c293bf03ac07789850d6127760c981888fbb05043ee49db807601cc024804513b325b423449d7810e02aa4eac423024606c411749d3925e022c08449d1843608da4e7c1b507ce0f74062899103ed12de28b84b6939b00ec03c810f026202ac4b284909397137425c846c9393092c13e49c78e3e271603f819b0385261603f819b1309270e0a481b3031527061b78364937f06bc0b949bd882a26ee21485050a2e1452250c4fb094124f6030893d008926e60d78936936710b4215806900c626cc0e149b7884608f411549b587f210524d9c19b021126c61d4817889c7145c2714951824625424d7c47700c126b639681b50e0126ae0ff8240935306d439444df8a2e137a4d3c2b30fc526963f182c30fd9268e0c48187002a01a449741b5824206d24b5c42512d52686212801f00421acc36c896b811603d4073451b8a3a146c28347358e4e0ef439a436986d2199a059c03d0f7e25ac08e80b2932b0b141608994933f108c09381e3046526460458942889f2644374810d0dd90f2e227803f08ea126c03083cb02dd267621287b7123a1ed24cdc5010931266605586f892db140422f444d889a25b24cbc42505860b1c4cac79b123a1e624c9c03d12c112d628e84b49323043c08a871a931f1e6c1cf87f8931b1444233498b884a1c8c39a839f123a1cca22cc459087d262622c8506930f1ff44c18810930b00bc02a4983859e25ca4c0c46f0a1e11924bfc2c3058e1fe2229c4cd00c2114c23c497d889a25ee239806092f314042644977884a0aba4bac24904f525ce212842306d925c600a818a92df24743ff496d88fe02aa4b5c081010e250c3934969810e25824b3c96300c125864b0806092cb140423f496388fe14042394961889e11d24a7c50f08f5252e01e894a927b24f422d47dd836e07840b94185830a1b1c3ee4941846a04c2363c423047a07841154185830a1e243d3817d0d2d113e2278481015506160c2819b129d127611a81d30455125e08a80aa8893143c24b41858d8e1d8c03a84490f86127409581270246205c38b873f007a24ec4a08947030a018224ec1b108461274117495f8a221222224c6c7129e1d8c03a89410362063421284230326062c3c48015003200a44a1873f01de01242328449090e1274117806b0256049c15988170e2e202c043832701b92576166836c92b7143c26249598a2211c24a7c94f0fb9255e2468132928f021c01e894692ab108c117806f046a0ad40988061127a12324a9c42501c925460d88232929f108c0d8823d045e253603181c29297021c4a4c061128f11cc4a2c44d08fe02b24a1c123125d24fe23d850f08b5127611e87dc88a3114424e41b5884a24fa0b4c1b5030d058e0b1801102d125060858425021a043c39f8717127f0234074493d8a1e11ba49dc425058a0b0449cc803123a202a49bc14102e5242e4858412926b092c1404933802600640b04931887a116628d84590a27144c214492f884a03a2116c2cf06d908ae1168069045512ce035822e88af115c259414d829605341f7450787f210fa25ec505094f145c25344558a0e115425e8236925b112426a82d4840310241f88201084124ae0a3801a9253100421f44af8a3a12ba493c12f0471249605081048a33146c28e84a4895310a428c84a89247108c2028442838307040dd806e9243083c21a491f801e005c134491d8596094c159491b80c6019c1b34919859e04a41b3491789ea1202276c42909da14662848518828f05140a383ee922b0b2c13e4913859a0aca488c2b705ad243e1f8840508411a4e28784d486d31a1c193869286cb0da40358364921b10a411b85150a2e12ea485c5030baf147428d441787fa105a171c2e305ca006a2e0c5c10626175a0bfc16d02fd) (ReplayFast.packedGroup 6 0xaa63d381a70fd904de001812700d204dc3d387ed05521f0c0c5814302fa1e22154c16b04121cfa09bc003024e04dc0b582a90f461fac39e848b0d6308243df454992de2022245c06903160b260a1817d0f090aa6164875d02d6042c035803b084a0aa4391848b0e4e1cd403083bd123a0acc239898b0e66090c12685010e6213244f8448b82d6117e4ee817d0e3d0aa622f82a90e8e05f43a142a985921d74085803b00c211cc28084c908be122c23a84f509ca11bc28784650006049c0b580690d621b2421c8549064e1edc0c389e7031a0aa435d46c980d21eb40c389e7031a0aa4359454982160d541ba87bb02d601a4216842b084a108c4f389dd020e1524077817d0d4d1ac6216842b084a108c3c9879b0f1a10e419389e7020e1aac0778548891701ac034803b084a0a9c1598019048609340c587b10f1a122c4ce445f8006049c0358425055e117a245c39f13e1117e104821d877a1f8a001c00300d21bd410e86f90316050c0be86f0843b000c38b8003043a0ef43854137800605ac09581290e021ba437a817d0de2277410486f88007000c09b845f00061d4c00184ff0ebe04dc0b5871b021600ec0be874f0e86122c4db44ff82561d4a245c1d30eba06843b182c912d111ee28b84ff07a5117e0b5871b02fa08243a1421986de0b6209bc7470007086422f8003026e074c4db8790826f086422f800302561e8c0b5872300f2042c01d89d708f6143c246813706ea1e7a235c24b05fa09a2001c00303a604ac4db87d908d605f43b7446b82d61ca403c810b00d600ec4ee87ab128e068403082c112ee1f3a001c16b08d61ca411e800288d7021c4e680eb01de000c0be823d0d6226143b7445f843201e40b5810b0076117c235872d010e275c4e6847b01d603bc28787590d66116c022898500461dca235c45f08d6086403c8069034e05f424581870d92021c4e680eb01de082435689850ed51b260b58069030e042c01d8727027e1ce439f82bd077a01844c58473133605ba245c46b08be06f4001445f8432117c235c79308d61aac0b5872300d208244f3878c88d705ac391821900f2042c03480ef0262124c10484f50f1a11ac0c3818d003e012222fc16b00f2042c01d81d50e5a021c22f80eb02622514248445f83aa117a10cc423046a08640e9822b09160754364845f8eb205ac054812d084a108c368836506de117a368c063003a007c02b86b288bf05ac3968079021600ec022845f0a021244099806301da03bc36c83c70d651b2621181d30456075403c810b01d61b4409984910a02117c36487598fce0a1c0358291052e1f844e487de8da305ac21181d3045602a4096842513811b26216842b02d6041c21181d30456075439680a9025a0d4403c803b008a008c364449b938204ca245c235084608640e9822b042e1e4a1e3c02d00ad086611a807902d6042c031806900760864001872313ae11ec240850f09ea119423a899700c20f1c3b38023038627a40c6849b0d550f1e0b58723046a01e40318069130a070c355818d0553007c24d400382d601ac212800302fa1c7c4ee873f055e1cd2001c03b0216275c24084f508f6143c23282a9091601e40318069007605f40e1818d00060f1c0d486c2800701a409c800303161ab424dc0ef00910f1e23a810b00c2126c0b783c70d871f0c4ee8788891700ec08589d7090213d424d847500f204fc0d0806102de27b41e3820902561fb2154c079021601a401d86c313ae120427a8475093605f44f389c50ed604fc0d0806102de0f1c3c44219846a0864216842b02d6041c01d810b0d86275c0be847f0a02122c04380eb0552037419386c980d2279c4e287850ed604ac10487728d8705ac034817d138d0aa6216842b02d6041c034817d043a27143bd421d80d625da10cc16b01d601e4085806b00761094391808713ae120423f84f50a0211d424580dd04320abc3cd421982160c9c3d1812b0f260864154806082d701a4212812502d61b2410e86c313c61e8c36887970f1a268c0c5818d002a039c07589f913ce13d4355846b00911b0e36185b71386048c085803b0eb21eb43a58079132a25ac0304995938627ea3acc123021600ec3ae875912d70874364810b007611cc280847f01611d6603086e3834627f2361c9c3043a1b2409281230216018c034803b084a1fac3af87bf00f2068c3ac806108de11cc287850108ca123423f89ef015608d404080010106039c37181c301d625ac0c680490d851d660928425091e202448e87ff05722042247c2c3102d087610e812503a605ac3d189c30f7e01ac034842502e600641598817077a202210ec16b0246042c034803b084a1d644f187930e8e265436887970f1a268c0c5818d002a039c075821d0a22119c02489e70d550876238848f00c20874098479782d62654091879313c6042c01d81a300c211cc28084c90f2e26ce3cd83bd0f4d1b4600f80210d5625ac368479782d62654035803b084a247415987990486093413a828d0f2d265621289948eb316dc4e181230eb21324280847313ee1eb44d989fd834a1fb24fbc7590992140423989c3021600ec4fb874b00f201844fdc1ab0f8527de3ac84c90a0211cc085803b034625d63ae80608eb325d44e181d30246042c0358069007610940b980150032039c15980eb0eb21f8c3db80790346)) (q (ReplayFast.packedGroup 6 0x143c23287850d71035601d806108e21444225846f0a1e1194353802302fa1e6c355824901a91a9e2388511089611bc287846500761dec3538249003e035606a80488d8706ac08b803b00c211cc28084c90006109421187b70f1a1b0c116c22d0f691b0e1cf86d50f7505ae4c186ba825b1f0c4e187a702fa1b0a059c0b302d6082409687ea82d702cc3df81ad02d504d60d689e6825b000c21181b10da208ba06ac0d5001902ce3ae85b7016604b43ab8209026a1d9a06dc42501b504d608c81a501ae04d43f386c70fa504d60d7803b00c211bc287848d084a2474001813500761d6603084730a0213243ac40db81b61bc23abc12d0f2e1d742db811901661f643b381a500760184239850109321324212812d123a1ec43ab47ed92761d1a3d8c425123a000c21187b10f971f84117823d0f951d5e3f687fc826b04d41ba87568fdb0694001803b08461e7c3f3813f073e08cc0e9816e826b108c3f0822f046a04d43ab47d9841202ca3e7c07b10291ec601d87598522109413a80db84860ac2059c0030846036c05989c30f5a06dc119822f03a607bc11a86f90e96021c06b89cc816702cc0d680b3025a10943ac4767830a1fb2059c0db0b6e046401d87c30f1a1eb40d487b10ece25f405947b1825a1e5e2128796816711fc00184230466074c05986f9133e1eaa06dc12d084a036c3cbc06d055d036e096876701b61c9e4e185b7023200ec3b1806108ee139c27b87c308720f341ce84250e4e05d23b3c07300f61eec4f386be81b7109409687670eb2036a3c2c01f0099036e21c85b702320854154803b00c211dc27384f701b61e341cf83cc8ecf10943e1875983161c9e00c82b08e37018423b870589ce13dc1e6412d864e04b40d687b7041206c43f1412d864e04b43db8003084608243f1822f047a1f3a36ac2b70076092436a46f180761b5614882768da308f43ec416b938605aa164c7b7025b270c096416b83160b243d1412d83161e6c0a180d382fa1dea001c75d02d6109406980030e6624743c240038006034c096812b084a1bc2244c0050089000e00180d3025a04ac371812913861b44244412d8006270c09686e3030a0694247c6c70f5504b600180d3091e04b44e1810b0076018436a86c7030a1c6c3828425123a0ef43e7471b81a61f2a382c00313861eaa36ac10b084a1b54378c209043b1f843f6891d04391b5623a84f509ca1eb43a587bf0f8610e41aa83750f7511e623c806089371c4c193870a825b034c0018425025a04ac371849b0de21b5448e820913491b5609580d30006270c36a46f193861b42371c6e313861d8c3d6449b821600ec030812d01ae1bc4237850f091a04ac08584250846082424d87528de311cc280847f08de143c246812b0006270c3d687670e951b563da82090fc11b464ce82c30f8512763b187588913000c4e1810b00760184239850108fe034c03487b50df2275c0e989b0825b034c0b580031386042c01d842301b6123c244812d030a0694030846f08e6143c280848d08fe035c3688713093a1d7a368c0031386034c06d816b091204b40c281a5091e042c21283270da224744a5870a8da3034c085894b0e11122600180d31386036c09382090911123e21285b70ffe123c36844ff884a24e2244c4250fc21fac48e83270fc5036e4ce83270f7d034e0b580031386042c01d871b01a61cfc3938797034a0182069c0d312821b5438d816b0006270c085803b01b6122403087b1084a108c0968945030912264a086d50006042c23885110912037404386f10e01036e06989410daa1c6c00189c3021600ec06d84ff00c21c143d8c12b0eb327f43d647058006270c0b5810b00d600ec212812d030a069437c87bf064e1e243db8481056613d4121824d099609d414687b089ff1b540858425084611bc287848d0e0a126c27f470588e6140423f846f0a1e12344a0800302d6042c01d8423025a1b1c3a78705093b04c424e89d68e0b250438d800300d601a42128713064e1c2c1598759049a1c124a0c6d50006270c09387ad0fda087400189c30e36042c01d86d50fda1eb40d2806100d601a421286c985661d6412687de81a7035c06986c9030a10942118941128b0f2432249418d92049c00186c70e36042c01d806108e6140423f87890df91b2607586d50e36000c4e1810b00761eb43f68753034a03bc03086b308e22614288877308961b2236ac71b0006270c085803b0ec6018436a87978e36000c0b5806b00d210943c282b30eb2093439846d58006270c38d810b00761d8c030847509ea1394239850108fe11bc287848d0daa08243e187bb0e961e5c3b387bf08720dd41aa47978daa000c4e1871b021600ec3b1806108e6140423f846f0a1e123403584250e961d9c3df8327055e1eda36ac00313861e5c104874b01da1b523cbc20901d6000c4e180630e9603bc1e386ac8f1300ec05647858006270c0b5876b8e6a1cfa3b3c16b0006270c393810b007604a437c89f313ad1d8e0d189fa8eb311cc28084c90486006401d828d128209da3a1c1d302e51c6e16382b910291a4e1ba86928deb270416c46f18d8e1bf236cc96d09b11b4648e88088d93000c4e187ad00d600ec2128023027a003412183bd134d1aee4bf8803057e202a245c46f00c104de1d681628007000c093813705530aa40d481ab0f25) (ReplayFast.packedGroup 6 0xb241aa806108e6140423f89b300760e7c38b83c983aa02aa164c27307ba0f941d5807b056a01b401d842301a6202c3cd82c907921c2a1e5c273084a000c074801705620b421e4c13f03aa0f2c2dd43558f860e7c3c6422d88461f0c3c686f9087207542dd40db80f60ad4005803b0e7e06ac06d89c30e6a0b3408c875881b7002c39f8723045a1cd416680da845b002c22f40db80161cfc391839f04e606ac03d82b500760464168806108e6140426480da843b254c074808b00de01fc084416b92b6116a08fc00b00061094396811f0f5904c60058003084a1ccc3da811f92e203a208cc11b023e1c4c0da873c81a700ec22986d48017034c00580790261034e005807300f61f9c10486be816710942a4400b8016270c05982b5045a04643b382c301a504662db80030d62260c23340d392ee201a059c00b035e000c08c816b0016000c21181af0466074c0598185043a05ac0058003084606bc11981ef01a61c3a10ec4250846021c32283c9132505ae06987e70412034c00589c30f75034e00581af0006034c08cc11702d5034e08c800b0006108c0d7822f01a6070208cc0d30016000c1aa811908de1fac4c187e0823300ec00583550dc601844e18425023208721aac0d30016270c1aa847113ea1eb2238c00b08df270c001842508460db4358435581a6002c0d789c30076109424e806102321eb43b383bd0d921f8a08cc47509ea139400589c301660d5426340d3801606bc4e180030846034c10a82330d8e05ac0e981ef030a00ec3d581a500c211cc280847f13ae1bf2069c11908de045c06982cf0fc111be08c800b13861094237821d843a1eb2237c00b1386127401d806108ea13d427281190166131c23782090f7e0b3c3da446f93860d5621c835504120dd43a541198016000c2378117022a0464380446f8016270c24e80b30076018423b84710a22134423787eb059a1f8c246c249055511be00589c3093a00ec03084770412270c3df846f0a1e13543684477852202cc01d806108e614042648477091a1d9a08cc1190f891236212842304f20f14322447784e60d441688209001606bc393411983ca26fc00a80ba81a7045c08c87ea8017000c00580d308ee06142db82c7130d11de15a82b912e611da098c003084606c4117823d0e9d034e0058003084606c4117823d01a604343a740d3801606140d88003084608bc11e87910006108c00581b1045e08f411a803b03520184237817d0a1e1d3c3b7848d13be04c2005c00b01a61f9a233c425056a0abc35d40d380161e7c10487bb13ba05f43bf400b8016034c15a86f481a7034c3c9800b00061094211836d01660b3c16687e10ece1f8c1cf824908ce1b52069c0d3045b0ae415e82b709fd034e0058003084a108c069836c825b06b403740d580760a4424740d3822e002c01d82cf05520184237850f09aa034c116879881a70b3c16686ab0412045c01d806108e61404264812d0d860e7c4ee86d501a5002e059803b084a035423b800b0fd61e4c3f08119123a1f8c154806108e214442688499055511de21282bb056e1522005c00b01aa000c1548747084a247408b803b00c21d4c3b9820908e2144426880b308ee04b23b9c287048609f23a9c777041211c428884d10166000c35982ab13391d1e10487b50d6706b40c386ad837e01ba005c0d5016600ec212806d056a002c3f587e1023224743f182a90ece018423784710a1e144423284d10556001435683bd0f591ab609a81870d5a1aca24cc425123a1f8c12182470fbe05f43b9829f073200dc135400b856a0354059803b084a045c154806108e214442688753123a131c0058477884a108c23b84390c3911de15588088017035401d80b3056a045c1548061098e1d4c23a84f509ca1d1c3bd828708ee139c27b84730a021264121800b05020e740b7822107991d1e08b82b50f461e9c21c835506ea1d1a3bdc46f0a1e135415a82d48eef11bc287845b09111d4e35587988d5b063402646ab84121ed40be89dd0eed035601d82b90522035415486ab0fd6046403084730a02132424746ab85520ae401d811700c211cc28084c908de143c26a845b098e0a4415c84890de20e7c3f687a2898f0824096448f84e609d413c82430492035c4c7880a81ab0a4415c803b01aa1fac3c981190ece0aa41cf806108e61404264827888cf131c28884d10555035615c82730076045c154875905a102ce3ae80b3084a108c00180d506d905ae0688423021a113c3a980d983de08ca06bc42505650356001842300da05ac05982cf0f96000c211806d02d603543f3822f047a1f4a06ac2b502d602cc3b380d5034a00ec06c806108de143c26a822c81ab05ac06a89c3091e1eb206ac16b01660ad403680030846036406b846701aa04d43d6822f047a1eaa06ac16b01661d9c16682b50d5a1aac0d480d488cf007c02584670a22135c1164757835e01ba35fc6bf026a1eea0b5c75d02d51ae614b82d28d4f0b3c4014489807612220b5c20902d508b621284230d7105ae059816b084a108c001895c82d702cc001816b025a06ac08b80b3000600ec212842300c211bc28784d50d4e270c11686d19386109421186d08deb000c4b946d18f761ae614886f48d4f04b40d5811701661b0c06ac03b00c202cc00181ad13ba04d40c3818b031a04e406a898308de))) (q (q (ReplayFast.packedGroup 6 0x12fe24d8044897301fc017819b00b112c61228274895b022405d44a3859e0a0a24ec24b059e09f224dc45d131a012a235c03508d512660e584a7097608da24bc3770265124e14f827c891f092c134448b803209aa243c24b050912061ce828484a3092c136424f84a2093c1f7447f927e0d520fdc2bd05a907ce0f983e303f5034e15f80d288ef01ec35c4475857624ea239c5c10bb108d6087823488e3043c3c4446f85721bc2233c03302c1011601d804484ef010413b4275808209d213dc04104f509e6020827882df00fc0b740ad807a02b2057c03d015d02c601e80b0815700f4055445f8a1212c21e4c5170791114e287848a86d3143c1b4444f8a1e13ca226c50f099d112e26084be888f1304256444589d613a2221c4fb09dd0e6e28e839a888312e427c442989721372210c4e709ed0f4e27a8492801b144400643cb8a22130a1e4c51508510e6e27e83d2801b112c0064369888e00321aac087007a125a19ac34f12490cce21184428663108c220430988461112181c3f506050c1e2128332860b109419a4301884a0cc2164c3f307350b0e1fa8308854f0fd4182421d87ea0c020c8c3f5060d05a61f8842080530a9c014413584a62452001c0030d1d047e0c88103895613ec2514101820610cc08040d589aa0b5a014c00b07ce0f7408f80db01aa002c0d88423047a08bc09589eb089e08744ee813502d2063400186670cd60da4337865f010e00a407780750092037423282a98a1e121a06ac00b13d6035400589eb0362108c11e822f02561ba424d86ed085a10ac2128135020e1a7c077853c846b020c05541b5802e09ba005c00b00061a1c34b8003138606d206dc0030cf5002e00580da81670ddc169400b8016000c33986870cd600fc0d381110d2e0b0c1de86771346277409a818d0cde197c03a8029016508ce0a08166845b02dc04a400b8262002c4e1821d80061a5c0dac3bd0ced061649684c48263000c343406188ea018208cc31d0705036e001867e8017000c33380030cfe002c0d68187031a04d44ee811700061a1c0018697058619cc01f80030ce61a2c337865f034e00a403b80b393ca0132005c00b0ed6000c104867e801719dc001c423000602cc0058119036e08bc119823503a607bc098844f01b60b3410e40db884a000c074808112a603ac0da800b01b6273408e875e81b71bb40898712801702cc3ae81190006108c0db823303de074c117823513861094005895301d2036c0758081079606940c24131816604640018423036e08cc0f089c30592000c0598423139e08ca06dc425000603a4040801512a603ac0598423036e08cc0f7803b043a019c15a895500c2036c376400b816604640018423036e08cc0f0800b0e51047e0da89d512a208f40fc41198166002c00183e707ba108c0d8822f046608f44d481f881b700ec239850108fe1d0c05540d588a61c5a059c00b000600ec21280b30e5a26b43b380e91342005c06a81a5077a1f8c48e82b30fc20ad4166875d0fce1fac148811d12790356059811f035a1eb2059c003084a036c05989c3035e087415782c88167036c0058003084a0354059891d05661ccc00b80e88167035415480db000610941f383dd084604c40da821d03fa0db40d681b50016108c08c822d06aa2674059879b0e1610e40ea8183037215621aac425000603a404081b500760b0c1de878d0df20754055848109ea11d403080790e9508b60058119084a000c0748081036a00ec40b845f0b6e120427a84750f9e0182098c0030d660b2206ac0db00061094211836d0552036c00580030076109408c80d5054e0acc00b8243049a24bc398873f13160a34163827709921404239897481ab0f741f2827307560aa406d800307ce108c35d80d5079206d410e81fd035a04c41aa83bd131e08b44044355884a000c0748081036a002c08c87170f4e07543e7899281ab09cc35d800b02320aa406d803b00f6018423985010992035210ec42d0856109410e42c980161daa06dc00b01b60d5408c82c913861d8c1e481b5084a000c074801501020ad44df81d30eba264c38743cb8df227343a543c980161ce2164c00b01b60d5408c806d0006109415482c90e7206d407480150102062c1e4891d0ff90f263ae83c886ab01b40058003084a20541668739100e03a41de801503161eea164c3dd07ca09cc1d580db084620543cf8811073e08b621c865282630f741f2827307561efc1aa822c81b70ad4036800b000600ec212807b01b604c408c83cb13861d8c16481b501d20054040817508ce24743848061137e11cc0e9844c88cf0ea416843cb8016036c098811905520f2a098c06d00061a9c4c182cd02620ef43fc43cb80f60ad403680030076109416481b501d20054040818b079224743cc870903aa25821e4c2b500760f2c03084730a0211fc22f83bd0f360f24385445f80761c5c1e487a687970ad401d878d0df20754030896313310b2603d82b500da002c01d84250e661cfc48e873513ba04d40c3871f0d42063403080231302013206dc06d0006109406d81b501d20054045818b0ec60b240ba839d07960b3422f829100f60ad401d80d30dbe008449e43cb8796036a164c06d084a000c0748015031602040da83e707ba07f41e582cd0592117e08d87170e16114e1de86f885931d8c03d82b50076) (ReplayFast.packedGroup 6 0xd5e1ab8304914b22ac45c83bd1179228e30d833b0c0d179612e85e48c070cfc30147c5888e14343e24895857a069403044958852125228dc3f90a35195e1df87b089430b7c1fe84a08c7709742f046398cae18ea2b1c33f067218e2270c3c50ac50f2e0ad83cb09c10e860b683a08d5b1ab40e541d9895e0762446c2570509220e16682ae90fb0b3415644e38bde1ec2194c4e306511fb61a883088fcf1f9c3f648798782154a318c3c10ad517c6008801904d117be1e0856e86530b7c19445ed878215c22aec3530ab9047e08f81ca8ba718ec18985ec8b6b16d4186859a8b7f174c18985be8b5316a418885968bd317bc2f885e90c6917be31885ef0c9516ee1fc83fd07f616ea3acc01900260e343ac487590ea23e41bb88a690eb0dcc1b888a290df229447b837511f521b6036836690470f042bb4821862617ca40fc3c10ae91f2e05081088deb1f2c10f86f4903b055c0e5481b849a0ac240bc3fb09dd205635389b490230284161480b8c360ce4311480986a6192a3c6c34f0f19201e0ab858690070fe41fd862c8fff0c6418147ed8fda17fa3fec2b1037a096222ac45508291fe610f84988fdb0ce430047eb861e18321d5c1730755187619d861c8fcf0cec19f86168caf0cec19f86568bdf0c442f744178d4e105a3f1c4050661096600c801304b11f86036806703851f7e04b82f284b3096412687588fb30b241da82688a731f6429c83410c011f6619f83430a7d1ac635581ce85e70bcc35847d5877e187a3e9c439046d1f3e04c813089db1034184439384a60b2c156438987120efc27683928f97100410f843c8f8b0ff420a47bb87160fec23d87ba897b073425e89b48a33146421e47c38242023407147bf8d4e10623ddc505082917a618985e882cf004c0b3440b8816033228dc51b08251ede1e485051369197e01e865e8f6b101418445f1861a0c3c2f847b187f213ba3d6c9bb08311eae10387d48ee701ec3b944c380f2130a265c07b09951e9e03c813281a701ec06947a380ee012a024c027009112fe03b84be88eb01f423a479f803e276a3bfc14b0efd059601b816485570adc155479b824a1d7202ac07f00a91cfe013873e81b3049c06c4799843e24a211ac03d04690cb6092832c8ecf0e8c3b34797859e0a723c9c2e10f1b02840c845c1844a1b420acc159078617023c4c1af02f11e1600a800f02cd1dfe0ee81768ef705040bb44ad927e0112205c4ad019d04fe09f840a8eef00cc053474f86760d0c29e46878e9e1a1c44a432d81260cb23b9c29b016505960c98399028605923b7c2e1060d10ee1fc843a8557091c15544c3822a130c1aa452582ae056c2924271869a09c23b5c12704611d9e1ef83d707ca0fa40a681af02e901560ca803100a91d8e043811512b10bc619d82df05e110ee485843a8ebf115420c473582661cd424a475d865e038a3acc16105911cf61e6823d0e791d4e17483ee8e9f03cc076886e8e97000c21a40ad823a02b23a3c21b0e511cfe079807500951cf621b82308e730fa40c8473588520b5a1bec35106f91cce14888ec8e630a6c471472d852e1fba394c51b136904c634581cc81ab114c06a4029805204c2358c6b103991c9e1d6826c8e4705f4458471f8522240a250c4130736140a0c0c4ab0942060238bc389077e0e4a389c28d11b91c3e1f984348a0f086c283470b85c20d1c06181908e13056c0e546b38d661062380c70110422064077881e8e031c0440e80f110451c0607980ed10351bf641886f985220a5c46d4277848a09da1e5c6ab0395097e1e5825e8deb08dc378c44b0a411bb60c981c28dd30d2421a469f88621a7a265c46109960a4424482748dc70d3c10e40d9836e036236fc24d05651b462068332865b0cb407446c9865e2472205c1a102dd0f46205833085e70f4417946c7869a0dfa0dac00f03691b0e10f82388d7f0c6c0b446bb863e05a235cc88310fa03bc42c46b38a0a129c0e646b1888e143420946ad87261aae22184aa895312a40e546a78a0a1a8625381ca89c30e241c942f385e6073422384e08d3f13940ce468b888e1a2a194c35306511a5e00f804513b21e12347c0f301da21b2345c50d08291a1e07888748a27223444c80f110f112d60d9814902e9082e0d7867e82a30f040c18513096a082a0a7c14f02a20fba33fc14102e90da601f813b06d119ee16084528a37146c281416b82d609d233bc01f009519ce0d882288cdf1b6416a466b807a2522333c121011a02ea28ec2cb0a39197e08789670161191603f80588b830e1c1c945b7869608722acc08b01c10d5e1ab82ac8a930b8410e451d84a609fa28bc425086914561f88271842210d2133c267002609c2288c03704e1143e1f284348a1300c412682688a030d1c170830289ff0b840c844fd87f2104a27dc38f071a006a27cc2e1060113de0dc86ac89eb028418144f381860412277c9bb082513ae0078160853b092c14e827c89d300c402b44e78066059a232c027007a01d40248235129e1192024c0f3009113961f9816689bb0d340844277804a0a3413b816b82d6011226ac121011a0382026c07700560132268c03100b1133e1a7843484af095c12a83ee8993093c13444c7857a23aa11fc23f086912fe00f8297097d131614d804505b3118c21482d88987253c4ab44c1824e06c411e81e30451)) (q (ReplayFast.packedGroup 6 0x28428040e98bd20762017c02f03b20c2c07e80e910220412074c02f03b20964082826504c6076400180f7061603a400a85f681ef028408040e9861603dc0744259805e076407e80030f9604162df87e7020a0ac20ecc2c3005e000c17284fd0a0a12dc12c855b097a07640a842e58aea174410d815709310b0e2c785768563207c40589d1079212ea12cc58509f908be303833f0c45076606880970201054610d820c8283201c0e54121835a061a08bc43513a6041a084c259055903f61a7834d0bd203f2082c5d3022e041207ec34d005e0d3c1a48337075a158c1b5821b01f9011e034894c805f000c023834d037a00ba023c003008e06f41a7802e805700ac3d1402f87e6083c21a83e5028200bc1644047841e000c1f98151008e10d40de802f841e041c084802f08cd03a6063812101d1062609180e882c30054275415d90f6212c48284bf12110546107800307e6011c21a83e5059205060838109005e022c4c880350016093400d41058bda1eda06bc2b1071a0934164404786920cdc10781bd008e090410a81050ba6050408b80d6820b166c07ec0fd020a035a023c5e9008d05062f687b70c45045e18786310f6d011e02381bd066e166a023c1ff008d0416394835309c5013e00880190fb1011e00181bd066e03f419b8349008e013c3d880d10c621f7c08040fd81fa188a027c047136a1ec42828631065217ba023c57502a208842d340038006083c1f9804f069e10d41f28047020a0b2206bc1510ae9013e001804701ae0d241a680ff009e04160de807f09a1013e1d682c9071a0e3c0de857b05620cdc0c48385009e22aa07ec5ed0f61013e0ff80a90182041408b85d301fa013c0ab830c809f174c2dd89b5009e07642814117822e055c2ba41178a2e18c42f784a110f104162f488a481fb03f411085ac81fb088402740d7841e0fcc21a83e501b60b24284823d0015011e00181bd022d00be00c8015084a03a44a1806b01ae002a001c003020a03f4023802f07da1e32023c34f07e6143c164402f80060d3c082802f008e057417280f505c60642023c02f000604140b08015028208bc172834f01ea03a40c882c3024604841f0804701890b9600180fd066908be1a7879281fb000c1a7810501fa08440c882c307c20fa41f682e5045e0b22173c8090c8508be017822f005e05840a08047018a07d405d80691389011e0238206809f16a418985928007013c1a6800301f30c2c1c140518252031a001c04f00a204141d683f300060b241f2838d117203e417383070c5e208c30e87ac860f0b9c1a88307103e19442ec88a3043611621a8c3510d8d000e028802f02c2006400143078b1a10ea173c3e9069a0d5c1834145905a05f4460411f83ea011e06081fc8007013c1a68051075a0fcc0178161002a05141738003005e058400a82e9008d000e1a688b901b6000c1ee8206808f00bc0b08155008e10b40a3837f07ee0d4408f42e7805e058400a8155069a011c21288b901fa0dfc1c1835106b60b9c06280bb087e05040a2802f045e07d2173c351084a00bc0b08141028a0554023820701820b9c0a3843f87ee047e21f85810d4e104c2ae83c1023d10fe21f87bf0bb110fe21f852108962742173c3e1045e07f2027c051009e045e0178644809f0414028811705ce0fcc164838f07d2138427988bd009e0ab403681c289c30d24212887d09c109fe167827e89c31384182455d8306164208bc051075a170c08b836b8b7e165c1b581570b0d0dae0ab855d0abd045e02885c300fe070c0d885e900da01a41b583230b8a192c30d81168b8b26d43a3850d08961f4c10d88fc8b8701442b1c5d30ac6166e41187ad0c5d08e610d823885cf01440828758822f086c47d4051820a0fcc108805111720f942cd40518bd2170c1c785fb00a6014406f801a80a317ec2e182b1071e0fac1f4805300a208441d683f3037217543b380ff01f60c8c140836505a2006c03780950b8a049c08b40df86920b9c06f84f310fa0c12279c349060e037c00d43dd87ba13cc0608943125e07f4034867e887f086c21f45fb871a170e082859b83360b222cbc8150ba1164e2c98597061e166a082c3ad0209103e20781c507dd163e0ab85c28ac7158c31c422f80b20194031822e8b1b26d42c2c505094e2072082c031020a19122bdc323019d15a618a838289c303e421a443b89c210ea28bc5bb09dd07160e28516861b15a42c2830d0af513863a384e08b0f161c2c784e10e8e0f142c6458f887615d22c3c5870b22163c41185fb102d04161cc81048a2f071c00d410584220fcc0828509049a0d3c28b82b08bab06e40ba80290869045e47688e911962364472883511e222640d4839f022e034a082c21107e617541a780a1086a002c4ea81048bab08440dc803107e609a400c8175005222e421a80ff069200c4134801902ea092c028863f06a20b4403783230ba918fe19185e906ca22ec468817d109517ee19f86088bef0d3c171801b013e0c0a2edc6a709f9174e2fd85f70ba5175606785c5840e02e406345c38f7e18ba2dac3ed03e916b62da85ac8b7f16fc2e285d5061a176a2dfc5bf06220c3c2e145fb8bf618fc186865a8bef0c4418785f691d7072412748bd86920c0230dc3530c3522e61a6843491570c8c063461d8c3a1822453c30b069a0e0a328c3ff0ca1) (ReplayFast.packedGroup 6 0x74c04d87810dde1c741aa891708c21df41f983f5053606d421f409b87e60fd40da8049037a0fc404a820703a6017404d808b0112003c0df80b5015a02bc397870306aa245c23084f308e102d603c807300ae1a8a057c1bd07e2025410381d300ba02240248081015a0a64238845b08c6253c21480af0dd61c3438a82bd0ee502b60de83f1012a081c0e9805d0186022c04480490e76120c388847f08e10256024809500f21d3204ac05d011201241f987850eda025427b82b5002e003c1f883f5019a1f44262826d0f8e02d414b8218812b017404483f30f0a1db402480150372025409587d7016e02b43e340b787e60fd40da40ad80920174044874d00f21bec04080b508b6253c05640b582d61f4204ac3d507b607dc0b9836880bb01741ed83d9016a02541f88125019610bc1fa837f064606e400a805d07b60f6405a809502460f540de83f1018a081c0fe83b102e90176065804907e61e1400a81b900ba02dc06081730eda0da60be878e80bb0fcc3c28049019613dc16d82b5002e003c02e877d0d9a008422882b507e60fc41fa826d0eea0a5c10c816a80bb02041f98049037213dc16d8357002e003c00a83f506d21314136805c8433118c21482190645017615a83f307e20ee4284805d08b611c40be816b05221e541d487ee80bb0fc41f983b9056a253c227817d0b1e01741d4879507570a5c2ee405d873a0f5c1ea83ab03a602ac02e811d02360f3428d859105221cb22c8c3f307e2056c2fc458f873a1fdc3d2827707522002284c39d0a120ea40be86f2898b012401182b508a30a1c337804486d301240118081019606e427b82db002e003c00a870d08a2116c4a784c505421fec056880f059a0ec4402817504920da43ce44c5856a00ec1f983f107ea09b43f983b910260e7413b87fb05960b3c1d48805101e1e7408e81a90cf511460248017001e0fcc1f883f508e205f4143879d04da0ee41d487f3051a1fea16dc07b00f21d6a065c35700920fcc3c28081037a1e0401182db03a602dc065871108a202ac48b84610906011403d880c8907012400b800f07e60fd4143826d0fea0a5c4064451823605f43f481e10f410b6e1f887aa827701ec26240498d1206f40078587016e198c0e983f30f0a19b4040801707e20fd43348049050e09b41dc810f01561a041ce869509060a242288683075219c40d4813b02dd012633481bd0b0e074c04080490112022c3318665022a02ac242842905b5161e1f882070cf10b6e03e82db06ee1a340618678809319a403e81bd037e06e42c38695057a012426b82d480931a54330801707b60f640c6898d009219740ca8675077a1a14166891300de0cbc05a80948b0f1984334869108ea13644b2867907e2081c0e980b7046a198a2c1c96d008916064e582d48aeb12d4105819c8ac7099c3f9455f8032004c34f4251806209422aec3f307ea099a21fc07b08e205ac3ba4275801209d2195c32b087d0046008801904d904661a68118895b1a1c2564519869a14622abc3f9126112f625e87988a9b068c4c9454980e61a5a290c0ef026506060c081ce8393006400b81c887970efc1e54427884e138a28cc4230869145e0ce807f00ad143e1a083c88a131c34383870300f609da12fc25f08b913d60ad854c89e3056c0ab858286af0d5c1f884f1061e184a278c60d085e03e21abc4f506ad115e22b84f086af0fd41f9863307e218d41df835689eb0fcc1fa815b0c6513ce14c829b0fe513ae03d816a84a30fcc1fa825089cf056c40a43a188060e82267c3f50422133a245c0110915138e0ad835689c305b40eb44cb87ea10941a38434894300d410e44998996126425044dd869e0642265c0f30941131e1f085b4897b1bc436144ad90ca22040778886894321c4076886a893303c4448449782b6055c2ab447180460112233c17902ea079c0a64459828e139a21fc2cd0dbd10ee00f804487ef0d2c2b443dd8032005c47543cf80fa125a1bcc87510dd06ce0a481b302e5094e165825305090dae3b3820b059102ce14780b286b7093443e435786a20f3c35643518d4e1052193c2b705a902161938896805f008404280ed00f20374017804482ef1dfc142888d0032079c0bb433586e6044c3d34329823a02aa186c3470edd0c1e10a87ec85cf01e411a802109590b961a784f485870d3c05087fe85631ce4164425988461c3a024c075009107661a38548831f102410186ba83070adc263416b852e0094022415f89960a4448b8471001200040b5415d8132073208bc12f06820de2083c0b703f103de07b85ca805f257c22e4003800600bc1088107069e1f2a083c3ad005e084400183f3022e041c0178211031d045e1a68117069218bc0af800301d60c8c2f4836505ce057208bc02f0422000c1f9818303b2041e45c84dd020e045c212809b031201ac157800a83b300bc1088183031f0fcc19185e90e95013e1c7804e83070d34001802f0422057c0c18155031e174c35085051006104a0c7c02f0006057c1a685e90422060c0aa85da8307067416481b9071e062a0afc02f0422000c0af8019073205020afc02f0422000c134801102be05060ce81b9031500be1d6802e820b086c28c81ca805f00bc45381d881fb060c0c740f78676171a017c1d9005e18bc4108659028203a61fd868a805f00bc07481d90616)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc1d78206815f216411e804382ee2142004c85f10d20e7408581d301621214266827904f6010c004899303560694057885a83230d2c0c84177903201e442d810b00d200ec0bb81d3126e06cc0bc885310ae0ea442f8869058e068c4b684710522218a0bbc81900f2216c035869b0d322164434823310be0ea40bb423383560b1c32f4219824e02ea057c0af10ad07f60d7820b02f2037442941fb822621420dfc2bb0d2506d64288195007601c406781e503c6215442d81a70222114a0d1c1a312f5066e0608858832b218c09ec2bd10d103760be885903ca2152065c97909b20c9a05ec0bb109902de0f28858816b06b40e1819313862154429817d103102be0d980a783c22162043c0870e3e210a043c289051a2122041c3c30aed008624c86b8801b0034334800d037a00840e9858680930ae416a4021801a06f40c68021014e161c344866300fa043c02480c50cc2078423280830cfa19740ca86750a9a082415a82bb0cca13dc09286908093003405386630d1200840248431037202bc1d4857502ea021c00c82b5050902be05381bd001a161c33186890042012421886830572021c2ba8171015e00cc27240af804210c40574087821e01f41fa819500ba03d433a8665010e264c0d28694815f270c0ce40a7814e003405740b387e608ca010c00d0ce2003401080a7015f030433c40a7801a026e1ab868c809b0ae40594021804200fc006818d009a198c32e810f00ea119433080c30d1a1a241bb869503520af406a404d801a0f541ed81bd03f2161a010c021032a02d400686630d1201f415e865e80431a54006c04907e206f4010809b032a029c10381d3001a07840f1804d02fa02ba05ac1a103521f02057c07900761e2c37980af0f3a1e940878917112902be1fa86f3046a0d54367872101ea0172026c0a7037a0fc4103800d03c200840be8744801b029c1f881bd015e030400686eb01861b2c0418751023602d410381d30eb60b6c3b082bd0a99003605a80a7015e030404d8021004600ec03c800d0dfe04440d1870d0e2a0af44bd896d008a05ac14382910e060944383400d80f202d405380af0186026c087800d0dae068c01d86e10dca0af44bd896d02d60ef436d804d0db900360878079004202d409e83db07aa06f41f880a7040e02bc06081fd03a6026c011803b00920fcc041823508fa245c00684610486011414383b902e20ea400d8031016e1f9440987fb058e153205bc16b05221fba05ac3db07aa06f41f880a7040e02bc06081fd0186074c04d81950042008c1f986f70da61d2411a8079122e1184022828707720ea43dc82910f6502be0de83f1014e081c0e9809b032a008402483f5015e02d4063805d01d603d405b87250dee1ef43a484c306ee1ee205bc09b07e206f40538021040e02bc05a80c707ea012402e80f5016e1d441048718816f026c1f881bd014e008410380af016a031c1fa804900ba03d407581d3016e1bfc39587e909860ddc3f240b78136031c1fa804900ba03d405b82090e7502de04d80c707ea012402e80f5016e082437340b78222026c1f881bd014e031c1fa804900ba03d4075820703a602dc3d3849112ca02c205bc37704121cda05ac0bd03ca05f436740af837a0fc405382070042025c06381e506ae05f43d040a78e9a01e4010809b032a1ea401d87d10fb60af4057845b08e205ac1438291014e1f1a057c1a508a6042c08983bd09ee1f5c16687cc814f09443e4409b8042008c0de80af013601ec022845b129e029c35783f1040e02d40e98699016e030435182350d3902de1ab86c0816b0fc410381d3017a1a7405a86a2814f026c03d80af014d02d608780b08137026c057c02107e60fc41fa8287077202bc0be879d07521fec1468562815f0fc41f98287077200840de818d052e0a6c14880af07e20fcc1dc83f502fa02d41d482670fdd02d61f8878f0f42081c06180c103a61b3c37984650e8902be35b83a902fa1aa2053c18d0d2d026e35e818d0a91017601680a6809b00c41f983f500b900860dc81bd004201e40398741138a1a8a010c04d00420a1c1f983f50136099c3ba409b850e064c2ae87f30f5e1fdc14887ef07260ef43f84021809a0fcc1fa81b9037a00843be87f3138a064c01b855f04dd0086026804907ea0634010809b015e1d5435a879f01d603cc3bb86da815f064c2af83f307ea02b601b826e81370fd43a087750d4a1e7c07580f30d9a025601a80a6804301341f983f503361dd4018802100bb09341374021809a066c3ba8031032a1da43a0803b00920fcc1fa8779056e017402280210d9a029c07a871d04ce043404a8479034a1e1a04ac2b708521dcc151878080bb0adc1f983f508c610a43b987810546099a026c1b9037a06340128095009a066c3be8297008a25b423184d900ba0c9c3bc405d83361df4024842908ea1e0c16682af064a0cbc38e810d07ea0114017845b08c21b3415483d3005a029c07583cf01ba1e0404380bf0ddd01360c681bd03720254012804d0d7a0a5c0228463085207ec362404d809206340268297051a1df440987fb03261ee41c983bd10090136012804d00ba1df2026c02507ea01143cf845d01d603cc4c68777009a1b8204ac0250e821d6c4e282970d460176026858308d101261f983f1037a1e14024805d0112022c04a82070186) (ReplayFast.packedGroup 6 0x402f800480030654003800110aa00160538009109a01040388065103205e41d4886310a2057c42f400180122134020807100ce206401d886310a2043c229897b08b625e40b5801d10ba0014000899302da11bc11a885e803b01040388067103205ac022885d05360a44432829d10bd001e004884d008201c403388190076216c08d8863003a21540ea8006803b007442d8023903226e4429802300820234004884d10c6046c038803b137e06cc0a58857074e068c4b68250803b007442a88630102206200ec1d30012213442d811b008201c403388190076218c003c45312f6264c22d899b0002001c0b5804502de2174148839d090e217a004c03d001202ec00e81e310b5007600e885f007a002405d819503a602ac42a8069073e21a2034c04100e220640be885310a2044401d827710ba05940348856815700f400480b7017500760cd886310d22064432829b007a002405d804100e2019c34d8699019e07a40ef81b5111a095c22d8171003600740224043850e04d2020c041015621540d783a9008502ae431813d0156032c42b81a110c608cc40c803b01ba25ec4cd813f03a6034c01e800900de06c405e885a81bb034c004810b036201ba069c0cb10ae01041658861077a21a2065c81910b205f442988630466010401d8009025a02d40b282cf047a2174433886910a2216c14b81a9022206fa020c85f01562064431823305220ae40208861030a1b5205ec1d5017901a60d1899b027d010603480090eae215442f81c1103221a4431817d10a61a6c34c80b510ae010443380cb086a0664499887c819720640be8853016a215c0208867057208cc055832b04ee217205ac1ad0dd901a642f80ab103201a44348863019621841668867008202d442b40cb90320a4411980cb0da901a60de80ab10d22064431829104661f8415a803b01a6215406e885310b208f4428885b00d204440d9885708e225b40d140d390320a4415a81a910b208f4428885b0222034c43082cd10ce11d421c870509b5037609b820a815704540558855103203740d681c3032605f442940dd90d202ac42a839f10be0e7406e851d0486218206ec0ab10aa21a40d4886301ba00240968857073a094c1de8860822b02ac42a839d001206ec0de886910c606a41cf885f022a01bc06ec2cf01ba219a08ac51d10c20ef4090885681bb0a7c42e881903f60522055c863073a12d442b800910d206940d7806f0156217c40c82b50466010443382cd10c2092440c820b10a6008c0d7817502721e2401d869b0d32037442688590ec6119c196884e815706bc0214093829a05d2021c143008502363c4886301032164034c1d303ca07840f381dd109a02ac42d403d802e047442f8115109e00f415a82c5057e05cc433403d84120234426826f0102216c0d8808d109a024c42a819f10b2074c040885b007a01a40048479088205b411e823110d10206046884d01262154034808103aa264a0cfc08d04ea21320b9c19f10c1024e0d78115109e024c00b800f002a1a6c34c817302ea0e8c207419f865e0aca08ac869022a06ac42a808d109a06c442d81d50412067a08ac209011a21340d58855033e21640ea885b023a217c163811500d200f44d7842104f20e7c004873c833f04740cf885e84f3047442f82c7011a213408a80690102074c1048992835708240d5811d10be21a40cfc2c7011a213408a8274823b0234426819f023a215442c81d510b6074c00481b1047a08a208ec3a9002e0a14046884d00d2020415a82cf10ce218c08e82330cd5067e0cf82cf10ce023442682b5023a218c1198275810201a44c9419f832a067a137c10f10a1067e046884d007a01a400b826f035e06c40d6885510b6215c08d819f041225ea137c08d109a01a4040800900de01c4428810f132506ae0d780150e85067e4cd8481027d0236046884f035606c442d81ad033d078e0f18858835706ac42d84c110b1082611988628357023442780150316067e104885680d309bc0cf801502e609bc43481ab00d109be42a81a110ae067c4b8414980760aec119897b12da05aa0a1c25310c221a40a188550292090a0a1c81902fa214c0a18243877a215a0b8c139073a090c0e9817110aa06a40b788190892116c431823302d605f442e885307320a7c2454243802a002405d4231846210dc1e640ab823600f411980ab04a225b4121425184661a6c34c816b10ba093c02282870522217c1d482808157046c01e8233000202ac4b2824390d207f615e81ab12f5042e42d811110a102c615b82d280c301e4022404183f60a4411982c7008206940308479122e133408580b1073e21543c481d303fa213413a8328816306941638041046611e4266845308b60a44058410b808208cc23c84cd08a6116c148839d01631224237400990c604f440c886910c608cc058885f0012215401f810b00d606a44bd896d02d6217411ac24b092508ce03e88508163218c0048855007e042c058884d024e04a442d886710a2069c03e8819052206fa0bbc289096102c64318851057201f40af8818815f053c0c54069814e216a021c3a902e900260348819001219fc0bc885301ba213442c81e10085002640c803b02160e741d4886910be0b1c004884d024e04a442d886710a206ac21c80790e35002643483a910be0b1c40c800910b2)) (q (ReplayFast.packedGroup 6 0x16e17185ec800f02dc00380dd000e00e62088002800f0eb40de80b70b8202dc01c83f703fe016c164876703be001c08d823b099602ae3fe836505a2070202dc1ff00b602aa074c2ff019d02ae49a88030826141405582fd094e0b6c40e85228157239441a873303b900e60de803881270b241b58006807303a4049805b016e013c0dd82c902ea0fac1ef838d020e07e414080ab017e00e2055c0090bb9024e0748093029610442bd409381d2247c2f8814b04b6016c05b81bb02ea024c219823b098e1b441bf835b0156068c40182db0826153c1568270812702dc1f98093103600a412083f3012603140f581f1072e093a05ec42d07e60b2412b83e907d602fc05e41dd83ea0b5201cc0390035068e1fc84fd0a0a137c11940e983fe02de20880b701d2085c10781fa81d3085c0de81a3075a03a410c88790441068e10b81bd016e085c0d1820f082207ea0d1c3ad034603a43f383fd082a088409885050c62077426f82cb04b60bbc13741a3816e0d2410b84250435046620882cc81d302dc2088119041e085a05bc0b70bfa068c18880e9076a16520d1c0b701d2082417980990a5103a610b80e907fa104c28284a702ba07bc0de852281d30c4407483b50a6d03a61fe87ce816f0ed405b81bd042d02de1fb83ad01d2068c05b82f107f60ff410582de85e3161420a41a381d2068c20c850505e2143c29142f187ee15c20d1c585083103a61d683f7034603a42b383f7062617b2074c0e905c70c4c0fa40e98c4203a440e41a388321414253881d0ad902de2b88313034602dc2a842df816e16cc189859885170a2c1e442db8042135406242d583461eb20c5c517078e01940c542cd876a000a119c23305970f0431882f10add0b1e0fa83110c610b161e18552828b0514456415387de054c171424f849e0b241da891e857f246c0e142b3867e15aa110c7ad044226f2156c54105be150a127c24f059106561568194825713ec16441238fc604ac49140e581ca048c0928308846708cc277424f849e1d4a041c0830c510ac6302833b0c3108861fd83fd044105ee036817a855f10943744115880210f408a851e80d701ac20542ad855a18f412e8626855b097430342a98c2a167c10f85c881271094049428b867a09b61a08616844b08943294017802e09b2142c38f059109e613c828484eb09d4415428591ca1ccc41a4275918a0a4446441a984ce00220d3c2990526236a0d0c1a10352069c46b40a7874a029a08ec11d04ea1c4c419427b91de239c1de88d284f309e4419828f106109e6149873084ef128c3f142758df20a2441740a584ca02940b541cd8c160cf429d4151867a14fa09fc151027e0732138c50307160e6a10bc2170b3d09be23d8385059104661f985190232000a12bc433056109461e0856c849320742be42178b92085c1fe8454813f029404f84fa83f70d3c1da81fa84630f042ad41d1846214f200ac017002904e60f581388103100c04041c983920ab4035855903a1090e3f387ac846b17cc188863684671d3c29d833d0bfd08c619c853e844f0ff42d842258c820d4c32442238c06187a110c5b3061e16aa10dc3f3124108662d0833f0b39082e29483410b4108262ce83430a5107ee12c800283ef072428041f5878215920f7c157082d02ae1a280aa83d3084438740c783ca031a0f3c2270da1078e1a6892083af075c31041df83fe088c05c81f283bb17b41878630813b0e3c04e41d7867e181208bc117060e249a049c3450869007600e809283a30c3416681c985c20d1c055808b0609071e1fa842505c20fba0dfc4a10605041e0e38106836f08944d541ab835614d20dac353097906ce1b187b502460c320d5c33d0bbd068e29a83410bc104ae095886d0451067e1ee826a833707240534199869e15a202dc07f00b5037611280dc832b17ac2f285f883270d641984185913622d41ba88b082ef209441b8375106505ce34681718f4205f43c0416f8eda0da433c405984e201620b5c34709fd03c618a85b681db101c0b44001800203c4077888480030004076887282cb0274153415f8406102435f414d8d4e104a0a4c37d0a0d050e0a181490a65052e48f80948293088429341438436085c296413f81da08e209ec3e307b60f9c1f680ae8273023c10c40ab81560c12051c139062a0c6418d80a305021834309830b0c2a0ce41d686570c1d04e618c813504fa0b3c07ec1210c15028e18c827d059e0f44140409d813a028c00d4075821a01d2017c10d005d013603e804c81bf0f0407e4015802a037a09bc2bf0919046e1eb811a825b0ae40bb408d83de0232093c073087504861a384f881bf003c06f4087806624aa03ac0750a410026004808705260a3c1458840801300240908299052a2112090c8ff053620fa004c0091201047637e88e282370f7c1f583e500d1045622f81d68217100c27040e786c20cc2070c2e10585037610789aa8013002448340d382c21dda065c1c904ad02f60fb81f9036e024a05bc3fd137902ae07080e7024a0c02053c25704f9023609381b7045102062708457074101a612b828080bf056c01e81d080830efc271403d8d560e52011c34b070500761f083ed03ed00260438297108d001e1f583df03e90016103841f018d0006000800510aa06a443440058002017c40c800510b6218c0408022800b) (ReplayFast.packedGroup 6 0x17d43e1808480c7009446588c9051e1774026c0251196232402688c303b20a9441584eb08c610a403080c7123a231a026c287004a232c464801705f60a7c41588c5009a21dc16183c6809b049c2318429009a2272030c3771139012e09a88c6804b0c6417e88c311920bac02588c5026a20ac4638297004a13ac123825e80970bf446188c905d60a24122882b004a097c275402b80ee1604025401781fe005c08388cc802f02ac464807f118620ac00b845d131a018401580fe80c303fc03f88c3015620ac00b845b089a023c44e80611192018c07780a7112e231c04880e3064a0aaa047c0eb00fe230c464882b097e03fa03fc82b011e01fc06640a781e6046203fc07f1139023e44e808f019e01fe3cb88c500fe037a047c06100c6023c05d8139118222740558035017e071446580a701d6025413085dc814f044446483cf0922040c07f406181fe2274415801f014e232c08480ab11920ddc030845d08c6263421480ab119201c4031873f00960b4c44582b7015d0466014888a814f01fc43b80a7118a20ac46482b9015601c4337812681bf21dc415801f11920ae40558071020611a426984d905a60dbc48d832500e2018c39f804b026e037a022c04508c5029e08480670f1e1e440534117864e231a053c2a1014e128a084c8cd00fe041c43b41038156040a083c82b113a02ac464847509b2040e4b6812681ff01fc43b40fb807620aa055c8c900ce0a1c05588cb052a0a3c46189c91189037e44580af8052231a055c27500ce02ac14e88c281572324045c297105500a607580ef112e022c3ae401581be00a405580150a0902ae11780ab08310056253822f039605540018014805302bc29c83370a2a10943f3400b801600a43ee80da81f306a42ee40f7864a0d92072c15b02ae162206fc15701be040c40e40458852011206ec15b02ae158206bc19b04f9019603280630451034611a8654819310341b640c7856e11da022c2890091005e012804509d601e444f400f801e005a05ec4a3066102e63f082828003000444980010d1e21fa052c147014902de1fd8648803b10241f8801d03e502be1598570814b053c28b404f83a2013c136409d86ea13c2046c01902cd020e0de81630071010600180410c1d014e09f8140809f0ce40a84039837a00e42e0804f00a6138a02dc35d06be0702029c7090f8a0b12027c0390b82000c1138003082a14142538248807306f40018039009e020c271404f89ce00e60018629000616342b9401b892a11d200ac4270445001e10782ae80070eb41da80b70072108c04e805b0822000c26781e9009e001c16483e907d60e34108814100a603ec07f822d0035001e21184cf009e07a4108840d07e6050402980ff099215ec0ed86d08007016c0578003000e0b22001c0af04ca027402d80b70072103400a81e7030e000c1f980a506160b941f483ed01190296057805b0142098c132809d016e00e4206801503ce061c00183f30832141425b81c5011a0fa41c784fb05ca05d4116811f01a20854106408d8142079c206842302a60fbc17a82bf09da02340f080c8802b005405284fb0256071c13181c4815f027405784110bd2094412140af813a104401c80b7081a039c08485e90832140c19181e7030e02bc0eb88a507f60e2c0ab82b30d660e6c1768578815f000c04e80af042a10442f484190a1a112c11b82310f5902be01c86d1016d00e601c805a813b02740cc805a813b016c04e80b7081a064c02781e7069a108c0f4800301720b240ba83eb01f2106428280bd081a0e0c057811e817b08c407b83c88173016c04e834d016e10340c9842303d2000c12d83830616106428284df05960f2405c83fb056102e620c850509be0b2c4de80f70da202be10a875e813b046402dc09d0616016c05c8093039a03744de409d829202dc05c810700b6103408d80930996031c38580bc80b702dc083840d0172027418583b503ce052402d861107f61eec09882dd012e0a9c1818433015d027608380b703ce02e420c850d08961034001809d018e0a14164817507d6047c10a82370b91031e132826305ea031a04ec0b9013a052a063c40d08460fcc0e2839707dd027605c8107029214ec05b8003081a106428584450a1a112c1e081170126108c0f380af0866098c13281c5013a0bec1f480e501ae031c47485130776065c46a40c7816e103407283f3081a108c2568197018e054a04ec3f307de027418140af84ca108c1f982590a2e0be405741178462045c291414987ee02e209fc02d0315046e20c87ad0236141208bc1170bd9041e0018411076a04fc0a48803020d052e164828507d20e340b241498c2a02e41a5813f0616000c0a489b4827f185440184130a1a112c28284b7094e000c2e4813f0a75052628185d70292172208dc28b03a1041e0838473082a1414281850d094e12dc2eb844b047204fc28383730a8902e62fe80b9088e143420a80dd87f6184205cc15d0a7502ae3f585fc813f01b4259400787d2027c26e4003876a02dc2e08411000606f4003409383ee14040ec824d0391001e05b80070616046c0a583ad03fe016c06e823b0126098c49a80cd019e02e40e480aa81bb041c2658241039a085406e414b87ee046e00384110bd2001c1638007061608d41c183370f6d041e410864c81bb26242ab83c50449))) (q (q (ReplayFast.packedGroup 6 0x1df4352878703ca078401d81270dde1dc44b6810f03f9007e1f8828707e6018402a8063001a017c4f080e50f0e074c3a0866d0efa1a9415e8059003e1e041bb813a80c70fcc006816280c30fcc1ea83db036200340b1805f023e026c1ab817080b30fcc1f8816301ca00a433687410186030402c402987e60fc40b1802880bf0fc410383f302c61db402ec05501c9016e1f9816302e5016637782e70d99015e0ad87f880ab0154020400b80ae1034005821680af1014309400b80ae020a001c00307660554005861280070ecc001861280af000c02ac1550017072c223850d0015014646e83991161013e18d8014809b107c08e404b837a058a005c00b0831012618f8014808f087c1bc402d82b6011a00ac205076600540258201009216c200ac04f076e012c00a80ed040206f40ad802d0d620562016c5550aca056c0b6802d002e060402681a6809f0edc1d9804f0bc603b449a8278809f012c1c3825b002a017a026c281050600640bd404b87660054025815b039e12ac2218716809703b4327404981da08040b68789002d00b60b6815b002e1dec4594015812e033a005c00b002a012401684a880930efc307400b8016005402483130bba01040aa83b50712183a024c0150082055425481cb0faa111c2868415075a02da023c1570af9005600a830b066e0e0a00ac047009e011c18580930029011e00a860d06720c4c2ee80e10c15011603781b10665010e3918832805f09dc08e402d82aa0102005c3b30c260ed41d6802d00060554208800b005e0d64401814d102a0342017c00b068a0dfa016c00b05c203c41cc80028017002c016800302aa1efa005c00b06160e02005c00b005b0ecc309400b876a220c001800b0006055401683ad00860d7c01740438006055427b835d005f200c1a8402d800612e41f9802d0fc2085c02380c9075a0e640b0893304fe0db41998215031200bc1bd870f0426040404382f705d100be1c18009066e07d448685bc805b0eb4001893304fe016c1f981e309720e64016834b06f6034c0288003126609fc1bd800903ea0d2c069833702c2038c29a87b7046a12b2016c00307320fcc0f1823f023a07d40d587b70bcd00ae0ad81570b1500a6072876c804b1494278812f01b9008e0b68016804300dc13583170159006e14f8934802f227407d801711920dd403e802d118e0b0408980d5003621dc01088c3002e23241ba807d005a231c1608113119e069445f805501d61cd2010c02d118e005c46483750045005e01588cd002e09d401088cc8037006c44580f30049008601085dc804700a441540218546230c00b88c5119201f4415804509d5005e01688c70f2e230c464807d002e0a1c41584eb08c610a4193401780361e5c167827d04aa005c0c88022802f128c1d782cf04fa0954009801700361e5c191816b09ba0d9c02b812510ee0084012402d8092232444e801b1116010c01688c5123a1b241928897005e20aa016c82b119200b446184eb08b6256c0964049913a232403e802d118623340898375009204cc075882b052e0212024c02d118612444b684eb1055010e01688c3050e0a2409a88c4805b006c445802d10ee0094079889c805b00ac1518031002e015c268824d0f22133c134402b8036033a013c34b04cd009601288cb1192006c4458027005a231c15b8063005500b6016804311922274045882a805b009446588c90036222c01388c5051e0ae401540258036222c013882b004a232441584bf118601dc14382750086060c33b846d08520b5c1b78935075e092c051832280472324011824b053e04d44638935105601ec1b7891109ae2634016887700621c9a016c01b11161cfc44e402989d61b640634023918623241b7882b09d601fc2318429018e231c1d882528037006c0168049009a223c04488c9004620ac014804a809b02a402480cc8097017443b40298092232c14d812708c610a423083d300e600b400d836f05a60aec15b88cd118e1e6c014889680930164026804908d6230a024c8c9009a01644158049056e012a02cc82b118a232413a82b90092230c03d802d00360dbc00b84e910ee0b64093404d863a006a024c01b06de01e2016c7910f1e006c0248877002e00b402c4049803603ac02488c310562274464808b069a0e0c363879704e90126075882b097e2322014c0751139009609380730935006e464804911960184464889d00fa006c4668049004a0a1c4158091009a21dc093808b019a118c0948429005202c446340919056232444e807d0092232c012828701d6022c43b80f5112e04341e783d308c211c425c88a8811701f4093845d131a19da00dc04911962324012808b01d620ac44e828700360cd2045c89d11920094143882b010b11d403e84d912da049c2388877130a22a203cc4eb08c610a423b404d802e0f1a024c02500920a844624049804a0a8c44e88c9105601f40128287118613ac23184290091009644e882b004a230c464808b118623242758463085201e402488c5026a045a012c04d118a009404288ca804b0094191808f8766099a042c5dd052620aa026c025006a123a012c025009a033203fc4eb08c610a4063804a809b009446588c9009a018e14d882a809b009446588c9009a018c4628085119a0dc4050813500fd021624e81d9123101fe46388cd0242) (ReplayFast.packedGroup 5 0x560b188af1142237404e88e08027013c031400d850200ca004c08f00c5000603183b700c6004c000816907c203a4004400180c6057c1d980130856107400a8001001a002200ac063075e10ac1f6803b00e9004e00980630056009c1a5800b01ee0d3c00a815f075e0ecc05c81630062009445b88bb009a20a2018c3530c2900ae031834b0766191a009c00b077e018c1c8834f002a057c013834b066e0094254400980c6004c1db806302d2102420380088027018c00982a7043a10ac20e80030071004e03180050026101c204841d00130024035828280270a9c10e80010dc610cc215805b00a500161db80628003018c1db8063002600041538035075e0a02000c063075e018c01b81bf00620d2c1a7802704ca0bfc03b8169086606740d6801502be0014031800b01ee00543b586670002011c015407780c610740674035806a002203ac2f9001101ce09a80fc80e305b408a4047801613d40ad852b0a96011c297402b8d42127c015852702fe14c2015c6a10976050c11b402581ba13c40158497004a06d2037c02f106100062568701005e0002034c8dd106601844714065851e1772030c28d0bb9017e14885dc809b0a4c2ee404585321772017c29b0bb9009e1a3860a804701841d985cc8017002c0118063076e057c00182670406243c02a80bd009a1772011c023004e00bc0228122805f008c00a831b00460ecc02f82670bba015400a841f005d011601183b700460ecc02a827700d201140d980f8808b008c4918023080a01a400a80e700ca0112034c023080a039c0348923038219ca034c055004609dc2ee83b30366099c026405f876e008e02a806f00d201c40118207037a017c40e84a5095e042c10a800b066501c63c48055875a0ebc1e58054804f009c031405580aa189a037c0550c5501a602a85a680c70154309406180aa174202fc0550afd0176170860a8083151c04c8632800f001c3054027863e01041db83b3004d01061db818f080a108c1c0800906ba0102004c009054a1772013c02707050036006819e80b700340524059801a032a020c00d01ad001e0068006807700340344039801a1162019c11d0bb900a612e85dc803f0a542ee400d801a15b41f9818d02c6063400f83f107ea0fcc133804101ca06543ba401f8076007c0ff8059086209040db80d9018a00cc01c803b003e07fc0068028806700cc059403b80b200ec1d8817880b30fcc006816302de007c1f9805b001a058c143823d018200e41f9816307e2039402c87650ee20754377405b801a0d5c02d403b8376007e00f81af07e20a1c1f9800d02c6017c0e189e100e201743a0876d0cda)) (q (ReplayFast.packedGroup 4 0x7600f802701b6003c00e8283001200ca00ec01900da010c00e400d8006007c04680270019006602a801f004e0062006c02100190066001801f0032007c01b80db00660164140401f80aa0044002801f008a006c03788e4803f011c00f802f105d011e46f83ab10690116032805f1069008e0228023005e019441c4045907623cc02688f6804720f402f88f4800f001c0114043800e027a010c02100c5007600e80628083001c15440398406018a01bc41b00c500d620480628063001c2e3402d800e173a015c0070455009e19080628033003c1334015800e1722008c063076e004400a88e28023001c09a80110032019c05a827a802b018c008883302aa005418d827300c201a402885108033018c1d980630022005418d8511011a09f4019401180c60ecc458802d00c60ebc0dc8063002a0c6c021801702ea0064008800c802b018c1d788ed004e0054419402791da238c0268832802b011449a88dc80271274039400f8636018a003c063040a018c1d98063004e0edc0038013009606f4016802b001e025400a88888057018c02583b7004b009445740278096018c0ad83b7004e004c13388ae804f018c1db804b004b209c1d588b0802b004c020400780c606f402480050766002c00381630026099c07b8015005a0614300863b0c8d) (q (ReplayFast.packedGroup 3 0xf1400285a2801b00040058628800b087c038400180020014018800d078a0ffc0ad8104801b0014000800b0c1100160028029070e056c006400180160024002800f00320dbc01580010082004c07b8378802700ac00980228003000400c836f0056087402e80f700820de200cc04107ee16bc326800300aa191c3088387078a0202008c05500220f143124011878a00b402b8010802f01542dc4011878a01542d2400d807a072a004c0390016015400c801f004e036c0068035002200740048283003600ec251806d056a009409c81ed002e00fc09e81a1028a05f4412817700fa044406a4009803e009c019800f0011) (ReplayFast.packedGroup 1 0xc02a800b000218b400480150022001c37a8004800f002400a805700021692002c017000300140008006800b000c0048001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17744 : (runProg 6 (evenMask 217) (s17744,get4 s17744 0) p17744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s17744 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6650 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1427,(R u57 Z3031 57),(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z387,Z7064,Z387,Z387⟩,(R (R Z1815 u67 67) u107 107),Z3427,(R Z5998 u68 68)⟩,⟨⟨(R Z699 u80 80),Z7799,(R Z699 u80 80),(R Z699 u80 80)⟩,Z2183,Z3854,Z6200⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5284 u43 43) u107 107),Z6386⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6733 u68 68) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1566 29),(R Z3120 u128 128),(R (R Z5733 u38 38) u102 102)⟩,⟨⟨(R u76 Z479 76),(R (R Z7445 u28 28) u80 80),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u116 Z1852 116),Z3512,Z6040⟩,⟨(R u71 Z742 71),(R u76 Z2288 76),Z3886,Z6242⟩,⟨(R u7 Z1141 7),(R Z2635 u52 52),(R (R Z5457 u38 38) u102 102),Z6434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6858 u68 68) u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1655 u80 80) u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z5791 u43 43) u107 107)⟩,⟨⟨(R u76 Z582 76),(R Z7588 u28 28),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u7 Z1992 7),Z3620,Z6086⟩,⟨(R u65 Z840 65),(R u62 Z2364 62),(R (R Z5012 u43 43) u107 107),(R Z6294 u80 80)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R u62 (R u53 Z2781 53) 62),(R (R Z5589 u43 43) u107 107),(R Z6490 u119 119)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z6895,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1740,Z3355,(R Z5958 u68 68)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z7745 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u121 Z2115 121),Z3715,(R Z6150 u104 104)⟩,⟨(R (R Z911 u84 84) u90 90),Z2441,Z5241,(R (R Z6346 u80 80) u119 119)⟩,⟨Z1372,(R u121 Z2956 121),(R (R Z5656 u38 38) u102 102),Z6576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6664,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1461 29),(R u121 Z3048 121),(R (R Z5716 u38 38) u102 102)⟩,⟨⟨(R u65 Z415 65),(R Z7085 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1819,Z3443,(R (R Z6010 u68 68) u104 104)⟩,⟨⟨(R Z704 u80 80),(R Z7843 u104 104),(R Z704 u80 80),(R Z704 u80 80)⟩,Z2188,Z3861,Z6208⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u57 (R u53 Z2512 53) 57),Z5301,(R Z6400 u119 119)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6803 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1600 u93 93),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5742 u38 38) u102 102)⟩,⟨⟨Z493,(R Z7491 u28 28),Z493,Z493⟩,(R u53 Z1885 53),Z3566,Z6050⟩,⟨(R u71 Z749 71),(R Z2318 u61 61),(R (R Z4955 u38 38) u102 102),(R Z6256 u28 28)⟩,⟨(R u7 Z1148 7),(R u116 Z2649 116),Z5466,(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z6874 u68 68) u104 104),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u1 Z1672 1),Z3318,(R (R Z5797 u43 43) u107 107)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z7592 u28 28) u104 104),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u7 Z1997 7),Z3645,Z6104⟩,⟨(R u65 Z849 65),(R u126 Z2384 126),Z5035,(R Z6302 u80 80)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u53 Z2840 53),(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107),(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6900 u119 119),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1760 u102 102),Z3375,(R (R Z5970 u68 68) u80 80)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z7755 u28 28),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z2131 u107 107),Z3762,Z6172⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2450 u107 107),Z5256,Z6354⟩,⟨Z1377,(R u121 Z2961 121),(R (R Z5663 u43 43) u107 107),Z6586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6680 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 Z1546 126),Z3071,(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z7297 u28 28) u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1825,Z3471,(R Z6018 u68 68)⟩,⟨(R u7 Z713 7),Z2256,Z3868,Z6218⟩,⟨(R Z1101 u30 30),Z2560,Z5312,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6841 u28 28) u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1604,(R u126 Z3206 126),(R (R Z5754 u43 43) u107 107)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z7526 u28 28) u104 104),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3575,(R Z6064 u28 28)⟩,⟨(R Z779 u12 12),Z2342,Z4986,Z6264⟩,⟨(R u88 (R u71 Z1163 71) 88),(R u120 (R u116 Z2698 116) 120),(R (R Z5475 u43 43) u107 107),Z6464⟩⟩,⟨⟨⟨Z287,(R Z6886 u80 80),Z287,Z287⟩,(R u65 Z1695 65),Z3326,(R (R Z5809 u43 43) u107 107)⟩,⟨⟨Z599,Z7627,Z599,Z599⟩,(R (R Z2024 u104 104) u119 119),Z3663,Z6120⟩,⟨(R u65 Z856 65),Z2401,Z5210,(R Z6314 u80 80)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 Z2940 57),(R (R Z5606 u38 38) u102 102),(R (R Z6550 u28 28) u104 104)⟩⟩,⟨⟨⟨Z334,(R (R Z6936 u28 28) u80 80),Z334,Z334⟩,(R Z1764 u102 102),Z3384,(R Z5978 u68 68)⟩,⟨⟨Z657,(R (R Z7765 u28 28) u119 119),Z657,Z657⟩,(R Z2157 u58 58),Z3792,Z6180⟩,⟨Z958,Z2459,(R (R Z5261 u38 38) u102 102),Z6366⟩,⟨Z1386,(R u126 (R u121 Z2992 121) 126),(R (R Z5678 u43 43) u107 107),Z6606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6713 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1555 29),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5727 u38 38) u102 102)⟩,⟨⟨(R u26 Z459 26),(R Z7358 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1833,Z3501,Z6030⟩,⟨(R u7 Z720 7),(R u76 Z2283 76),Z3876,(R Z6234 u80 80)⟩,⟨(R u88 Z1113 88),(R u116 Z2602 116),Z5449,Z6424⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6849 u68 68),(R Z87 u68 68),(R Z87 u68 68)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3231,Z5767⟩,⟨⟨(R u76 Z525 76),Z7553,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u7 Z1984 7),Z3613,Z6076⟩,⟨Z811,(R u62 Z2351 62),(R (R Z5002 u38 38) u102 102),(R Z6276 u104 104)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R u116 (R Z2716 u84 84) 116),Z5494,(R Z6474 u104 104)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6891 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u65 Z1704 65),Z3341,Z5846⟩,⟨⟨(R u29 Z615 29),(R Z7737 u28 28),(R u29 Z615 29),(R u29 Z615 29)⟩,(R Z2055 u56 56),Z3691,Z6136⟩,⟨(R u20 Z877 20),Z2430,Z5221,(R Z6328 u80 80)⟩,⟨(R (R Z1364 u25 25) u28 28),(R u121 Z2952 121),(R (R Z5623 u43 43) u107 107),(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6997 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1790 u43 43),Z3390,(R (R Z5990 u28 28) u68 68)⟩,⟨⟨Z686,(R Z7788 u104 104),Z686,Z686⟩,Z2167,Z3825,Z6188⟩,⟨(R (R Z968 u67 67) u84 84),(R Z2477 u64 64),Z5270,Z6378⟩,⟨Z1391,(R u57 Z3019 57),Z5696,Z6632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6652 u119 119),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u76 Z1430 76),(R u57 Z3033 57),(R (R Z5711 u38 38) u102 102)⟩,⟨⟨(R u1 Z389 1),(R (R Z7072 u28 28) u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1816 u67 67) u107 107),Z3428,(R Z6002 u68 68)⟩,⟨⟨(R Z700 u80 80),(R Z7808 u104 104),(R Z700 u80 80),(R Z700 u80 80)⟩,Z2185,Z3858,Z6202⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R (R Z2506 u80 80) u104 104) u128 128),Z5292,Z6390⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6764 u68 68) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1585,(R u126 (R u121 Z3151 121) 126),(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R u76 Z481 76),(R (R Z7456 u80 80) u104 104),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u116 Z1858 116),Z3531,(R Z6042 u80 80)⟩,⟨(R u71 Z745 71),(R Z2289 u107 107),(R (R Z4926 u38 38) u102 102),Z6244⟩,⟨(R u7 Z1143 7),(R u116 Z2643 116),(R (R Z5458 u38 38) u102 102),Z6440⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6859 u68 68),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1659,(R (R Z3259 u119 119) u128 128),(R (R Z5794 u43 43) u107 107)⟩,⟨⟨(R u76 Z588 76),(R Z7589 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u7 Z1993 7),Z3633,Z6092⟩,⟨(R u65 Z843 65),(R u62 Z2367 62),(R (R Z5021 u43 43) u107 107),(R Z6296 u80 80)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R u62 Z2790 62),Z5591,(R Z6492 u119 119)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6896 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1746,Z3359,(R Z5962 u68 68)⟩,⟨⟨(R Z647 u69 69),(R (R Z7749 u28 28) u104 104),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z2117 121),Z3735,Z6160⟩,⟨(R (R Z912 u84 84) u90 90),Z2443,Z5242,(R (R Z6348 u80 80) u119 119)⟩,⟨Z1373,(R u121 Z2957 121),(R (R Z5657 u38 38) u102 102),Z6580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6672 u119 119),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R u121 Z3055 121),(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z7097 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1820,Z3445,(R (R Z6012 u68 68) u104 104)⟩,⟨Z705,Z2242,Z3863,Z6212⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u57 (R u53 Z2518 53) 57),Z5302,Z6402⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6808 u28 28) u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1601 u93 93),(R u126 Z3198 126),(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R Z514 u12 12),Z7508,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1893 u5 5) u38 38),Z3568,Z6052⟩,⟨(R u71 Z751 71),Z2323,Z4960,Z6258⟩,⟨(R u7 Z1149 7),(R Z2665 u119 119),Z5468,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6878 u68 68),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u65 Z1689 65),Z3319,(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z7593 u28 28),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u71 Z2016 71),Z3647,(R Z6110 u80 80)⟩,⟨(R u65 Z851 65),(R u126 Z2386 126),Z5036,(R Z6304 u80 80)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2842,(R (R Z5600 u38 38) u102 102),(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6922 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1761 u102 102),Z3376,(R (R Z5972 u68 68) u80 80)⟩,⟨⟨Z652,(R (R Z7758 u28 28) u119 119),Z652,Z652⟩,Z2136,Z3763,(R Z6174 u80 80)⟩,⟨Z917,Z2451,(R (R Z5258 u38 38) u102 102),Z6356⟩,⟨Z1379,(R u121 Z2962 121),Z5670,Z6592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6686 u104 104) u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1547 u90 90) u93 93),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z7302 u80 80) u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1827,Z3472,(R Z6020 u68 68)⟩,⟨(R u7 Z714 7),Z2259,Z3873,Z6224⟩,⟨(R u88 Z1103 88),(R (R Z2582 u52 52) u58 58),Z5444,Z6416⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1605 u93 93),(R u126 Z3209 126),(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R Z519 u43 43),(R Z7527 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1923 u69 69) u117 117),Z3579,Z6068⟩,⟨(R Z780 u12 12),Z2344,Z4990,Z6268⟩,⟨(R u71 Z1167 71),(R u120 (R u116 Z2703 116) 120),Z5489,Z6466⟩⟩,⟨⟨⟨Z290,Z6887,Z290,Z290⟩,(R u65 Z1698 65),Z3328,(R (R Z5810 u43 43) u107 107)⟩,⟨⟨(R u29 Z605 29),(R (R Z7647 u28 28) u104 104),(R u29 Z605 29),(R u29 Z605 29)⟩,(R Z2052 u38 38),Z3665,Z6122⟩,⟨Z859,Z2404,(R (R Z5211 u38 38) u102 102),(R Z6316 u80 80)⟩,⟨Z1341,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5610,(R (R Z6552 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6941 u80 80) u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1765,Z3385,(R Z5980 u68 68)⟩,⟨⟨Z663,(R Z7777 u104 104),Z663,Z663⟩,(R Z2159 u58 58),Z3818,Z6182⟩,⟨(R (R Z964 u67 67) u84 84),Z2461,(R (R Z5262 u38 38) u102 102),Z6368⟩,⟨Z1388,(R u126 (R u121 Z2996 121) 126),(R (R Z5679 u43 43) u107 107),(R Z6610 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6715 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u29 Z1557 29),(R u116 Z3105 116),(R (R Z5730 u38 38) u102 102)⟩,⟨⟨(R u76 Z467 76),(R (R Z7401 u28 28) u80 80),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1836,Z3503,Z6032⟩,⟨(R u7 Z722 7),(R u76 Z2284 76),Z3880,(R Z6236 u80 80)⟩,⟨(R u88 Z1114 88),(R Z2611 u118 118),Z5452,Z6428⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6851 u68 68) u104 104),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u88 Z1634 88),(R (R Z3232 u61 61) u64 64),Z5773⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z7561,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R u7 Z1986 7),Z3615,Z6080⟩,⟨(R u1 Z814 1),(R u62 Z2354 62),(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107),Z6278⟩,⟨(R u120 (R u88 Z1217 88) 120),(R u53 Z2729 53),Z5502,(R Z6476 u104 104)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6892,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1712,Z3351,Z5852⟩,⟨⟨(R u29 Z618 29),(R Z7741 u28 28),(R u29 Z618 29),(R u29 Z618 29)⟩,(R (R Z2056 u38 38) u56 56),Z3694,Z6138⟩,⟨(R u26 (R u20 Z879 20) 26),Z2431,(R (R Z5236 u38 38) u102 102),(R (R Z6330 u80 80) u104 104)⟩,⟨Z1368,(R u121 Z2953 121),Z5636,(R (R Z6566 u28 28) u119 119)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7031,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1791 u43 43),Z3422,(R (R Z5992 u28 28) u68 68)⟩,⟨⟨Z687,Z7791,Z687,Z687⟩,Z2171,Z3830,(R Z6194 u28 28)⟩,⟨(R Z969 u67 67),Z2481,Z5275,Z6380⟩,⟨Z1392,(R u57 Z3020 57),Z5707,(R Z6634 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6654 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u76 Z1439 76),(R u121 Z3045 121),(R (R Z5712 u38 38) u102 102)⟩,⟨⟨(R u1 Z392 1),(R (R Z7077 u80 80) u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1817 u67 67) u107 107),Z3430,(R Z6006 u68 68)⟩,⟨⟨(R Z701 u80 80),Z7812,(R Z701 u80 80),(R Z701 u80 80)⟩,Z2186,Z3859,Z6204⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2507,Z5296,Z6392⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1586,(R u126 (R u121 Z3156 121) 126),(R (R Z5738 u38 38) u102 102)⟩,⟨⟨Z484,(R Z7457 u80 80),Z484,Z484⟩,(R (R Z1866 u68 68) u104 104),Z3563,Z6046⟩,⟨(R u71 Z746 71),Z2295,Z4931,Z6246⟩,⟨(R u7 Z1145 7),(R u116 Z2647 116),(R (R Z5459 u38 38) u102 102),(R Z6446 u119 119)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z6864 u68 68) u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u1 Z1663 1),(R Z3260 u128 128),(R (R Z5795 u43 43) u107 107)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z7590 u28 28),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,(R u7 Z1995 7),Z3642,(R Z6098 u119 119)⟩,⟨(R u65 Z845 65),(R u126 Z2377 126),(R (R Z5022 u43 43) u107 107),(R Z6298 u80 80)⟩,⟨(R u121 Z1276 121),(R u53 Z2836 53),Z5596,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6897,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1758,Z3372,(R Z5966 u68 68)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z7750 u28 28),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u121 Z2119 121),Z3754,(R Z6166 u119 119)⟩,⟨(R Z913 u84 84),(R Z2448 u107 107),(R (R Z5247 u38 38) u102 102),Z6350⟩,⟨Z1375,(R u121 Z2958 121),(R (R Z5661 u38 38) u102 102),(R Z6582 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6674 u104 104),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R u121 Z3057 121),(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z7133 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1822,Z3469,(R Z6014 u68 68)⟩,⟨(R u7 Z707 7),Z2253,Z3864,(R Z6214 u104 104)⟩,⟨Z1076,(R u121 Z2541 121),Z5305,Z6404⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6839 u28 28) u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1602 u93 93),(R u126 Z3199 126),(R (R Z5746 u38 38) u102 102)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z7522 u28 28),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3570,Z6056⟩,⟨(R Z754 u80 80),Z2334,Z4965,Z6260⟩,⟨(R u88 (R u71 Z1158 71) 88),(R u120 (R u116 Z2693 116) 120),Z5471,Z6460⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6884,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u65 Z1692 65),Z3322,(R (R Z5801 u43 43) u107 107)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R Z7594 u28 28),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,(R u71 Z2018 71),Z3651,Z6114⟩,⟨(R u65 Z853 65),(R u126 Z2390 126),Z5046,(R (R Z6310 u28 28) u80 80)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z2850 u56 56),(R (R Z5602 u38 38) u102 102),(R Z6546 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6927 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1762,Z3380,(R Z5974 u68 68)⟩,⟨⟨Z653,(R (R Z7759 u28 28) u104 104),Z653,Z653⟩,Z2143,Z3778,(R Z6176 u80 80)⟩,⟨(R u20 Z926 20),(R Z2453 u107 107),(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107),(R Z6362 u28 28)⟩,⟨Z1381,(R u121 Z2963 121),Z5671,(R Z6600 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6688 u104 104) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1553,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨Z436,(R Z7303 u80 80),Z436,Z436⟩,Z1829,Z3475,(R (R Z6026 u68 68) u119 119)⟩,⟨(R u7 Z716 7),(R u76 Z2281 76),Z3874,(R Z6230 u119 119)⟩,⟨(R u88 Z1105 88),(R (R Z2584 u52 52) u58 58),(R (R Z5445 u43 43) u107 107),Z6418⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6844 u28 28) u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1606,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u76 Z520 76),(R Z7528 u28 28),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1977,Z3589,Z6070⟩,⟨Z782,Z2346,(R (R Z4991 u38 38) u102 102),Z6272⟩,⟨(R u71 Z1169 71),(R u120 (R u116 Z2704 116) 120),Z5492,Z6468⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6888,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u65 Z1700 65),Z3333,(R (R Z5816 u43 43) u107 107)⟩,⟨⟨Z606,(R Z7648 u28 28),Z606,Z606⟩,(R (R Z2053 u38 38) u56 56),Z3689,Z6124⟩,⟨Z864,Z2425,(R (R Z5213 u43 43) u107 107),(R Z6318 u80 80)⟩,⟨Z1358,(R u121 Z2949 121),Z5615,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6942 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1787 u43 43),Z3386,(R Z5982 u68 68)⟩,⟨⟨Z683,Z7778,Z683,Z683⟩,Z2164,Z3823,Z6184⟩,⟨(R (R Z966 u67 67) u84 84),Z2463,(R (R Z5266 u38 38) u102 102),Z6370⟩,⟨Z1389,(R u126 (R u121 Z2997 121) 126),Z5680,Z6614⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6716 u68 68) u80 80),Z35,Z35⟩,Z1558,(R u116 Z3106 116),(R (R Z5731 u38 38) u102 102)⟩,⟨⟨(R u76 Z470 76),(R (R Z7413 u28 28) u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1846,Z3505,Z6034⟩,⟨(R u7 Z723 7),(R u76 Z2286 76),Z3881,Z6238⟩,⟨(R Z1127 u118 118),Z2613,(R (R Z5454 u38 38) u102 102),(R Z6430 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6852 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u88 Z1637 88),(R (R Z3233 u61 61) u64 64),Z5777⟩,⟨⟨(R u76 Z575 76),(R Z7563 u119 119),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u7 Z1987 7),Z3616,(R Z6082 u104 104)⟩,⟨(R u1 Z817 1),(R u62 Z2358 62),(R (R Z5004 u38 38) u102 102),Z6284⟩,⟨(R u120 (R u88 Z1223 88) 120),(R u53 Z2735 53),(R (R Z5587 u38 38) u102 102),Z6478⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6893,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1726,Z3352,(R Z5954 u68 68)⟩,⟨⟨(R Z621 u5 5),(R (R Z7743 u28 28) u104 104),(R Z621 u5 5),(R Z621 u5 5)⟩,Z2083,Z3696,Z6146⟩,⟨Z897,Z2435,Z5239,(R (R Z6332 u80 80) u104 104)⟩,⟨Z1369,(R u121 Z2954 121),(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107),(R (R Z6568 u28 28) u119 119)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7058 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1813 u67 67) u107 107),Z3424,(R Z5994 u68 68)⟩,⟨⟨Z695,(R Z7793 u119 119),Z695,Z695⟩,Z2177,Z3833,(R Z6196 u28 28)⟩,⟨(R u20 Z973 20),(R (R Z2503 u80 80) u128 128),(R (R Z5279 u43 43) u107 107),(R Z6382 u104 104)⟩,⟨Z1393,(R u57 Z3022 57),(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107),(R Z6636 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6656 u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1442 u84 84) u90 90),(R u121 Z3046 121),(R (R Z5715 u38 38) u102 102)⟩,⟨⟨(R u1 Z398 1),(R Z7078 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1818,Z3441,(R Z6008 u68 68)⟩,⟨⟨(R Z702 u80 80),(R Z7823 u104 104),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2187,Z3860,Z6206⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u57 Z2509 57),Z5297,(R Z6398 u119 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6796 u28 28) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1597,(R u62 Z3191 62),(R (R Z5741 u38 38) u102 102)⟩,⟨⟨(R Z491 u90 90),(R Z7458 u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1871,Z3564,Z6048⟩,⟨(R u71 Z748 71),Z2310,Z4953,Z6248⟩,⟨(R u7 Z1146 7),(R u116 Z2648 116),(R (R Z5462 u38 38) u102 102),(R Z6448 u119 119)⟩⟩,⟨⟨⟨Z247,(R Z6865 u68 68),Z247,Z247⟩,(R u1 Z1666 1),Z3317,(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z7591 u28 28),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,(R u7 Z1996 7),Z3644,(R Z6100 u119 119)⟩,⟨(R u65 Z847 65),(R u126 Z2380 126),(R (R Z5023 u43 43) u107 107),(R Z6300 u80 80)⟩,⟨(R u121 Z1277 121),(R u53 Z2837 53),(R (R Z5598 u38 38) u102 102),(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6898,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1759 u102 102),Z3373,(R Z5968 u68 68)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z7754 u28 28) u104 104),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u121 Z2128 121),Z3756,Z6170⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2449 u107 107),(R (R Z5249 u43 43) u107 107),Z6352⟩,⟨Z1376,(R u121 Z2960 121),(R (R Z5662 u38 38) u102 102),(R Z6584 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6678 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u126 Z1542 126),(R u121 Z3059 121),(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u65 Z427 65),(R Z7217 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1823,Z3470,(R Z6016 u68 68)⟩,⟨(R u7 Z710 7),Z2254,Z3866,(R Z6216 u104 104)⟩,⟨(R (R Z1098 u24 24) u30 30),(R u121 Z2542 121),Z5306,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6840 u28 28) u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1603 u93 93),(R u126 Z3205 126),(R (R Z5752 u38 38) u102 102)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z7523 u28 28),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3572,(R Z6062 u28 28)⟩,⟨Z774,Z2336,Z4985,Z6262⟩,⟨(R u88 (R u71 Z1161 71) 88),(R u120 (R u116 Z2697 116) 120),(R (R Z5474 u43 43) u107 107),Z6462⟩⟩,⟨⟨⟨Z284,Z6885,Z284,Z284⟩,(R u65 Z1694 65),Z3324,(R (R Z5802 u43 43) u107 107)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z7596 u28 28) u119 119),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,(R u71 Z2021 71),Z3661,Z6118⟩,⟨(R u65 Z854 65),(R u126 Z2393 126),Z5050,(R (R Z6312 u28 28) u80 80)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u57 Z2939 57),(R (R Z5603 u38 38) u102 102),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6928,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1763 u102 102),Z3382,(R Z5976 u68 68)⟩,⟨⟨Z654,(R (R (R Z7762 u28 28) u104 104) u119 119),Z654,Z654⟩,Z2145,Z3780,Z6178⟩,⟨Z943,Z2454,(R (R Z5260 u38 38) u102 102),(R Z6364 u28 28)⟩,⟨Z1384,(R u121 Z2964 121),(R (R Z5673 u43 43) u107 107),Z6602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6708 u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1554 29),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5725 u38 38) u102 102)⟩,⟨⟨Z440,(R Z7322 u28 28),Z440,Z440⟩,Z1831,Z3498,(R (R Z6028 u68 68) u119 119)⟩,⟨(R u7 Z719 7),Z2282,Z3875,(R Z6232 u119 119)⟩,⟨Z1110,(R u116 Z2589 116),Z5447,Z6420⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6845 u28 28) u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3211,(R (R Z5760 u43 43) u107 107)⟩,⟨⟨(R u76 Z522 76),Z7549,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u7 Z1981 7),Z3591,Z6074⟩,⟨(R Z783 u12 12),Z2348,(R (R Z4993 u43 43) u107 107),(R Z6274 u104 104)⟩,⟨(R u71 Z1172 71),(R u120 (R u116 Z2709 116) 120),Z5493,Z6472⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6889,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u65 Z1701 65),Z3339,Z5822⟩,⟨⟨(R u29 Z609 29),(R Z7659 u119 119),(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R Z2054 u38 38) u56 56),Z3690,Z6134⟩,⟨(R u26 (R u20 Z875 20) 26),Z2429,Z5216,(R Z6324 u80 80)⟩,⟨(R (R Z1363 u25 25) u28 28),(R u121 Z2951 121),(R (R Z5618 u43 43) u107 107),(R Z6558 u28 28)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6961 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1788,Z3388,(R Z5984 u68 68)⟩,⟨⟨Z684,(R Z7787 u104 104),Z684,Z684⟩,Z2166,Z3824,Z6186⟩,⟨(R (R Z967 u67 67) u84 84),Z2472,(R (R Z5267 u38 38) u102 102),Z6376⟩,⟨Z1390,Z3018,Z5692,(R Z6626 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6732 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1560,(R u116 Z3117 116),(R (R Z5732 u38 38) u102 102)⟩,⟨⟨Z473,(R (R Z7418 u80 80) u104 104),Z473,Z473⟩,(R u116 Z1847 116),Z3509,Z6036⟩,⟨(R u7 Z725 7),(R u76 Z2287 76),Z3883,Z6240⟩,⟨Z1129,Z2632,(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107),(R Z6432 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6856 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u88 Z1643 88),(R (R Z3234 u61 61) u64 64),Z5788⟩,⟨⟨(R u76 Z576 76),(R Z7568 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u7 Z1990 7),Z3619,(R Z6084 u104 104)⟩,⟨(R u1 Z823 1),(R u62 Z2360 62),(R (R Z5005 u38 38) u102 102),(R Z6292 u119 119)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R u62 (R u53 Z2777 53) 62),Z5588,Z6484⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6894,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1734 u38 38),Z3353,(R Z5956 u68 68)⟩,⟨⟨Z632,(R Z7744 u28 28),Z632,Z632⟩,(R u57 Z2089 57),Z3708,Z6148⟩,⟨Z909,Z2437,Z5240,(R Z6340 u80 80)⟩,⟨Z1370,(R u121 Z2955 121),(R (R Z5655 u38 38) u102 102),Z6572⟩⟩,⟨⟨⟨(R u88 (R u71 Z363 71) 88),(R Z7063 u104 104),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R Z1814 u67 67),Z3425,(R Z5996 u68 68)⟩,⟨⟨Z696,(R Z7798 u104 104),Z696,Z696⟩,Z2180,Z3835,Z6198⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5283 u43 43) u107 107),(R Z6384 u104 104)⟩,⟨(R u76 Z1426 76),(R u57 Z3029 57),(R (R Z5709 u38 38) u102 102),Z6644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17744 ok17744)
