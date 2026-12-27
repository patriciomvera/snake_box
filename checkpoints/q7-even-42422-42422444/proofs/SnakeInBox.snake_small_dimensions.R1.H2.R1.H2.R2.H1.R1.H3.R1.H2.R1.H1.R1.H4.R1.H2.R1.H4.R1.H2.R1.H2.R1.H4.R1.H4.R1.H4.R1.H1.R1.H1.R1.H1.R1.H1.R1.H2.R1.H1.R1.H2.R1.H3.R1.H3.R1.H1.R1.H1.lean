import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38770 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943604235) (lf 828759098391920660) (lf 90117)) (node (lf 123708011454623) (lf 9371783742546483036184) (lf 999907981276201030) (lf 123708011454623)) (node (lf 46734143692867) (lf 864793387331960886) (lf 46734143692867) (lf 46734143692867)) (node (lf 111830139851395718072385586) (lf 118760007491646) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83572548509830) (lf 94567060389932) (lf 936845489583030294) (lf 83572548509830)) (node (lf 102815948431523) (lf 112155286749212) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 102260219117626) (lf 5302214727) (lf 5302214727)) (node (lf 17249067233) (lf 6125039683181291503624) (lf 17249067233) (lf 17249067233))) (node (node (lf 1812127763) (lf 105562176651328) (lf 8191102054232423186464) (lf 1812127763)) (node (lf 401425) (lf 94563771777068) (lf 401425) (lf 401425)) (node (lf 122610245001371) (lf 1008918473160097864) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424553) (lf 972888579313844232) (lf 3424553) (lf 3424553))) (node (node (lf 119309428072601) (lf 1117015860944044043) (lf 118759605190694) (lf 119309428072601)) (node (lf 69823350956091) (lf 4832280628) (lf 69823350956091) (lf 69823350956091)) (node (lf 1900740) (lf 9150593986731289870426) (lf 1900740) (lf 1900740)) (node (lf 3359063) (lf 7305703363693911605260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 837753097467133963) (lf 8560145015501272629268) (lf 1204359)) (node (lf 3422871587) (lf 83568655761432) (lf 936857586895470654) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 105559961894966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 1044957167595880542) (lf 7986798679) (lf 7986798679))) (node (node (lf 95117487743109) (lf 9328820276) (lf 936857584211116054) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 1116994970222805020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085573325) (lf 1144016568389894202) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178761) (lf 7305649318299359805448) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 112159246352456) (lf 936857584882204704) (lf 46731190542357)) (node (lf 12550824083) (lf 1144008871808253996) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 119853613269064) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 828743704692031500) (lf 3522869) (lf 3522869))) (node (node (lf 120409073868947) (lf 918817891967795224) (lf 1044949473900167206) (lf 120409073868947)) (node (lf 140200551866527) (lf 102261426962484) (lf 140200551866527) (lf 140200551866527)) (node (lf 8121032807) (lf 792710508485935116) (lf 8121032807) (lf 8121032807)) (node (lf 3440993) (lf 1044953870201847820) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 9060122652) (lf 8560289130689348747284) (lf 4630618117)) (node (lf 3691307043) (lf 9150593950447406153752) (lf 118761216065606) (lf 3691307043)) (node (lf 12175202411205714526218) (lf 1144026463994478646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1153058410315186392) (lf 5682263782215928414216) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1695889) (lf 105557411676171) (lf 7453205266386399789082) (lf 1695889)) (node (lf 1433647) (lf 136347495497756) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 981890277923422272) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3457297) (lf 7453250292487068925960) (lf 3457297) (lf 3457297))) (node (node (lf 47832447049751) (lf 1008918473160097803) (lf 828759099465662500) (lf 47832447049751)) (node (lf 16644571321) (lf 918828887084433452) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 8265123241897275113548) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 6051225687487578062860) (lf 3408193) (lf 3408193))) (node (node (lf 6375612447) (lf 83566508015640) (lf 882806693846089776) (lf 6375612447)) (node (lf 106115691389089) (lf 123151745351732) (lf 106115691389089) (lf 106115691389089)) (node (lf 892973) (lf 909811794976522266) (lf 892973) (lf 892973)) (node (lf 3441009) (lf 936833394820726804) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319495) (lf 5771591691) (lf 8560009908611962896406) (lf 319495)) (node (lf 7046750217) (lf 1144008871808172060) (lf 7046750217) (lf 7046750217)) (node (lf 1495254455082844172) (lf 123152148201526) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 14093884496544902529086) (lf 6124994647185017716744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288604689) (lf 139647305891894) (lf 1044936278955327514) (lf 3288604689)) (node (lf 12819226795) (lf 1008926169741606940) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 981890277923536960) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 999900281473581064) (lf 3293467) (lf 3293467))) (node (node (lf 1261021641035644936) (lf 9060532310) (lf 1044949473765949476) (lf 1261021641035644936)) (node (lf 105015911276715) (lf 1144008871808499756) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025113761) (lf 123152148201556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457353) (lf 6493992581253686394892) (lf 3457353) (lf 3457353))) (node (node (lf 14966841503) (lf 83568521297944) (lf 1044949474571255856) (lf 14966841503)) (node (lf 1597507) (lf 139646433132596) (lf 1597507) (lf 1597507)) (node (lf 1657385143260479536) (lf 891809491497566256) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3187075) (lf 828752501322055700) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 102263641554955) (lf 972874286467776532) (lf 155659)) (node (lf 123708011454609) (lf 9371810764144247308312) (lf 1044946176573243466) (lf 123708011454609)) (node (lf 13758931139) (lf 102260353220662) (lf 13758931139) (lf 13758931139)) (node (lf 16510501042) (lf 118760544362566) (lf 16510501042) (lf 16510501042))) (node (node (lf 352267) (lf 1116987273641295883) (lf 882806692101259286) (lf 352267)) (node (lf 12550791339) (lf 123151745204252) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 102261427077178) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 7010483398720960593928) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 105558888153099) (lf 7305703374689027883040) (lf 12013707411)) (node (lf 864788446912544912) (lf 1116987273641361452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 5772050504) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 1071971069651173384) (lf 3309867) (lf 3309867))) (node (node (lf 7969822190145161576596) (lf 136347495743499) (lf 7305766428382346068006) (lf 7969822190145161576596)) (node (lf 34638576148511) (lf 119852807667764) (lf 34638576148511) (lf 34638576148511)) (node (lf 15570862244) (lf 9372063002007264231514) (lf 15570862244) (lf 15570862244)) (node (lf 3490135) (lf 114361558466572) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 83568521052171) (lf 7453376399873705295892) (lf 1335435)) (node (lf 12013838499) (lf 1116976278525345816) (lf 118761216000062) (lf 12013838499)) (node (lf 13356253318) (lf 5637734454) (lf 13356253318) (lf 13356253318)) (node (lf 17047683319) (lf 5534653800828964536328) (lf 17047683319) (lf 17047683319))) (node (node (lf 774698310208405636) (lf 119856096297012) (lf 936859783234404374) (lf 774698310208405636)) (node (lf 103915460059301) (lf 105558888153116) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912791199888) (lf 1144016568389910586) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178765) (lf 8781388844198808289288) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122309) (lf 119856096297032) (lf 936859783905493024) (lf 46732801122309)) (node (lf 11363716796102272647188) (lf 837764095536480300) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451359) (lf 1117015860944044104) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 7453151215494289850380) (lf 3522871) (lf 3522871))) (node (node (lf 981886983751221386) (lf 83569729044504) (lf 1071975469710950438) (lf 981886983751221386)) (node (lf 9371810785588751483038) (lf 918839882200645684) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047274569) (lf 675621316220600340) (lf 7047274569) (lf 7047274569)) (node (lf 3539297) (lf 7231799298206673846292) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 3624108043) (lf 7305604289999667413014) (lf 10000343173)) (node (lf 6912663591) (lf 94561490010140) (lf 1044953874094161990) (lf 6912663591)) (node (lf 13758980291) (lf 6845792310) (lf 13758980291) (lf 13758980291)) (node (lf 1040507) (lf 6493920521460625080328) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 9060384822) (lf 8560027925209495666714) (lf 1433735)) (node (lf 7449485359) (lf 1144026463994478620) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 918839882737614912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 7010555456314998652936) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 119852807913483) (lf 972874287541518372) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1008900880974020652) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 9150593979034708475980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522881) (lf 7305604284502109274124) (lf 3522881) (lf 3522881))) (node (node (lf 4228112407) (lf 918817891967991832) (lf 1044936280431722544) (lf 4228112407)) (node (lf 106115557171377) (lf 112155823800372) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927727) (lf 792721503602212896) (lf 7449927727) (lf 7449927727)) (node (lf 3539313) (lf 6125039689778361270292) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 6845333515) (lf 936838892513165334) (lf 1368199)) (node (lf 7046832137) (lf 4832264220) (lf 7046832137) (lf 7046832137)) (node (lf 121509793849541) (lf 139646433280054) (lf 121509793849541) (lf 121509793849541)) (node (lf 141304358887647) (lf 7305586267904576503816) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11879456909) (lf 102259413696523) (lf 1044953871141371930) (lf 11879456909)) (node (lf 16040583343) (lf 123152148201500) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002650) (lf 981890278728876096) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 7453340364479616499720) (lf 3440925) (lf 3440925))) (node (node (lf 101715631349911) (lf 136347495612427) (lf 828755801064947750) (lf 101715631349911)) (node (lf 855787295844221098) (lf 8265123224305089069100) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345441489) (lf 139646433280084) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260747) (lf 6494001588452941152268) (lf 3260747) (lf 3260747))) (node (node (lf 53330676293663) (lf 83569729257496) (lf 8560289146082511536176) (lf 53330676293663)) (node (lf 5033746499) (lf 136347495612468) (lf 5033746499) (lf 5033746499)) (node (lf 958563) (lf 1044931878425788464) (lf 958563) (lf 958563)) (node (lf 3416479) (lf 6494001592850987663380) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 83571943637016) (lf 891813891221798932) (lf 548883)) (node (lf 1008911880453079184) (lf 981868287690866712) (lf 130855843856494) (lf 1008911880453079184)) (node (lf 47833655337027) (lf 1116994970222805046) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023543) (lf 14497218683) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 102258474123275) (lf 999900282413105174) (lf 1400971)) (node (lf 26941055131685) (lf 864793387331960860) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 8043699252721969889338) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 936836692550352904) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 105562176798784) (lf 891813892027105312) (lf 14161207443)) (node (lf 105564995960976) (lf 94562832269356) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305037) (lf 136347495596104) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 8781695088973470040072) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 1144050653854679160) (lf 8781505954281794551846) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 139646432886836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365639) (lf 675614719150833672) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473755) (lf 936856484028383244) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 1008889888475185176) (lf 8560181044298291658772) (lf 1597603)) (node (lf 801734203301724323) (lf 83569729519640) (lf 936857587298123844) (lf 801734203301724323)) (node (lf 57729259986953) (lf 6845694006) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307161204) (lf 6124949611188743929864) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 385041) (lf 136347495333895) (lf 1044953870872936470) (lf 385041)) (node (lf 97318390243469) (lf 1116998268757737500) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 83572884127876) (lf 6845693963) (lf 8560289137286418513952) (lf 83572884127876)) (node (lf 34638307581975) (lf 7527136367765052981292) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 1144050653250650184) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473723) (lf 8559955859918876213260) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 6862963498122637312024) (lf 972874287944171562) (lf 18143888187405)) (node (lf 35738356162593) (lf 1008911876090232884) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032777) (lf 114359142359060) (lf 8121032777) (lf 8121032777)) (node (lf 3408231) (lf 8559964871516177481748) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 9060286492) (lf 6493974572352735019030) (lf 11074117765)) (node (lf 11208507526) (lf 94562832187420) (lf 130856380924014) (lf 11208507526)) (node (lf 8043708269824413548682) (lf 123151745466422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 208915397509228) (lf 7453151213295266594824) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695919) (lf 5771804683) (lf 7305658335394219212826) (lf 1695919)) (node (lf 4228243495) (lf 6845792284) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419007622332438) (lf 9150503900445091135552) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 936845488643506184) (lf 3293463) (lf 3293463))) (node (node (lf 86871620378758) (lf 136348502523988) (lf 114361558663204) (lf 86871620378758)) (node (lf 11585104751532957843482) (lf 918828887621337132) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556818464) (lf 9372062994310682837068) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227973) (lf 6125039685380314759180) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 1008889885857579032) (lf 972885283463266352) (lf 10805829783)) (node (lf 141300197695665) (lf 112157031759924) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114718415) (lf 101166210785318) (lf 17114718415) (lf 17114718415)) (node (lf 3252619) (lf 7305631310497920057364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677860873) (lf 136348770959388) (lf 936839992024809494) (lf 1677860873)) (node (lf 1333122667527831560) (lf 119852807651356) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 121510062301325) (lf 864793388674187322) (lf 121510062301325) (lf 121510062301325)) (node (lf 140204310388927) (lf 8191029983444245594120) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14026940553) (lf 102260353220619) (lf 936838893184253984) (lf 14026940553)) (node (lf 3288719405) (lf 139646433280028) (lf 3288719405) (lf 3288719405)) (node (lf 122610379350227) (lf 9150593972437638709312) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178785) (lf 7453367386077380771848) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007063) (lf 1008926172627337306) (lf 936845490656772134) (lf 119309428007063)) (node (lf 855786745484361882) (lf 1008900881376870444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9445746397716005191888) (lf 1117012562409111638) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457357) (lf 7453232280287582666764) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293661) (lf 837753098406936600) (lf 118760007991358) (lf 53330676293661)) (node (lf 13624713411) (lf 1117012562409111604) (lf 13624713411) (lf 13624713411)) (node (lf 974931) (lf 108864000139334) (lf 974931) (lf 974931)) (node (lf 3539325) (lf 7453232284685629177876) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 83572212269080) (lf 1044936278552674324) (lf 1138821)) (node (lf 2617548835) (lf 918817892639277080) (lf 1044957171689521246) (lf 2617548835)) (node (lf 56630687899719) (lf 105558753935414) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 130855843307630) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 4832264203) (lf 8191210135125922136086) (lf 42334217805837)) (node (lf 59926672416781) (lf 102260353220636) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 981886979388637242) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465171) (lf 1144019866924613639) (lf 7305766425083811184672) (lf 29139004465171)) (node (lf 3959857203) (lf 981879282806997036) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034767) (lf 6845808712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 6051198665889813790732) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 83566507819032) (lf 936857585284857894) (lf 85232590831888008332066826)) (node (lf 140200686117051) (lf 102260219002932) (lf 140200686117051) (lf 140200686117051)) (node (lf 108203214782563847118798886) (lf 999873891919446024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 8560181039900245147660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 1044949472692207636) (lf 1409359877)) (node (lf 11611185315) (lf 981868288496320536) (lf 118761216049220) (lf 11611185315)) (node (lf 1477237857281671176) (lf 112155958018102) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 136905775325369) (lf 936825697433911304) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187979) (lf 139647037456436) (lf 828750302701420570) (lf 1187979)) (node (lf 792728653582860428) (lf 5771952156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 9372062984415078187066) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 972868788104249352) (lf 3244303) (lf 3244303))) (node (node (lf 10201768068) (lf 139647305891912) (lf 936839992964333604) (lf 10201768068)) (node (lf 11437512780695877238806) (lf 8265006130714777223212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 981896874993303628) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 6272568601973985820684) (lf 3277119) (lf 3277119))) (node (node (lf 1279039888305586188) (lf 774702704563159064) (lf 972888581595545642) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 112155286896692) (lf 175926222913568) (lf 175926222913568)) (node (lf 1949866) (lf 114359276625942) (lf 1949866) (lf 1949866)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 9060384796) (lf 7305631311597431685142) (lf 13221798021)) (node (lf 2617548809) (lf 981879282806915100) (lf 2617548809) (lf 2617548809)) (node (lf 1495254455082893380) (lf 1008926169741606966) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17181671612) (lf 8559955857719852957704) (lf 17181671612) (lf 17181671612))) (node (node (lf 2214731789) (lf 123151745204235) (lf 8781397861293667696666) (lf 2214731789)) (node (lf 11879702695) (lf 123151745466396) (lf 11879702695) (lf 11879702695)) (node (lf 136354476007576) (lf 1008911876090396736) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162395) (lf 855785093397463048) (lf 3162395) (lf 3162395))) (node (node (lf 13745439023113) (lf 139646433132555) (lf 936856485638996004) (lf 13745439023113)) (node (lf 105016045559963) (lf 981879282807242796) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 139646433149012) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260743) (lf 936836692818788364) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 837753097467379736) (lf 8560181059691454447664) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 119852807913524) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976881) (lf 1044926381270302758) (lf 7449976881) (lf 7449976881)) (node (lf 3449251) (lf 8560009907512451268628) (lf 3449251) (lf 3449251)))) (node (node (node (lf 684626317392527492) (lf 94561624227851) (lf 6494019608349008805910) (lf 684626317392527492)) (node (lf 10994466657705893576714) (lf 139646432870428) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989769868) (lf 864793389882146874) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153061708849987774) (lf 7453178234893030866952) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7674638256168252833928) (lf 1144016568389681163) (lf 7231871362397781671968) (lf 7674638256168252833928)) (node (lf 401453) (lf 864785690750517292) (lf 401453) (lf 401453)) (node (lf 121510733439131) (lf 9372062987713613070400) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211559) (lf 936857583271591944) (lf 3211559) (lf 3211559))) (node (node (lf 119307280490633) (lf 1144034160575987723) (lf 882806693175001126) (lf 119307280490633)) (node (lf 105565801365676) (lf 1144008871808647212) (lf 105565801365676) (lf 105565801365676)) (node (lf 9445746397715736690848) (lf 136347495743574) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3424597) (lf 8560036924712169029644) (lf 3424597) (lf 3424597))) (node (node (lf 87046200935750735069642768) (lf 8043618169236979400728) (lf 118760410644548) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 1144037459110920244) (lf 14161633475) (lf 14161633475)) (node (lf 1007667) (lf 14497022075) (lf 1007667) (lf 1007667)) (node (lf 3441023) (lf 8560036929110215540756) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 9059926027) (lf 7231916391796985692180) (lf 155653)) (node (lf 106113677861009) (lf 864774696171208728) (lf 1044943977549987910) (lf 106113677861009)) (node (lf 46734412161093) (lf 102259413696566) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023635) (lf 114362363633732) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 1008900880973791243) (lf 972874286601994262) (lf 1138699)) (node (lf 11611234467) (lf 5637586972) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 102260353335354) (lf 6375989323) (lf 6375989323)) (node (lf 17249067201) (lf 6272613635771236352008) (lf 17249067201) (lf 17249067201))) (node (node (lf 5570224147) (lf 105558753935371) (lf 8560036935707285307424) (lf 5570224147)) (node (lf 4362477585) (lf 981879282806980652) (lf 4362477585) (lf 4362477585)) (node (lf 120410684874907) (lf 112157031759944) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 118761215557640) (lf 3457321) (lf 3457321))) (node (node (lf 119309428007049) (lf 1144037459110920203) (lf 999900283486847014) (lf 119309428007049)) (node (lf 35738356211759) (lf 112155286749236) (lf 35738356211759) (lf 35738356211759)) (node (lf 1900708) (lf 9371954915616207143002) (lf 1900708) (lf 1900708)) (node (lf 3408215) (lf 8191147079233580695564) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 864774700399067160) (lf 936856484565254164) (lf 1335431)) (node (lf 6644097059) (lf 981868287690965016) (lf 972886383914434622) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 1116998268757737526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798647) (lf 1071978764957499486) (lf 7986798647) (lf 7986798647))) (node (node (lf 112709673787525) (lf 9060401204) (lf 972886381230080022) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 1144016568389681180) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 1008908577555529786) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7453223270889304653832) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 9060384840) (lf 972886381901168672) (lf 46732801155093)) (node (lf 102266595197074) (lf 7084387488397454164012) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825498701903) (lf 1117012562409111624) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 7010429357724455305228) (lf 3359031) (lf 3359031))) (node (node (lf 837756402512576650) (lf 83568521084952) (lf 1071971071664439334) (lf 837756402512576650)) (node (lf 864796144299262110) (lf 1116994970222805044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7047274569) (lf 891789700288266252) (lf 7047274569) (lf 7047274569)) (node (lf 3473761) (lf 6124994653782087483412) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 3489890315) (lf 5903651740395191353366) (lf 2483200005)) (node (lf 6912532515) (lf 9371954879332323426328) (lf 1044949476047650886) (lf 6912532515)) (node (lf 12175256455500754599946) (lf 5772050486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153058410315186360) (lf 5903624711100845686792) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433739) (lf 105562444922934) (lf 936836693758312474) (lf 1433739)) (node (lf 3288719403) (lf 139646433034268) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 105559961960512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 936842190108573704) (lf 3178773) (lf 3178773))) (node (node (lf 84022336846697872777953286) (lf 112157031759883) (lf 7231916400593078714404) (lf 84022336846697872777953286)) (node (lf 136352328261784) (lf 94563637723180) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144037465621479582) (lf 981896875798642764) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440961) (lf 6125012663782550487052) (lf 3440961) (lf 3440961))) (node (node (lf 2080595991) (lf 837753097467363352) (lf 891813893100847152) (lf 2080595991)) (node (lf 141300197744825) (lf 6845694004) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315497005) (lf 909811795379175450) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 972862191839690772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581639) (lf 119852807454731) (lf 6272631657866327261206) (lf 581639)) (node (lf 3288637449) (lf 3624304668) (lf 3288637449) (lf 3288637449)) (node (lf 114912724082885) (lf 1117015860944044086) (lf 114912724082885) (lf 114912724082885)) (node (lf 14093884496544902398014) (lf 6493929528659879837704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10035244966473436856328) (lf 864793387331960843) (lf 936856484967907354) (lf 10035244966473436856328)) (node (lf 16040452267) (lf 119853613269020) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 105559962075200) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326235) (lf 1044936277747367944) (lf 3326235) (lf 3326235))) (node (node (lf 1261025489527668744) (lf 6845808651) (lf 999917875538673700) (lf 1261025489527668744)) (node (lf 105015911276699) (lf 981879282807259180) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961617) (lf 1117015860944044116) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162443) (lf 828752500785184780) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627843104918) (lf 83568655515672) (lf 999917876343980080) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 119852807929908) (lf 4765294659) (lf 4765294659)) (node (lf 202317522370608) (lf 114361021456432) (lf 202317522370608) (lf 202317522370608)) (node (lf 3219847) (lf 936838892378947604) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 105562176487435) (lf 8560081965106489327636) (lf 286731)) (node (lf 864779649745617040) (lf 918817891968155672) (lf 14497218744) (lf 864779649745617040)) (node (lf 13758931077) (lf 981886979388424246) (lf 13758931077) (lf 13758931077)) (node (lf 991349) (lf 1044943973456347206) (lf 991349) (lf 991349))) (node (node (lf 614411) (lf 1144008871808172043) (lf 891813891356016662) (lf 614411)) (node (lf 12550758563) (lf 6845546524) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 1116994970222919738) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 7231844327605877866504) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 105562445103168) (lf 972874287273082912) (lf 14161191059)) (node (lf 105564995961004) (lf 1144008871808237612) (lf 105564995961004) (lf 105564995961004)) (node (lf 990912328639266970) (lf 119852807913544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375405) (lf 999917873659625480) (lf 3375405) (lf 3375405))) (node (node (lf 7969822186296669536392) (lf 136348770959462) (lf 972881984257245222) (lf 7969822186296669536392)) (node (lf 69823216705591) (lf 123151745204276) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 1117015860944093280) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 1044936278015803404) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 83572212531224) (lf 936857584076898324) (lf 1597579)) (node (lf 11476983971) (lf 1143997876692221976) (lf 999917877283504190) (lf 11476983971)) (node (lf 13826056326) (lf 5771952182) (lf 13826056326) (lf 13826056326)) (node (lf 2039929) (lf 5682227753418909384712) (lf 2039929) (lf 2039929))) (node (node (lf 918813498284261508) (lf 123154631229492) (lf 118761215672342) (lf 918813498284261508)) (node (lf 95119232770189) (lf 981890277923356700) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 9150566947541339553850) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 123154362794056) (lf 118761215754272) (lf 83417800140907063963435012)) (node (lf 1387172460461588500) (lf 9150422824656682041388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 105784551419033653416149022) (lf 1144037459110920264) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 936830095748923404) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 1116976278524887064) (lf 8560289140584953397286) (lf 18143888236565)) (node (lf 1144019871287591070) (lf 105558753935412) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8121032777) (lf 747678910258659348) (lf 8121032777) (lf 8121032777)) (node (lf 3195235) (lf 7305586274501646270484) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 102258473926667) (lf 936833394954944534) (lf 11074084997)) (node (lf 30239724199971) (lf 94561624227868) (lf 118761216098378) (lf 30239724199971)) (node (lf 14698520779) (lf 136347495596086) (lf 14698520779) (lf 14698520779)) (node (lf 1007707) (lf 828743704423596040) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 5637586955) (lf 6494001596149522546714) (lf 1695879)) (node (lf 3154468903) (lf 5772050460) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 918839882871832640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7231916385199915925512) (lf 3211543) (lf 3211543))) (node (node (lf 711652314142883974) (lf 9060532308) (lf 8560081973902582349860) (lf 711652314142883974)) (node (lf 34638576050203) (lf 94564845682732) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 9371954907919625748556) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 936833394283855884) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 83568521281560) (lf 972881984928333872) (lf 6375596055)) (node (lf 106115557171361) (lf 112155958018100) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523735119) (lf 101165808181280) (lf 8523735119) (lf 8523735119)) (node (lf 3359091) (lf 6493974571253223391252) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 136347495137287) (lf 828753600967917590) (lf 1630343)) (node (lf 1333122667527847972) (lf 112155286732828) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 112713566560397) (lf 1144050653250650166) (lf 112713566560397) (lf 112713566560397)) (node (lf 141304358887615) (lf 7453160220494521352200) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14026940557) (lf 102263910105146) (lf 6125057710773940551712) (lf 14026940557)) (node (lf 1450033) (lf 1117015860944044060) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 9150566950839874437184) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473693) (lf 936853185225015304) (lf 3473693) (lf 3473693))) (node (node (lf 119307817394327) (lf 139647037456470) (lf 828759099599880230) (lf 119307817394327)) (node (lf 855787295844221082) (lf 981879283612598316) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622460577) (lf 1144050653250650196) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 828753600296828940) (lf 3342667) (lf 3342667))) (node (node (lf 35736342732825) (lf 1116976278525100056) (lf 8781695110963702595632) (lf 35736342732825)) (node (lf 5570617411) (lf 139646433148980) (lf 5570617411) (lf 5570617411)) (node (lf 958547) (lf 1044931878828441648) (lf 958547) (lf 958547)) (node (lf 3441021) (lf 828753600833699860) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 83564762955787) (lf 114361558532116) (lf 548899)) (node (lf 8265006124671624741008) (lf 83569729404952) (lf 122060287705182) (lf 8265006124671624741008)) (node (lf 56629748359235) (lf 1144016568389681206) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 122059750285406) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 105562176487476) (lf 1044936278686892054) (lf 1663115)) (node (lf 26941055131661) (lf 102259413696540) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 9150503897146556252218) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 972865489569316872) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 105559961894923) (lf 114361558630432) (lf 12013756563)) (node (lf 105564995944592) (lf 918828887084285996) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160135155916) (lf 139646433132616) (lf 123160135155916) (lf 123160135155916)) (node (lf 3506477) (lf 5534689831825006821388) (lf 3506477) (lf 3506477))) (node (node (lf 50031738724379) (lf 1144050653250650123) (lf 936856485773213734) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 864793387331960884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 56631493189671) (lf 114358337101832) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 972885281047347212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 1008889885857349643) (lf 936859783100186644) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1116976278525362200) (lf 972886384317087812) (lf 1351717)) (node (lf 57729259970569) (lf 136347495497782) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307144808) (lf 6272523563778688778248) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 647185) (lf 136348502523956) (lf 8560289131788860375062) (lf 647185)) (node (lf 103915728511117) (lf 1144019866924613660) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 9371954898024021098554) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 7305658325498614562824) (lf 3326221) (lf 3326221))) (node (node (lf 10201768082) (lf 136348502523976) (lf 6494001601647080685604) (lf 10201768082)) (node (lf 65424633159703) (lf 864785692092792876) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195727) (lf 981896874993287244) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635348) (lf 7084324427007554584600) (lf 114361558712362) (lf 1279039888305635348)) (node (lf 175926223028272) (lf 105559961894964) (lf 175926223028272) (lf 175926223028272)) (node (lf 2031849) (lf 720658412006014998) (lf 2031849) (lf 2031849)) (node (lf 3424615) (lf 6051225691885624573972) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 4832067595) (lf 828750302432985110) (lf 13221601413)) (node (lf 11678310534) (lf 918828887084204060) (lf 1071984268622545000) (lf 11678310534)) (node (lf 1679437) (lf 6845808694) (lf 1679437) (lf 1679437)) (node (lf 2105565) (lf 936830095480487944) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574581133446) (lf 9328836662) (lf 936839992293244954) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 136347495596060) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930329) (lf 9371864829330008408128) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326231) (lf 972874285662470152) (lf 3326231) (lf 3326231))) (node (node (lf 86871553228934) (lf 136347495596043) (lf 118759605174308) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 918828888829296684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 23623114784) (lf 119852807929940) (lf 23623114784) (lf 23623114784)) (node (lf 3162439) (lf 828750301761896460) (lf 3162439) (lf 3162439))) (node (node (lf 12819112095) (lf 83569729241112) (lf 8191237171017337569328) (lf 12819112095)) (node (lf 141300197630113) (lf 1117004865827602484) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114718383) (lf 101166210834470) (lf 17114718383) (lf 17114718383)) (node (lf 3375481) (lf 936836693355659284) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4899086345) (lf 139647037456412) (lf 972868789043773462) (lf 4899086345)) (node (lf 1400875) (lf 123151745187868) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 864793388808405050) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773386943) (lf 8559964864919107715080) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 981886979388424203) (lf 8560027928508030550048) (lf 11879587985)) (node (lf 4362477615) (lf 1144050653250650140) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350219) (lf 9371954901322555981888) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211553) (lf 936856483759947784) (lf 3211553) (lf 3211553))) (node (node (lf 101715631349909) (lf 119853613269003) (lf 972874287675736102) (lf 101715631349909)) (node (lf 12953559227) (lf 9150593961442522431532) (lf 12953559227) (lf 12953559227)) (node (lf 8302034753247350751392) (lf 1144034160575987798) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490125) (lf 936839991353720844) (lf 3490125) (lf 3490125))) (node (node (lf 53330676293657) (lf 7527109335172172431384) (lf 999903583229689918) (lf 53330676293657)) (node (lf 14161584323) (lf 1144034160575987764) (lf 14161584323) (lf 14161584323)) (node (lf 974899) (lf 108864000188486) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 936839991890591764) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 83571943850008) (lf 1071957876316946452) (lf 1204357)) (node (lf 3422855203) (lf 8043699234030272217112) (lf 1071984267011932264) (lf 3422855203)) (node (lf 56630687883331) (lf 105558888153142) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800679) (lf 122060287156318) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 112155286732811) (lf 7453367393773962166294) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 981886979388424220) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 1008908577555513402) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509587) (lf 1144019867529101376) (lf 7305793446681575456800) (lf 46731190509587)) (node (lf 3557187619) (lf 1008900880973873196) (lf 3557187619) (lf 3557187619)) (node (lf 69825498701915) (lf 136347495612488) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 6124985642184786214924) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 837753097467166744) (lf 972886382303821862) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 102260353220660) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214755541699262988326) (lf 747674511809495052) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 972888579582279692) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 1116976279800709144) (lf 1071971070456479764) (lf 4630585349)) (node (lf 11611185285) (lf 9150566928849641881624) (lf 999913479639646276) (lf 11611185285)) (node (lf 1663051) (lf 981896874993221686) (lf 1663051) (lf 1663051)) (node (lf 141303956185305) (lf 972854494452875272) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187975) (lf 139646432870411) (lf 7010483408616565243930) (lf 1187975)) (node (lf 846773498580123788) (lf 119852807815196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 918839882200711232) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 8191102041038283653128) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 112155823800331) (lf 972868789983297572) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 864785693300752428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699612367) (lf 1008918473160179788) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 6493929530858903093260) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 8043555118842196099096) (lf 118761215836202) (lf 2214846491)) (node (lf 106115691421881) (lf 5637734452) (lf 106115691421881) (lf 106115691421881)) (node (lf 15973564586) (lf 118757323137046) (lf 15973564586) (lf 15973564586)) (node (lf 3309935) (lf 7231817312605183361044) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1105927) (lf 5637373963) (lf 936836693489877014) (lf 1105927)) (node (lf 7046750245) (lf 1008900880973791260) (lf 7046750245) (lf 7046750245)) (node (lf 1495237412451287052) (lf 119853613269046) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2089087) (lf 5682272789415183171592) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 9060532278) (lf 7305703371390492999706) (lf 3288473613)) (node (lf 12819243183) (lf 6845808668) (lf 12819243183) (lf 12819243183)) (node (lf 16644776088) (lf 105559962058816) (lf 16644776088) (lf 16644776088)) (node (lf 3195163) (lf 891813890416492552) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 119852807929867) (lf 936857585150640164) (lf 18143619768329)) (node (lf 103916399648939) (lf 1008900880974118956) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025179345) (lf 119853613269076) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342663) (lf 972865489837752332) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 864774695634255896) (lf 972888581998198832) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 123151745450036) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449944113) (lf 114360618803242) (lf 7449944113) (lf 7449944113)) (node (lf 3473785) (lf 6125057704176870785044) (lf 3473785) (lf 3473785)))) (node (node (node (lf 684626317392527492) (lf 837764092583575563) (lf 972870988067061782) (lf 684626317392527492)) (node (lf 10994520702000933650442) (lf 102258474139676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 9150449853951027707962) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153061708313116862) (lf 936833394015420424) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1204243) (lf 105562176553024) (lf 7305658338692754096160) (lf 1204243)) (node (lf 35737416605713) (lf 94562832252972) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733373595) (lf 112155823800392) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 972886380290555912) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007061) (lf 123154362843232) (lf 891813892429758502) (lf 119309428007061)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 9445746396616225063072) (lf 139646433280086) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473749) (lf 828755799320117260) (lf 3473749) (lf 3473749))) (node (node (lf 87046201075363972919787536) (lf 8264979098121896673304) (lf 1071964475802632260) (lf 87046201075363972919787536)) (node (lf 945866985711370435) (lf 136347495743540) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 811091) (lf 122058139721822) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 6494019607249497178132) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 9060122635) (lf 7305703368091958116372) (lf 286725)) (node (lf 123705863905425) (lf 864774696976515096) (lf 1071965575314260038) (lf 123705863905425)) (node (lf 97926090784102505085681668) (lf 918836583665713206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023603) (lf 114362497802310) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 94564845453323) (lf 8560081966206000955414) (lf 106507)) (node (lf 12550774955) (lf 5771804700) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 981886979388538938) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 6493974564656153624584) (lf 17249018081) (lf 17249018081))) (node (node (lf 10134659219) (lf 105562445086784) (lf 7305676353091263610912) (lf 10134659219)) (node (lf 106114751783085) (lf 1008900880973856812) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867210) (lf 1117004865827602504) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 999913475613114376) (lf 3195179) (lf 3195179))) (node (node (lf 6789122479188201341064) (lf 1144037459983581280) (lf 1044936279760633894) (lf 6789122479188201341064)) (node (lf 69823350956087) (lf 5637586996) (lf 69823350956087) (lf 69823350956087)) (node (lf 15570862244) (lf 1117012562409209946) (lf 15570862244) (lf 15570862244)) (node (lf 3424599) (lf 8560081960708442816524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 83571943997464) (lf 972885281584218132) (lf 1597575)) (node (lf 11208532131) (lf 1008889885857841176) (lf 8560181067388035842110) (lf 11208532131)) (node (lf 113263053914246) (lf 1144019866924613686) (lf 113263053914246) (lf 113263053914246)) (node (lf 7986667575) (lf 1071984262918291560) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 5771788299) (lf 8191246163922941165590) (lf 112711552868493)) (node (lf 97318390292645) (lf 105557948629020) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329751244) (lf 102261427191866) (lf 123159329751244) (lf 123159329751244)) (node (lf 3227913) (lf 972867688592605192) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509573) (lf 9060401224) (lf 8191246169420499304480) (lf 46731190509573)) (node (lf 1387172460461703204) (lf 837764093523214380) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451415) (lf 1144034160575987784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 7231790286609372577804) (lf 3408183) (lf 3408183))) (node (node (lf 981871590588432522) (lf 83568655302680) (lf 999917875672891430) (lf 981871590588432522)) (node (lf 1144019871287689390) (lf 1144016568389681204) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 860263) (lf 114358605488140) (lf 860263) (lf 860263)) (node (lf 3490145) (lf 6493929535256949604372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 9328558108) (lf 7010456384819777716246) (lf 4630683653)) (node (lf 3691372583) (lf 1143997876692369432) (lf 1071971073811923014) (lf 3691372583)) (node (lf 13893214411) (lf 119852807913526) (lf 13893214411) (lf 13893214411)) (node (lf 1153058410315055288) (lf 6051198663690790535176) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695883) (lf 9060286518) (lf 972865490777276442) (lf 1695883)) (node (lf 3288719399) (lf 112157031759900) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685190164) (lf 1116998268757803072) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195157) (lf 972870987127537672) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 9060401236) (lf 7305703376888051138596) (lf 84023517438318590189256710)) (node (lf 16644513944) (lf 94563771940908) (lf 16644513944) (lf 16644513944)) (node (lf 9371954918371161129118) (lf 9150566957436944203852) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473729) (lf 828747003226963980) (lf 3473729) (lf 3473729))) (node (node (lf 4228112411) (lf 864774695634239512) (lf 114361558761520) (lf 4228112411)) (node (lf 106115691323553) (lf 136347495497780) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 114359545012250) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 8559982885914686996500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122439) (lf 123151744991243) (lf 6493992586751244533782) (lf 1122439)) (node (lf 7046832165) (lf 102258474123292) (lf 7046832165) (lf 7046832165)) (node (lf 121510062301387) (lf 1144037459110920246) (lf 121510062301387) (lf 121510062301387)) (node (lf 14093884496544365527102) (lf 828744803935240200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9731940489) (lf 864793392365174842) (lf 936857584479551514) (lf 9731940489)) (node (lf 12819226791) (lf 1117012562409111580) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1144019866924793920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 7231979435594699227144) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462613) (lf 9328967766) (lf 1071975469576732708) (lf 101715094462613)) (node (lf 105015911211163) (lf 94564845797420) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961569) (lf 1144037459110920276) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195211) (lf 936838891842076684) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 981868287690719256) (lf 1044953872617766960) (lf 1318945)) (node (lf 5033730115) (lf 123151745466420) (lf 5033730115) (lf 5033730115)) (node (lf 202317522337840) (lf 118759067918384) (lf 202317522337840) (lf 202317522337840)) (node (lf 3375485) (lf 972867689397911572) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 9060401163) (lf 855785094202769428) (lf 548875)) (node (lf 1008894837821472912) (lf 83568521445400) (lf 122059750834270) (lf 1008894837821472912)) (node (lf 112163408068740) (lf 1008908577555300406) (lf 112163408068740) (lf 112163408068740)) (node (lf 958549) (lf 114362766237770) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 9060139060) (lf 114361558548502) (lf 1155211)) (node (lf 6862972516324592599178) (lf 136347495350300) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1144016568389795898) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 7305631303900850290696) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 981890277923356683) (lf 8560081971703559094304) (lf 10403111059)) (node (lf 97318457409680) (lf 837764092583657516) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305051) (lf 123151745450056) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 1044953869933412360) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161576584) (lf 139647037456486) (lf 8191210143922015158310) (lf 7969822190145161576584)) (node (lf 69823216705567) (lf 6845546548) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029942616103) (lf 1144037459110969440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 7305766414088694906892) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 83571944112152) (lf 972886381095862292) (lf 1335443)) (node (lf 12013854883) (lf 981868287690981400) (lf 1044953873557291070) (lf 12013854883)) (node (lf 57729259987013) (lf 119852807815222) (lf 57729259987013) (lf 57729259987013)) (node (lf 1693419988264583272) (lf 5903588682303826657288) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918828891648401546) (lf 9060532276) (lf 1044949472826425366) (lf 918828891648401546)) (node (lf 103915460059277) (lf 1008911876090232860) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329751184) (lf 9371927876426256826426) (lf 123159329751184) (lf 123159329751184)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 123151745351691) (lf 1044949473497514016) (lf 83418980732527781374738436)) (node (lf 34638307680279) (lf 9371783753541599313964) (lf 34638307680279) (lf 34638307680279)) (node (lf 105785658228184424664121374) (lf 136347495743560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 972858892767887372) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 1143997876691763224) (lf 8781695105466144456742) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 105558888153140) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 991337) (lf 792714906532446228) (lf 991337) (lf 991337)) (node (lf 3309923) (lf 936831195797438484) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 105557411463179) (lf 8191048005539336503318) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 837764092583575580) (lf 122060287901790) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 139646433132598) (lf 14698537163) (lf 14698537163)) (node (lf 1007675) (lf 7231790284410349322248) (lf 1007675) (lf 1007675))) (node (node (lf 1433759) (lf 5771804679) (lf 828753601236353050) (lf 1433759)) (node (lf 4228243499) (lf 119852807913500) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672326) (lf 8043699256020504772672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 7305703361494888349704) (lf 3227927) (lf 3227927))) (node (node (lf 711652314142883974) (lf 6845792267) (lf 8781442902787499622436) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1116987273641525292) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 23623114846) (lf 1117004865827815500) (lf 23623114846) (lf 23623114846)) (node (lf 3178821) (lf 972862191302819852) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 83568655499288) (lf 8560145030894435418160) (lf 6375858207)) (node (lf 106115557105825) (lf 981896874993221684) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523735087) (lf 114359947665440) (lf 8523735087) (lf 8523735087)) (node (lf 3391859) (lf 828750302298767380) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 136348502523932) (lf 7231871356900223533078) (lf 1122313)) (node (lf 1333122666856742920) (lf 5637570588) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121510062301381) (lf 864793387868880954) (lf 121510062301381) (lf 121510062301381)) (node (lf 141304358756543) (lf 936831194992132104) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805715081) (lf 918836583665713163) (lf 6493992592248802672672) (lf 10805715081)) (node (lf 3288719405) (lf 1144037459110920220) (lf 3288719405) (lf 3288719405)) (node (lf 12765696388194831515674) (lf 9371927879724791709760) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490077) (lf 972881982243979272) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462601) (lf 139646433148939) (lf 7305703377987562766374) (lf 101715094462601)) (node (lf 855787295844155546) (lf 9150566939844758159404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345441441) (lf 1008926169741606998) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391821) (lf 7231871351402665394188) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 1143997876691976216) (lf 891817192172601406) (lf 53328528777241)) (node (lf 6644359235) (lf 1008926169741606964) (lf 6644359235) (lf 6644359235)) (node (lf 958515) (lf 107764488511556) (lf 958515) (lf 958515)) (node (lf 3473789) (lf 7231871355800711905300) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212072472) (lf 118759605043220) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 1116976278525247512) (lf 127557845844072) (lf 1008911880453030032)) (node (lf 47834058006599) (lf 105557948629046) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147495) (lf 127557308424296) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 105557411659787) (lf 7305766419586253045782) (lf 1155085)) (node (lf 24741897609229) (lf 918836583665713180) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 9371864826031473524794) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 8191075019440519381000) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 105562445234240) (lf 118759605141536) (lf 14161240211)) (node (lf 1466419) (lf 94563637575724) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 119852807929928) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 5682263784414951669772) (lf 3522861) (lf 3522861))) (node (node (lf 50031738740763) (lf 774702701744455704) (lf 972885282792177702) (lf 50031738740763)) (node (lf 106115691405487) (lf 102259413696564) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 118756383563784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 936857583540027404) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1089541) (lf 83571944243224) (lf 8560199058696801173524) (lf 1089541)) (node (lf 29140078338083) (lf 1143997876692238360) (lf 936859786321412164) (lf 29140078338083)) (node (lf 1477237857281687620) (lf 139646433034294) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136905775456473) (lf 6493884492663606050824) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 647215) (lf 136347495333899) (lf 6051252716781923729434) (lf 647215)) (node (lf 103915460010125) (lf 112155286896668) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1116994970223165498) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 7453232278088559411208) (lf 3162383) (lf 3162383))) (node (node (lf 83572884127876) (lf 136348770959432) (lf 828753601907441700) (lf 83572884127876)) (node (lf 11437512784544503578662) (lf 864785692227010604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862875) (lf 112157031825484) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522875) (lf 6051207673089068548108) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635340) (lf 774702703623634968) (lf 1044936280029069354) (lf 1279039888305635340)) (node (lf 175926223028256) (lf 1116998268757737524) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040681643) (lf 101165137092630) (lf 16040681643) (lf 16040681643)) (node (lf 3457383) (lf 6125012668180596998164) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 112159246352412) (lf 7010483406417541988374) (lf 11074183301)) (node (lf 95668720124038) (lf 94563637493788) (lf 95668720124038) (lf 95668720124038)) (node (lf 42336231399437) (lf 136347495612470) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105533) (lf 972858892499451912) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 119852807667723) (lf 972868789312208922) (lf 1187857)) (node (lf 7449600047) (lf 139646433132572) (lf 7449600047) (lf 7449600047)) (node (lf 16644833497) (lf 105558888316992) (lf 16644833497) (lf 16644833497)) (node (lf 3408153) (lf 8560081958509419560968) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 136348770959444) (lf 999900283352629284) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 9150503889449974857772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025212121) (lf 6845808724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211591) (lf 7231844329804901122060) (lf 3211591) (lf 3211591))) (node (node (lf 14966595743) (lf 1116976278525083672) (lf 936857585955946544) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 1144026463994478644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139654017433774) (lf 114360350367782) (lf 139654017433774) (lf 139654017433774)) (node (lf 3408249) (lf 972865490374623252) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4899151881) (lf 139646432673803) (lf 8191102048734865047574) (lf 4899151881)) (node (lf 25841543503907) (lf 6845530140) (lf 25841543503907) (lf 25841543503907)) (node (lf 990906280989769924) (lf 8043645209526441345082) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1153061708850118878) (lf 5903651732698609958920) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14027071633) (lf 102261426962443) (lf 6494001599448057430048) (lf 14027071633)) (node (lf 401455) (lf 94561624293420) (lf 401455) (lf 401455)) (node (lf 122610379350171) (lf 1116998268758048832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244321) (lf 972885280778911752) (lf 3244321) (lf 3244321))) (node (node (lf 119307817394325) (lf 1117012562409111563) (lf 8560081975002093977638) (lf 119307817394325)) (node (lf 12685107373) (lf 9371954890327439704108) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191840) (lf 123152148201558) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375445) (lf 972868788372684812) (lf 3375445) (lf 3375445))) (node (node (lf 53330676293649) (lf 837753099212242968) (lf 1044939579503476798) (lf 53330676293649)) (node (lf 13624729795) (lf 123152148201524) (lf 13624729795) (lf 13624729795)) (node (lf 1007715) (lf 13960151157) (lf 1007715) (lf 1007715)) (node (lf 3383707) (lf 972868788909555732) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 837753097467133959) (lf 7305766418486741418004) (lf 1335429)) (node (lf 6644080675) (lf 918817893713018904) (lf 972885284402790462) (lf 6644080675)) (node (lf 56630687948871) (lf 981890277923356726) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800663) (lf 122060287205470) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 9060384820) (lf 936856484699471894) (lf 81000833945388945089052676)) (node (lf 11068532859376786292772) (lf 1008908577555300380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 102261427175482) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 6493992579054663139336) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122323) (lf 1144019866924613643) (lf 936856485370560544) (lf 46732801122323)) (node (lf 3959873587) (lf 94564845535276) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034719) (lf 139646433149000) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473717) (lf 6272559594774731063308) (lf 3473717) (lf 3473717))) (node (node (lf 120407194820755) (lf 864774695634042904) (lf 8560181054193896308774) (lf 120407194820755)) (node (lf 140200686117023) (lf 981886979388424244) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118569510) (lf 747674512212148236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375457) (lf 118761215590412) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 1143997877296545816) (lf 999917874464931860) (lf 1409392645)) (node (lf 94569074278532) (lf 9371927857734559154200) (lf 1044949475913433156) (lf 94569074278532)) (node (lf 50032947060803) (lf 112157031759926) (lf 50032947060803) (lf 50032947060803)) (node (lf 141303956185273) (lf 8190984947447971807240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 102258474139659) (lf 7231844337501482516506) (lf 1302673)) (node (lf 846771849111306380) (lf 123151745351708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119860928987282) (lf 105558754000960) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293455) (lf 8560036922513145774088) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 112155958018059) (lf 8560036937906308562980) (lf 47832447000599)) (node (lf 136902151184537) (lf 9150449846254446313516) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612319) (lf 112157031841868) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 774702705636900888) (lf 1044953872215113770) (lf 2214846487)) (node (lf 106115691421857) (lf 5771952180) (lf 106115691421857) (lf 106115691421857)) (node (lf 1654954) (lf 765696607303057434) (lf 1654954) (lf 1654954)) (node (lf 3375473) (lf 7305604288900155785236) (lf 3375473) (lf 3375473)))) (node (node (node (lf 73735) (lf 9328820252) (lf 972865490508840982) (lf 73735)) (node (lf 3288653833) (lf 94564845453340) (lf 3288653833) (lf 3288653833)) (node (lf 1495254455082893324) (lf 1117012562409111606) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 69826438225983) (lf 5903633718300100444168) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731785) (lf 136348502523958) (lf 8560081968405024210970) (lf 2214731785)) (node (lf 16040468655) (lf 136347495612444) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007576) (lf 1116998268757901376) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244315) (lf 114361558433800) (lf 3244315) (lf 3244315))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 972886382169604132) (lf 18143619751945)) (node (lf 103916399648923) (lf 94564845781036) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025179297) (lf 1117012562409111636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408201) (lf 8191075021639542636556) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 83567715991576) (lf 8560199074089963962416) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 6845792308) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315726385) (lf 101166881873968) (lf 7315726385) (lf 7315726385)) (node (lf 3506553) (lf 6272631656766815633428) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79174032212100) (lf 864785690750451723) (lf 828759098526138390) (lf 79174032212100)) (node (lf 102816082665643) (lf 105557411676188) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989720716) (lf 9371810782835944980538) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1148553160883421374) (lf 972862191034384392) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1543675923) (lf 105562444988480) (lf 936839992695898144) (lf 1543675923)) (node (lf 4362477613) (lf 918828887084269612) (lf 4362477613) (lf 4362477613)) (node (lf 122610245066955) (lf 112155958018120) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 8560181037701221892104) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349897) (lf 123152148201483) (lf 909828290939273254) (lf 101715631349897)) (node (lf 35738356244535) (lf 102258474139700) (lf 35738356244535) (lf 35738356244535)) (node (lf 1594330349826490402) (lf 1144050653250650198) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3490133) (lf 828759097855049740) (lf 3490133) (lf 3490133))) (node (node (lf 106113677910169) (lf 837753100420202520) (lf 114362498351174) (lf 106113677910169)) (node (lf 1613893) (lf 139646433280052) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 127555697860712) (lf 811059) (lf 811059)) (node (lf 3506559) (lf 972870987932844052) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 9060139019) (lf 936845489448812564) (lf 548869)) (node (lf 123708011454617) (lf 9150449835259330035736) (lf 114362766786634) (lf 123708011454617)) (node (lf 11953832472922519257092) (lf 102260219002934) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1728691) (lf 114362497851462) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1116987274648551468) (lf 855785094336987158) (lf 221195)) (node (lf 102816082649251) (lf 119852807667740) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1008908577555415098) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 828750301493461000) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094675) (lf 105562176667712) (lf 7231916398394055458848) (lf 10403094675)) (node (lf 106114751766673) (lf 94564845518892) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867162) (lf 1144026463994478664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 1044949471886901256) (lf 3244331) (lf 3244331))) (node (node (lf 7969714099905612644488) (lf 136348502524006) (lf 1071957877524906022) (lf 7969714099905612644488)) (node (lf 69823350956063) (lf 5771804724) (lf 69823350956063) (lf 69823350956063)) (node (lf 1605796) (lf 1144034160576086106) (lf 1605796) (lf 1605796)) (node (lf 3473751) (lf 891813890684928012) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1204363) (lf 83571944095768) (lf 8191237155624174780436) (lf 1204363)) (node (lf 11476967587) (lf 83569729503256) (lf 8781541996272953114686) (lf 11476967587)) (node (lf 113263053914246) (lf 112155286896694) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114800375) (lf 5460866824533992112136) (lf 17114800375) (lf 17114800375))) (node (node (lf 112711552835717) (lf 119852807651339) (lf 8560181045397803286550) (lf 112711552835717)) (node (lf 97318390292621) (lf 105558753935388) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 1116994970223034426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260681) (lf 8560027915313891016712) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 9328836680) (lf 8560181050895361425440) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 837764094328520748) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825364451407) (lf 123152148201544) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 7305577262904345001996) (lf 3424567) (lf 3424567))) (node (node (lf 981886983952621706) (lf 981868287690506264) (lf 1044953871946678310) (lf 981886983952621706)) (node (lf 1144019871287689374) (lf 105557948629044) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8121032807) (lf 114358605537292) (lf 8121032807) (lf 8121032807)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 9060139036) (lf 7231817313704694988822) (lf 9463472261)) (node (lf 6912598055) (lf 9372062965723380514840) (lf 999917877820375110) (lf 6912598055)) (node (lf 120410282221763) (lf 123151745450038) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153058409375531192) (lf 6124985639985762959368) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1302663) (lf 9328721974) (lf 7305649328194964455450) (lf 1302663)) (node (lf 4228259887) (lf 1117004865827602460) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 1144019866924679232) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227925) (lf 828759097586614280) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546408279848181766) (lf 5772050443) (lf 936845490522554404) (lf 84023517546408279848181766)) (node (lf 136352328261784) (lf 981879282807144492) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144037465621381278) (lf 1008918473562914892) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506497) (lf 7231817308207136849932) (lf 3506497) (lf 3506497))) (node (node (lf 6375596059) (lf 83567715975192) (lf 118759605272624) (lf 6375596059)) (node (lf 141300197744801) (lf 139646433034292) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523735143) (lf 114359545061402) (lf 8523735143) (lf 8523735143)) (node (lf 3506545) (lf 6051252713483388846100) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 9060532252) (lf 828752501456273430) (lf 1237127)) (node (lf 7046733833) (lf 105557411659804) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082829) (lf 136347495743542) (lf 114912724082829) (lf 114912724082829)) (node (lf 141304358953199) (lf 7231799291609604079624) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805715085) (lf 102263641669690) (lf 118761215705114) (lf 10805715085)) (node (lf 16040452263) (lf 1144034160575987740) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 8265123235300205346880) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 7305766411889671651336) (lf 3391773) (lf 3391773))) (node (node (lf 119307280507029) (lf 136348502523990) (lf 8781695104366632828964) (lf 119307280507029)) (node (lf 102816351084699) (lf 1116987273641639980) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890896033) (lf 136347495743572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244363) (lf 8560027917512914272268) (lf 3244363) (lf 3244363))) (node (node (lf 53328528793629) (lf 1008889885857595416) (lf 1071975470382039088) (lf 53328528793629)) (node (lf 6644342851) (lf 6845808692) (lf 6644342851) (lf 6644342851)) (node (lf 202317388120112) (lf 118759067967536) (lf 202317388120112) (lf 202317388120112)) (node (lf 3391869) (lf 8191093040436098662420) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 136348502523915) (lf 882806691967041556) (lf 286739)) (node (lf 1008911880453079192) (lf 83568655663128) (lf 127557308973160) (lf 1008911880453079192)) (node (lf 43435608825923) (lf 102261426962486) (lf 43435608825923) (lf 43435608825923)) (node (lf 958517) (lf 114362766286922) (lf 958517) (lf 958517))) (node (node (lf 1269899) (lf 3624304651) (lf 118759605059606) (lf 1269899)) (node (lf 1417261) (lf 139646432886812) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 918836584202731578) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 7453205256490795139080) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1008911876090232843) (lf 882806692772347936) (lf 12013723795)) (node (lf 864788446912544912) (lf 864785690750533676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853197) (lf 6845792328) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 1071975467697684488) (lf 3440941) (lf 3440941))) (node (node (lf 7969822190145161560200) (lf 139646433280011) (lf 8560145025396877279270) (lf 7969822190145161560200)) (node (lf 96111964126363120197550110) (lf 136347495350324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 1144050653250650214) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 8191210129628363997196) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 981868287690473483) (lf 8191246162823429537812) (lf 1597587)) (node (lf 12013887651) (lf 1008889885857857560) (lf 8781695118660283990078) (lf 12013887651)) (node (lf 40136939708425) (lf 123151745351734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1693419988264583272) (lf 6051162634893771505672) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918828891447050372) (lf 6845530123) (lf 999917874599149590) (lf 918828891447050372)) (node (lf 103915728511141) (lf 105559961894940) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329734800) (lf 1008908577958264890) (lf 123159329734800) (lf 123159329734800)) (node (lf 3260685) (lf 7010510420318724866056) (lf 3260685) (lf 3260685))) (node (node (lf 83572884127876) (lf 9060532296) (lf 999917875270238240) (lf 83572884127876)) (node (lf 30239992635415) (lf 864785691287486508) (lf 30239992635415) (lf 30239992635415)) (node (lf 105785658228184424395685918) (lf 139646433280072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 8191020978444014092300) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 774702702281457688) (lf 828759099868315690) (lf 15944730714125)) (node (lf 1581121) (lf 981890277923356724) (lf 1581121) (lf 1581121)) (node (lf 860233) (lf 101165002874900) (lf 860233) (lf 860233)) (node (lf 3359079) (lf 972859992816402452) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 105562444922908) (lf 6125039690877872898070) (lf 10000375941)) (node (lf 95668720124038) (lf 864785690750451740) (lf 127557846040680) (lf 95668720124038)) (node (lf 14698504387) (lf 119852807929910) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 7305577260705321746440) (lf 1007725) (lf 1007725))) (node (node (lf 1695903) (lf 9060401206) (lf 7231871359099246788634) (lf 1695903)) (node (lf 7449468971) (lf 123151745450012) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 918839883945574464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 7453277314084833198088) (lf 3277079) (lf 3277079))) (node (node (lf 83573018345606) (lf 9328967764) (lf 891813892295540772) (lf 83573018345606)) (node (lf 11585104751532957909018) (lf 1144008871808401452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556818464) (lf 1144026463994691660) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195205) (lf 6051252709085342334988) (lf 3195205) (lf 3195205))) (node (node (lf 10805829787) (lf 981868287690702872) (lf 936856486444302384) (lf 10805829787)) (node (lf 106115288670369) (lf 1008918473160097844) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584176538181550126) (lf 114359947714592) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 7231844334202947633172) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4899020805) (lf 136347495137291) (lf 7305658333195195957270) (lf 4899020805)) (node (lf 1333122667527847944) (lf 5771788316) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 114912724033677) (lf 7527136375461634375738) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310388959) (lf 972859992011096072) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456905) (lf 102260219002891) (lf 7305649331493499338784) (lf 11879456905)) (node (lf 35737416622125) (lf 136347495743516) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825607806998102042) (lf 1008911876493148224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522845) (lf 8191210127429340741640) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507017) (lf 1008926169741606923) (lf 7453277330577507614758) (lf 119307280507017)) (node (lf 846779546229620890) (lf 9371927868729675431980) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345375905) (lf 119853613269078) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440973) (lf 7305658327697637818380) (lf 3440973) (lf 3440973))) (node (node (lf 53328528777233) (lf 7084387477402337886232) (lf 114361961480254) (lf 53328528777233)) (node (lf 13356277955) (lf 119853613269044) (lf 13356277955) (lf 13356277955)) (node (lf 1007735) (lf 107764488560708) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 7305658332095684329492) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 83571943833624) (lf 999900282278887444) (lf 1106053)) (node (lf 1335331) (lf 1143997876692123672) (lf 130856380727406) (lf 1335331)) (node (lf 56630151028807) (lf 918839882200645686) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147479) (lf 127557308473448) (lf 8121147479) (lf 8121147479))) (node (node (lf 42333143965709) (lf 9060286516) (lf 972881983183503382) (lf 42333143965709)) (node (lf 26941055082509) (lf 102260219002908) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 102260353433658) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 8560009900915381501960) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 1116998269764829248) (lf 1044936279357980704) (lf 1220629)) (node (lf 3691421747) (lf 94563771793452) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 123151745466440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 5903624713299868942348) (lf 3375413) (lf 3375413))) (node (node (lf 85231410240267290920763402) (lf 83566373601304) (lf 8191237165519779430438) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 918836583665713204) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798918) (lf 118756383612936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 972886380558991372) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 83569729011723) (lf 118761215655956) (lf 872488965)) (node (lf 3557138469) (lf 8265123213309972791320) (lf 972888583340376132) (lf 3557138469)) (node (lf 1477237857281687560) (lf 112155823800374) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136905775456441) (lf 7453115184498247565320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81605370723245044590002182) (lf 136348770959412) (lf 6125039693076896153626) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 5637734428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 1144016568390041658) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 936839991085285384) (lf 3211535) (lf 3211535))) (node (node (lf 10000416900) (lf 139647037456456) (lf 7305658340891777351716) (lf 10000416900)) (node (lf 11437512784544503578646) (lf 8043645201829859950636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 1117004865827668044) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162431) (lf 6124994649384040972300) (lf 3162431) (lf 3162431))) (node (node (lf 1279038238836817932) (lf 774702704428941336) (lf 936857585553293354) (lf 1279038238836817932)) (node (lf 1441187619047604256) (lf 1144019866924613684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1949898) (lf 114359276576790) (lf 1949898) (lf 1949898)) (node (lf 3260783) (lf 6493947549655459119124) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221666949) (lf 112155286536203) (lf 7231844335302459260950) (lf 13221666949)) (node (lf 3288653861) (lf 94563771711516) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710733) (lf 139646433148982) (lf 59928551710733) (lf 59928551710733)) (node (lf 1810621) (lf 8191020976244990836744) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 123154362794038) (lf 8560036932408750424090) (lf 1140957193)) (node (lf 11879702699) (lf 119852807929884) (lf 11879702699) (lf 11879702699)) (node (lf 15034163352) (lf 981890277923520576) (lf 15034163352) (lf 15034163352)) (node (lf 3490073) (lf 8781442887394336833544) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768341) (lf 139647037456468) (lf 1044936279626416164) (lf 18143619768341)) (node (lf 105016045559979) (lf 94563772039212) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212113) (lf 136347495612500) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227975) (lf 7305631306099873546252) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 1143997876691959832) (lf 972886382974910512) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 5772050484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976937) (lf 118758396878886) (lf 7449976937) (lf 7449976937)) (node (lf 3424633) (lf 8191075026037589147668) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760533807327459983364) (lf 94561490010123) (lf 8560036930209727168534) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 136347495333916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 8265006138411358617658) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153061708850118846) (lf 6125012661583527231496) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14027202705) (lf 1116994970222805003) (lf 828753601639006240) (lf 14027202705)) (node (lf 4362477613) (lf 837764092583641132) (lf 4362477613) (lf 4362477613)) (node (lf 121510733439179) (lf 1144019866924924992) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277089) (lf 8191237149027105013768) (lf 3277089) (lf 3277089))) (node (node (lf 101715094446217) (lf 1117012563684425818) (lf 855785095410728998) (lf 101715094446217)) (node (lf 12953559213) (lf 1116987273641771052) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005126304) (lf 1117015860944044118) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391829) (lf 8191102043237306908684) (lf 3391829) (lf 3391829))) (node (node (lf 87045020344130017658339344) (lf 837753099346460696) (lf 114362364133444) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 1117015860944044084) (lf 14161600707) (lf 14161600707)) (node (lf 1007699) (lf 13960151163) (lf 1007699) (lf 1007699)) (node (lf 3408255) (lf 8191102047635353419796) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 837753102634795032) (lf 972881983049285652) (lf 1597573)) (node (lf 2886000675) (lf 9150503878454858579992) (lf 8191237178713918963774) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 1008911876090232886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800631) (lf 127557845344360) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 5637570571) (lf 972885281718435862) (lf 81000834017446539126980612)) (node (lf 11068532859376786292748) (lf 102261426962460) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 1116994970223018042) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 828752500516749320) (lf 3383707) (lf 3383707))) (node (node (lf 29139004497941) (lf 1144019867797536832) (lf 8191237162221244547104) (lf 29139004497941)) (node (lf 12550824099) (lf 1116987273641377836) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001999) (lf 1008926169741606984) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 6493920523659648335884) (lf 3506485) (lf 3506485))) (node (node (lf 120409073901723) (lf 83567715778584) (lf 118761215803430) (lf 120409073901723)) (node (lf 140200551866543) (lf 1008908577555300404) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 792710508083281932) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1044949472155336716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 94560953008139) (lf 1044953870738718740) (lf 2483134469)) (node (lf 3154436131) (lf 1008889886260592664) (lf 1044953873959944260) (lf 3154436131)) (node (lf 99739700883462732043010058) (lf 1117004865827602486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835801273) (lf 5534689829625983565832) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 105562176487478) (lf 7305631313796454940698) (lf 1433745)) (node (lf 846773498580074636) (lf 6845693980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531287650685304900) (lf 105558888218688) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3326223) (lf 6494019600652427411464) (lf 3326223) (lf 3326223))) (node (node (lf 47832446984211) (lf 981896874993221643) (lf 828755800930730020) (lf 47832446984211)) (node (lf 12886417560) (lf 9371810775139363586092) (lf 12886417560) (lf 12886417560)) (node (lf 1144037465621479630) (lf 1117004865827684428) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375425) (lf 936831195260567564) (lf 3375425) (lf 3375425))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 855785096081817648) (lf 4228128799)) (node (lf 106115691389105) (lf 119852807815220) (lf 106115691389105) (lf 106115691389105)) (node (lf 893005) (lf 101165405528090) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 7453178241490100633620) (lf 3408241) (lf 3408241)))) (node (node (node (lf 188423) (lf 9060401180) (lf 8191075027137100775446) (lf 188423)) (node (lf 7046832167) (lf 1116987273641295900) (lf 7046832167) (lf 7046832167)) (node (lf 12249124496039062568972) (lf 1144034160575987766) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 14093884496544902529118) (lf 6051207670890045292552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473609) (lf 139647037456438) (lf 114361558581274) (lf 3288473609)) (node (lf 11745452199) (lf 139646433148956) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007576) (lf 1144019866924777536) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277083) (lf 118759604944904) (lf 3277083) (lf 3277083))) (node (node (lf 1261025489527685140) (lf 123151745466379) (lf 118761215787044) (lf 1261025489527685140)) (node (lf 103916399583387) (lf 1116987273641623596) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490641) (lf 1144034160575987796) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424585) (lf 6125057699778824273932) (lf 3424585) (lf 3424585))) (node (node (lf 14966579351) (lf 918817891968008216) (lf 118761215885360) (lf 14966579351)) (node (lf 9445602263833815416992) (lf 136347495596084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 202317522370664) (lf 101166881923120) (lf 202317522370664) (lf 202317522370664)) (node (lf 3539321) (lf 6493992585651732906004) (lf 3539321) (lf 3539321)))) (node (node (node (lf 83572078723204) (lf 94563637493771) (lf 7231916392896497319958) (lf 83572078723204)) (node (lf 11745468587) (lf 4832280604) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 918836583665827898) (lf 1695823) (lf 1695823)) (node (lf 17249067257) (lf 6051252706886319079432) (lf 17249067257) (lf 17249067257))) (node (node (lf 1812111379) (lf 918839882200645643) (lf 972868789714862112) (lf 1812111379)) (node (lf 532529) (lf 94563637559340) (lf 532529) (lf 532529)) (node (lf 122610245066907) (lf 981896874993221704) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 936859782294880264) (lf 3309863) (lf 3309863))) (node (node (lf 119307817394313) (lf 123154631278688) (lf 114361558679590) (lf 119307817394313)) (node (lf 35738356244527) (lf 105557411676212) (lf 35738356244527) (lf 35738356244527)) (node (lf 15637979301) (lf 1008926170144309338) (lf 15637979301) (lf 15637979301)) (node (lf 3539285) (lf 7231916387398939181068) (lf 3539285) (lf 3539285))) (node (node (lf 123705863954585) (lf 9150422813661565763608) (lf 118760544862278) (lf 123705863954585)) (node (lf 42336097181763) (lf 1144050653250650164) (lf 42336097181763) (lf 42336097181763)) (node (lf 679987) (lf 114361960931390) (lf 679987) (lf 679987)) (node (lf 3539327) (lf 8191120062033862934548) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p38770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f8e53d838515214f8616e8310a7bf0b6c1d653dd876207da9edc7530d414f663e4874b0e920ee29ebc6db0ea94f56034842aa7a7114c25453d187d2110a99ac0f70ead1d963f187648eaf024416b80d28d7303cc10646b5816e4cd40a24007816e1ad435c87e10fa21a843ab8077000e107a9e7c06905b2034a9e4c1c5010e4f229e6c0c12797034418653c982020cc49ad425380d2094a9e3c037013d4f160608310a78715ac25646bf8d7e02da9e0c17509ad4efe02e815b02894ef605e80cd06194eee35a80b68f9b1fa43e68600825f05ec09747398f721ce29dcc28f06114ede08081c301120d2c1988197273e4ed636686dca653005405b93290d191c263cc8708a76704149d753b181a212b29d7c06703be05329d6c121023e2e623a8c7d10ea1053e033814e8eb71cf43ad53ab877e0c429a5d34b016d4ea60aa8344a74f014415593a5844e08f235bc6b7016d4e8e0748308a7431a94356539f8202050a13bc34b04ed4e7625b851709d14dde0349376a73703349c65399811209da9cbc26b0e061f6a9bac60b26e94e5617b83b8a7270e041d953918fee1cb63f4872ca71f1b3437a538d817a0c429c5c0f306214e2602a8134a70f1c243cc86b0a70b03a41588308a7070b641885351811a03a41589350a7031c2400a87990d254dfe16c824e8c5f18bc9bec6510faa1fa43f3537b8e3a1c0e3e28702a6f3019c082814e8d371a6c3be537785b24c7a257c4af0a9d4dd6309862ea6e71fdc3c6c7e90f191cae39587f50e7e4dc617f83b28faf1f643eb46bd8d7a02da3c4c7890f4e1ff23bbc7e90eed4dbe3078319064d4db61d99305a60a1caa331c61d0a42198a9b5c31906494da618e838b069d4d9e3058319069e1cac3fa87d30c5d4d9624980d2a69303949a453598c1e0c649ac536384f21c1605b93290e094d86025807ea6bf087c2ca824c8df71f4437d535d8dea1a963e886a4a6b7017c05b933502914d6619292ef069d4d5e3fa872aa6ab183c192930f0c5d1aae3f186aaa6a71a7c331535180a202a29a7c7e30e094d360dd81ad016e02749a5c6b50fc21aa29a4c08d008e02a29a3c6b9016d4d163e88756a6870fa42658422a6830404999533f83a60eb299ec04b25154cee0499339891a034a99bd335016d4cce99980b68d9b1f4436653358d9a1f4435c53338d764ab40a146c98fc21b22998c2e5265f01a412746df8f721b7a996c1c3028501e603280788db71f8c36d532b892e15223a9c7e10ea54ca63f186b68ed31b7c3dc8768a64b1bc40fc46ff81c207dc05b93250de1069e04781a68dfb02f418446cf8d9e1ee437e46c58fc61b1234ac6950dfd4c9e37f80b70d2a1af2992c7e10d694c8e05e80bf07594c8603482e5263f089412747c38bc21a6634c87c2a63b184c330931ba4d618b298cc06b07de10a298bc01f006208f2966c04d24fd1fce330869f8fe61a7c3f2c7e50ca149b6309926c874f126c2b843a5874e03341d247298b564b3234ec69d0e514bbe977872aa62b08b43045313827a0924839469b8d361f72988c19303654c3e3ea87198fd21c6234bc7d70d2e1d0c1d9530d8c1a12cc260530b8c42106426652f58ca2154497a87e6a6131e9434d874707694c1e9538032a60b1a7c39f53038c1a12cc3d0877909814c0630f8662a5ff07cc1da52fd8e7e1c8e3fa8722a5f70bfc93c52f98a9a4bde3bb92f58fd21e7a979c6490cc51c6e38d83b50d2e1d0a978c7f325df1fd438b52ed864e4aa632892a90e3518c63058630a5d7143c32c52e9827a0cda973c31704920cd23e7c7cf0c014b9637487798fb21de23c5c78b0fea1b92971c6270ced1b5e34d86d6a5c301d473752df8f261e9c39952dd8fea1e2a96dc7750f031fd43c052d98dd24b5e3ec871aa5ab189409e84cea5a70b8414652d18a1e112c23a52cf8c92197c2ef87f30fea1ef2966c62d25971534257c7d70fb21e82252c4a5018212ba964c67f0c854b1e30f838506694b1630684b3097d4b0e00d802f08194b06114822706dd4afe11382a905194af61cc836a80ff019403f528587ea4a1295dc6850c8d4ae61ba836ea56f02f406085408e6f1f8439b52b58d064ace1bb8658a5630304067820c884b01ac21252af8eb24ab63dc86cea557077c0a952a98fb21faa953c2290c111256035849508494a96313853ea54718fc0c084dea543042c25e529f8a2211e294ec491253707542a0529996ce0dd46535297805e04da94ac0ed00ca05f403c52938a2211f210ac0bb018e0842107c215017a083a948c6270c894a3e2b0928d892212b203ec06501de01f2945c06500f94a2607983cf06214a1e16e85d4a50b024c24a84508adf15bc2b38658a507157c2ab8658a5030754105820d0d12156432c527d81260fc493e4543891e109e03583ef084d14fe2a180cf0a7d49fe03280f100f901ee03280f100f549f6231848d08a149ee2478424a4f319441d987e70fd21d0293bc4e724eb19443c587f50fc949ce14e92718ca21c443e287eca4df144432c526d8c5e1984935c7d324d31fd43f952678c16185c3185265822a0692931c60b0b6218ca930c60b0c3218c292fc60b0c6217cc19242df8b820bf42f342558c9a0c741be834c845708ac16f8254a4bb192c28b84b709cd496e2df8458a4b30bf42e0829ca4af0924135462d8c1618b292ac4190869) (ReplayFast.packedGroup 6 0x22baa66c59f29970ff42c054c983ca0f62a63c7d70c615316344865886ab0c741c58354a98712d427654c1811612143b154bf811a039c06954bd803608f2a5dc50f0a1551360fb944d013552e602980aaa96f075407a93e6a96b017c26587eb255e0522a59c03d00be0364a5787e729631b2435454af8362026aa56c2c707620e3aa55c2c707621af439d838ea953036c22a8041013d529e06d845500824c02a52c03b085e1084a51d3db00ed52868eb949f885e4742a4ec0470155526e04785370a6a034ca4cc021034915e60eb810d034513fe27f92648ae715e43298572a92f026ca2681f8a92b03bca49c04d251552460e483310285523e083948d839e068aa45c1a3034e0454282548981a212a2a43c0f7061952162708540a90712442a35481819a0532a3fc2db061d51f63428658a8f7074c105547987ee182235dc089059a0d2c35d54778ad61292a3ac2db077e51c21e9d35f08190f361e983cd0cb151ce25a84e6a8e303dc188546f835a07da9dfc055277e1f12a36c3c90cb14e869d0809ca8d74bf41d954698ba219d2a33c01b00f14c963649324a8cb0b74184546385ba0c32a30c0f70951517e1e282db271551760f083a2a8b70b6c188545985b607849f45457820a054aa2ac059081950660ee80672831514e0a69451805e1092a27c1f9013a513635586f2a88f127ca23544b893610aaa24c6c70d59511e339942ca88b0c641a65443817e02f41d154418d861bc409581f7287f0c9438c8741076550f6367824ca8770514a1cd2ad0d2150de15a8658a86b0f0c32c5433863a0d3c9ab87e4a863132c0a4542f8ec64c92a16c2e90ba950ae2ad84aca76b05149da8198a847508c1d15429804608f2a13c349074550960258078a8470ba433a53f781a20e8a9f5c6730a8d4f4633982e907554f262a584d4a78f07740a853bf805a04da9ddc10103761aa435786d90dee065c0fb8349075e0e8a13cc70904f14da607a820ca6cf1d241da535f87e618229acc2e90cd60eaa948c67f25214d4e19a87230e2d1a7e34f865ea69b012403c534b8f964d0e3d2854c8ee71dcc3e5531d820a053294bc01f252d4c06042934aa55719249a9526d8c324d9a3fac0d9269909de04482768fe3022c9e847ef85a24f223f6c06326bd1fae24193428fd3192493647e7837a4fda3f1c06b27d51f860de93be8fb302149e347d18c9a4d623e7c64d26d11f1602a823c8f77192498e47b58c924c023d9c067255501de02e807689df192c27744eb8c9613aa273c64b09cd065e0438196813f021404f4279811209e20ccc0870331066e043819a8843018c210409b810a026a220c08b0881107e031841e8847018c211424d80c209320a4c05f0291051602f8144828f017c0a3414380be050a21fc08b087d0276042809c8653183c19443278c1e0c9a195c60f0655131630684c48987183426144c18c1a1302192c60f064909ee044827a8887022c221465f8c92197a1a6c64d069913b632584ec89d3192c27443558c9a0d521a9c64d06a50d463268350869f19341a746338c1618ca25fc60d097d198632486608ccb192433247af8fb21f3a3d6c7d90f651e163ec87848ebf1f643af47278fb21c9a380c7d90e011e9e3f487ac8edb1fa43b6470d8fd21c32373c7e90dcd1a3e3e8868e8d8f1f4436347638fc24eea345c7e10d151d2e3f087628e931d2c3a447358e961cd2390c74b0e411c563a587148ddf1d2c37747a58f4e1e923c9c7a70f251df63d3877c8ee71e9c3b946ed8f4e1bb2071c7c501c51e6e3e287b48ee31f143b847618f8a1d82300c7f50c011e663fa87ae8e7b1cf43cd457d8f3215f23dcc7990f751e5e3dc87968def1ee437b46938fc61a4a346c7e30d191d3e3f1874e8ca31fc432847cb8fde19423d6c7e70ca11eae3f686508d831fac32846018f9618022bec7ad0af91a4e3d5857c81c71b0407140158d260052348c69100291a3e34780148d1b1a3400a468b8d160052a10c34b038a0b341c7532d8202017c99654138376504aa0fc0e5008e01e29bfc06926fd4dae307936aa73b192c9ce46638c92198a969c09125a54afe04892bea4f701ac93d528f81ea4a3a228c09308a102be04680ae84a301a4128428d81220a320a9c06702a5020603280808157023405540a9811a02a2056c08d01590536033814ca4cb023c93241a5811e06920d1c08f034506a604781a8885301ac214442b80d610aa24ac3f5092901f6025807ca83b03c499e422b80d208aaa0dc6810cb15066174936482cb05949bc414b80ce07440b4814aa82f05549bc5415851e08f2a09c08701fe06ac0cb541188de12a2a07c71d0e231f14388540d83a205460338150a8171a24937539f8d120ddc937538f838a4e7c9c781f6a73f07140308331273d4a762b0929ca813013c09c540783aa157410654058aba083aa01c63f09b950062ae93ff83aa151a9fed2b10a8d1cee3cc873a87bb194c32b83d687ab0f7432a83d48ed71cf43b546d98fc21b629fdc49308f14fe604280db052e00fc04d424f80d200b412753f781fa055c0a153f581d20c429f9c08f03b64fa298fc069263d4fc611293ef85ce4cba382c0bd0182152235dc70504f501ee026807a816f1aec05b53ed80964a529dbc061276d4fae07b848f01a54fa607b93e78922034a9f2c02d0046054a9a5d34b013d)) (q (ReplayFast.packedGroup 6 0x54969b984e8aa1b0cfc322550789ca10fa9c3c293270d541610f938781364e1c9cc55038dbe1abc04e54f3838604040cb54f185b60e8aa72c7a50f950b8604882e101a5537e2ac82108d6b017c35a54cf8d0219d299bc30706ee029415d52bf81a20304997801d251548de0eb810d02a5051e0de9337028d476e0ec836505c20e8a189c36525a50c2e18980bf0615263e96b8742931312a42bb497d87be07749ef49638b8e16942f0494da4d2197a457c37b299121a60f2854e8edf12cc3b748378f4a1ff23b7c66309821de43fc41398d0e1962099c139003604ca375c94d0ede21a4a728989010e0214375897d09a620dc4b18121096606dc97284c08dd721a404380852a4a1bac4c786ef0f5222ba8dcc5210a993e6e1fe84be9b830dec1ec497385c20eaa4a1c2e3257d24c630687aa92271a1c47ac33d0c891dbe4988913022e37043b78653129a54444b988f50f3e1ddc26284031286161c225847b274e16f247ad4e513121dbc342897d0dd6263c457d50d0a99221637781b68edf24c43b788850cb11dbe3b7894c910b244c08b8085011222bc47a871d0e2e1c449ab94df110a1704a7848f5a6de0cac47a82372a0d37064a68dc11226045ca888f9b089625ca7c9c60f0f5537064a183fd011602144a695050b7e117a489c9131b8202147c9952f1f3a118c2524f93922637040458f9b094a492a489c931129a53cca81876f29ca262404580891f26100c4a19237237211ec32c82a70d0e476c17f8912a46f24c44a6876f1b8225f4a7995031f26100c4a194e51312021491b847d0cb212343438913095a03d47ad81f110d148de2338869299e40da7c9cdc10116021491b8f932472119c25255338f5654c634c85e6a9e72534a7988849f37022c0428f9b08de492aa97c05308d654b61f8840ca9e71bac4c7860d0c92021404485c129e61eaaa68c3170e420c926e0c931129a1dbca7289890d0a1964a688dc12a07021c042950329bd53464a6860d12c612cca6884c1299e21a2a68c6eb131e19243c8c77d0f951dbe3b7897d29a21444286878f128625cc4348779080612d4a6784c28edf021c04580850f22530c4b988690a1e250c201845b0ede1de4a6784c48f23022c04287910ee254b44b9850f1286100c22d552d8f1a1e7c375898f0a361532a94c51b0a9d13be29284eeaa0312cc3bb84bea9cb1bac4c795010faa1f4c3bb878d24d254a44a194e512e62534a91844b096216f42db82e30baa124c25f83fd25a154ae1c08350aa5354043eb86eb131e182c32495278b7e1b02a6dc5bf29b55496a6781b6aa47143c309844b0a0a16dc2e285150cbd548618b8385066d547e2c1858100b20fcc206551d8e5e4b5c9b7551b850a4ae2a89d513098153f628794fcaa331ddc29095178f3e1532a8ac51b09d5544e3be87dd0c615446043808b298612d43c7950f8ef21302a86c52112c553863098630a9ab1f543184dbd8b7e1172375c6eb0cfe2624340897d0d06244c4b186171b7a1ba4a6a4dbd8dd619fca6389888dd71bac4be94e112e614346de54eb8c061412a70d4e10c9653ac3c986eb12fa14444a1894d0b7e18343e554e1a9d61e443ca87350e2253842e0888529be1962a70c087010a022432c94df110a0a7c17e94e11225537e043808906ea537aa85c08501120be414f550986ea1962a83c375110954163b78779258a258aa7fc7d724c153ee17e829ea9d71bac4be94d129ca25cc6dec535129a1834a7d89431b7a141430186790b7e16f432c835711ea1934a754dbda9f6250c2df894d0c1a1bac4be853529fe19e433a85b50cb236f4a7555038e6622bc43486ed29db049c0db4dbd810e022432694ed1b7954062d6862d0c2e258aa7fc5bf011602143088627131218c43ea876d08b953ee375897d0a6a53eca7ec44b0a0953ee22586eb12fa14d428486030cf2076432c94f786b2522aa76c35911e95396043808b29c95346043808b0a1a53da375c08701161baca7694d10e661e4ca7d54d190d253b437580870116534448994d70dca4b74a7dc5bf1286143ca7bd4e512e5539e1bd83b4a9a353b437594d1010e022ca7386790a2a53ec37292dd09d625cc28794f6a9f7021c04281b7115e049c4a654f78b7e250aa76d4ed11ea21a4043808929ee221495a88af12260c64a6b835329f34d5c37254f78b821baaa76c6eb0cb20dd46e054e3850a16e26e0c5c111091bae6e094ed1226538c47a86eb0cb153d632885ef0c611bae042808929aa0dd4375888529e722bc38894f1846e0a82a71d4e30c9a021c04494f0a9db021c04494ed11ea1934457860f29dd53c645794ef8fca0c649ab8352a9db3704a74c3730cb1539e043808906f60d441cc88f4a9cb530c4a64dc3850a0da26e0c8691b82244c043808b29ae1bac37286ef0ee24b74a7389730c9613b42f586509b835344043808b29ca23d41cc86790a2a53a44b9850f09ea13cc4a18dc31b8253ae3b994daa9d3021c045864b09d61e4ca7187caa9cb1934a68808701160224a72835106a60dec2f686790f561f9428a877125ba13ac4b994e7a9b6143c4a154e58e6a1944a71c60d129953861b994df91ea22bca6ec31906a5536e045808508b953669be8630a9af021c04294d2a9ab021c042886929a707c40da54d18c4e2624308896310d2253425986310faa1ddc26094cf824e) (q (ReplayFast.packedGroup 6 0x3992829c0671dde01947434eef9dde056c0ae8fa69ddf3f340ac905282930934367814892f739b40ab8e5292bb008400b813491af056484641e983d2055406380bb241a18fc46b82132c0e584246bc1e9241a18fc03288d72c0e3c1246bc06900ce257446b907492bb056c89848d780ce235a488c06700ca39c41988eee91af09848594831928a048c45141e983d218fc0fa80cb018e151c90641e99062244419e817b0302235c98081e8929b25343ce48d783d2092446b88c92c2a233a488c9112c1e236a488c1f5018e032c2a380c92c6625ec1d591f3122258dc311841912b958de49b838511f524464888385131925ee06381f50196151cb1995c70c222574b1b841912f6252c2a6879f0eee4c344338127115958de491892b0a9a1e7cb1ac777261a2144093889692bb031c065854700d225ac4ae89610a9a1e74934865f0b2a162c8d5563380d64802b18d62f25e520d62e3865e906307d441e88311036187c41a962f0cbd20d62e38834ac5f4d0c3fe562d870a1ed4b15c3b32c531d243ff562784ae3b52b12c719064d5826b0492d4ac47056c0ae8facac2301ac03480652c223be47838eb70b1e16bc497561180d2019c03a88c5125e09248d0907104d2056c8b883cf2c2158861248834ac3f01ac034843104c24662b0ec0c901760c42898c06900ca440474a82612261586e1cc961986e60f6aaf3c89d2bcd402e8058e4904c23fa2b0bd58f26dd584603480651d2243f4130912ca2c3468412c9160a36720d44128419105907d60fa84d6a0ef01a40328ead22d6098c89a438384ba09648a041f583ea46cc90641f58196032405d806900ca18fc19e9611095a0c4475b91a104d245c20f4c06900ca07a4497897b1296258446d84b30c4a15343cf87a10eee1e1425f84cd085a10bc75e41e980d601a40339617124a257440688cf120e228c2d48623062e440c83b919d1ff215340fa81e901fa105c3d086b50e4e0e0c19a5617ac2e24ac4919615ac2a1532b0bc06b00d216a420c919cac2b12cc3cf87a10e321ddc3c284bf26160ff44628897062e0c94b09c2330b11584698082492c1f231446b88cf2c1a2322980c97b1296236c48888ad062e15343cf87a10f521c643c28749064a095c1d989610966189419884cea367032c06385410cfe02ecb0784ad00ca3b7403591fd00ce423406480bb00b6009400b825d04b247148a88311061a0a94158828f06ee46cc7c48659059600dc06b850f09e613d4206920721be47dc240845503864c02b07c0cb017601a4256917eac1b12cc985960b8a9a58263c0879ca41b4834b03c0cb017612b296dc4b32c0a4b6c96a560582464c32b01c01d265d52b60df94acac03013403f55ff893a1092afec46b2bf70fc422841978592036c9a34005a62a4cba001c34b052600140cb8003001e4e1a002c6e10dbe1c243578277000a026aafcc4e5033557de04480871d860d9473d538785864e1aafac1c302020522942c501250957ce165824cabe304440a953b5838604040d58157276957be072928aabdb08242518576abd7019c03295e9840e061aaf3c811104e049c40b489d913a21040918858913b048408f889cabcb01a4997802901a5578e3c581b4abc3185431655df8d124acaaeec04900fd576e2f885f32b2557660e982e0abaf17ec26049438b7a250c2db55d5889611eaa96c5830b020164a9655d384fe16e2ae8c5c301321eac3b88460ab9f146c27347738ee6496aae6c3850769572e02980aea553183c95455c99d5a45e4217917aab8f1a1c32155c58f4e17dc260507da0fa45ac19891beab8714542a855c18126023494f55bf82424c32adec37b0ced3dee14b8f7aab773cfc22a909caaeb031405c8093011a55d2adcc3230c1156de1038188ab6b49a433055b38a2a171433d55b18a8219ea7dccfcd1f7206b479055a18a1a5682ad2d5a5064d56be18b811f064d56b618b8326ab573f1c0d68f188fd3182c1c587e8910b221432852a9a5524daaad4c7d52b4f1c649b555a58e421f7c31855a38c32567aad0c093011e14d4284559f8c165362450c59f0b052176ac7882a908b048c415c4b50981205640a88451032049c41548458242047c4504815902a2114091885cab3b07b47ea559b8e3e1df42605599824e0c9cacbc71f0efa4c32acac625027a048426792db0981564e2609591864e563e390877eab1b023404882bcab170064014823cab131e942a855878f561a642ef47c38f861eaaac2d58511c20e04461558586fa0e2c48f55838576030e06180b9062155e6abc862cab031eacabfc6990bc555f632687a6aaf716fc3e555678e42559aabcc69d0fbd55de04980910b7955d62568478aae70c6497655718a3613a2ab7c69b09813d2e0d881ab1e9555b634c87aaaa1f543c360556b8f2212faab4c65707bd559e3ef862c9eb706bc7ad422f845e1822ab2c547017a12aaab1c0f70955558603082190d15557e24283e90b2a108aaaec1010d69556e04584830ec555661349184aaaf036c0708e2caaab07641b281a2aaa7186c330555181e6553e0e980d2aa9b03cc0ea80d2aa971274215554985ae0c32aa3c48f0951551616b82a52a87089c146554183a60b6c1e283a2aa7f03b4a12525f8fae497aa9ec4b509d154ee17080d3011e0dbaa9cc2fd24f154de2f095358d321f6aa51d4a3083d) (ReplayFast.packedGroup 6 0x1a4033949f0862599cb038fad1fe6072c9518f2b08e651b412e9006a547581cb399007254651b6b0e83d187a251b2951c0691fe6019c7d68453018e016c010850f254606947e983331f8159ce034825d1fe5599e06580bb2ccd527e03280cb017659ca80ec06b203a527c81556758c7e060426d566b877e5872a4fc3c92cc60c0a8eac5c70b2d40a634d8632a03b0f2418182232c0e598c2b1806b0ad219642b58025002e3f44206806500d6393c0338fab039601a47f78515018e016c229846308de40a4793808b09060ccc7de948b00ca01ac72780dd00ce3eac0348fef019202ec02d834906e60dd41ac830f203a401419894aa8667056c06e8332879301ac1e49067acb24042817c72106550f2603283c9204b596472543c984460f2418180cb0176019c218902520ce424c265902f0959419e812843107920c0c111806900ce15fcb03902f099641ac12c9066a05f0ff44ae84d3128a259c8178632a04b0f2403283030446032c05d80671f4e132c256856b030a414c41643c980ca01a41e496751db90f2603591fc86070c0c0128021002e0f24288840d026e40921e4c3c90606032c05d84a708da5964812c06b00ca3954816842f204936560f885528667040419943c980d64904b4d80692d2e10bcb35430380ca0f24181968f1e05220612e91d486070f24111806706063654b0396a1085e10c4b51960f04460f241818d952c0e5a8421784312d465a4411196a107920c0c6ca9607085e10c4b51888104ba4022440c4cb0a2a032c05d969d09522204a4f56a38a2a032c05d806900ce3fd48399195234e5a7426596a2ad4301ac034919b079201acb5091d6ad47220425456a184ba0c0ab2fc62d261f4c3c1934d978192031c34486810755365618183c900d246044b5c25d238d0c0e0328edf2c0e597c1e482230a2a01ac03380652d3a3b4c77d8e6f090e072c26596a100ca167c4068d9500d23ae46cb80671cde01ac77d805b0cb25a642b7863d0d02241c749896712d60c0c1d8832f0f755a8603280691d720f24b4fced304be3c32440c57f08de0afc44086590b3e18f4344868112ce241c4b582df2a6a4dd2b4ec6552d0e15d2b4cc6890cb20f2c2ba565f80ca39521e4c2232cbe5a6490583c92c395a6632a85150196032405d84ad0aea0f34a38565f84460194b4c8edf2416032c05d806b095a47fc905806700ca423c265856f031a597c416569bad2a5a5ab4cc65907a25872919d2330866492291fc42f086248fab4bc0651e055a56218924ea93f0974a4f5693a34e5a4612e91e4ad1f01a4b10568d84b2456ab45c2fd122d5a26175825d2271451612c91448abf1a2406493010abe58748ef5301a6024932b43c17312b95a1601280170a221032b41c37503455a061e49470acff095c766567d8c4e1902b3dd5672b5959e606480bb061959de77f84551c71088eb2c8222aceb45fc218921fa41e15fca2451d3a43e51d48e9566382f62572b1fc021002e055409a544984b245427f1c7d50e3256b2111c22300d63f8c815502f8faa1ddc2625027804a005c2064fe380d6088c81796070ab640b2111c0cb0176088c2188fe3207e40e4a1590409fc7088cb318223085e01a481394491fe63f8c81154498ab64094034857f2c7d409e0348ff7204e15fc12c8fe687d7032c05d84a8866706b4a24422380ca395cb3b822303d2137472a422380ca59d472a422184460884300432f8b2a0b4c9a39345084600441f683eb26b60ccc197862d0c021f4ab3bc0651c9659dc72181811ca959de0328e5700ce07940c396512ceb156c7295673895a394a3acc759268a4ab49a38009028959c62168ef2ac4f589c75e566f90da07c448b566d8eca1be2b35d19f247259a62bf825922bd599e2569038accb1c64195564f818e02ecb275663885e581c81180691fe63f8e2bf82591fc559868ff84312429597e847815b222959768fe965b885e47da83bc38320ed59660108017026d51260428037013a1ab435486cd0ec609140a150bf836251227a4cf49217e06bc7ab4f49836206ac7a4565780d6019c82c81591fa15956309865eaca7112c2db414786620b440a3565183d21352b27c181042559361f4843eaabb070caae5499818e5262a09c4b5097e1dd496e935709d206aca0981f706fe0d32b25c7d50e320c92b24c3312665390673a8e431c4e06b47204e75ac9238b40d78e74ac9306c40d58e2aa8930274a24812ca593189c964564789664c2ab22c4192021590e491812710a1414e033806520a559062d78efcac7f3fd412c8fe4ac7b048c262543f862e50fab1bc2ff077152961f194a4a27301ac03480651d6644de89b826322d907d603480651d6e44e4131917083d307a40fa9636ac77095c12c8ed2ac734d0c3e356119d72584489d56378196032405d806900ca0c4425696339e0658868cf961584ba477a0fac1e900d207d4b03919eac23098c8b9481b9296092446441f583d2032c05d806503ea12b478141f583ea07a4b03806721560cf412e91df079e44ac0ad881aac1f09748415301a8e2478a40dd621103548360328f0aa3e7233c451825d04b20cc4197943ea31b0e148c641f583d207d4909513192c2092446741f58196031c0fa867f0a8d07d606580c70c8a189c2a341e98196031c0fa854703d1414e77790531c96019c03290b382ae)))) (q (q (ReplayFast.packedGroup 6 0x1ac4b3c82b10fb11ac6035806921f600e47ab80d70d621c1c356809b051e42243ecc25921dd1c1e035806720b203f403490fb022e595c3669491223251d489046b180d63d5c033905901fa01a487d81172cae00e406480c7017600847a481a306921c1c88c81c905a20cc4a4886d104b21cec877838f075e0c2414782a50d624412383c021018e068c1a480c9017601ac1df9555220a4ee4358c06900d643ec10f82cb01ae021402d93990e0e1c2434786b104b21f6413090ef07fe449c2bf911a8dbb088c1d4806900d6097487d43a987521b7444082228dbb0bac7d483a9044604bc0ae80dd022e01ac034806700ca016c40881852042466485090e50dba53cc1a48f95075e0efc9c792209f2b057401c806700d64284034919901ba032406380bb04b2456c18482b12a8a0a3c7ca91b701364edc9dd92208dbb06f407e815d01ba00e436e86d90d8e1b3412c812b29221f9c18b9440a043088c0978021018e068c1a4806b00d2466481082d105964884aaa91b6a04301ac034919901ba00e400b802304b2456c11e828f05620a947ca9505236d3ea61d48223025e01ac03481b123323e5444093512d1922060358069110246627cbc0c9018e0d641d14803818e02ec01080172d0602a21d4c0cb0192031c05d806b00ce200c0de81bb037e07048459049212a42947cb949907760d641d4853509593e5e40181bd00ce01ac0e090a52506581a401c0cb0176200c2564f8d8d9a03f43f382410d1d37beb44806b218d200e111812f0176005c7c688031bde02ac23780a9056a161a6f7d02102ba019408b80671b46061c4084da38ac63ea2401c223025e057401c86f30d56045c035806900ce019402d8def1f2e2044401818709a6216442f886d0c1a12cc30b85b10c5a1f6c3e987610f0210d42688403080203f47d6868d1ede368c1104def844604bc06e80390de61aac06580bb20ce37bc9e9809ca18f451489c5089802e50a27c3c0c901763e061e883089bdf195c03580c900d23e1c7b7825d1bde3e02833c0c9018e02ec0358069004206c47a48f6f034609741b9837520cd3e362a58223025e057406e80c9018e02ec035802103f207ec0d883af20423d240d18f9706ea0d647c683b120cf0c247c04f97818e0084035812f044640847a481a50a1a06c403586590ad23e5a810d0210176005c0558511022e019c0328fa9204b061caf350218176005c05481ab018e01ac0348021056a0dd40d190c704b243427d6c1b11f594076044821f0d193fb601e8fad81b20272773c6c70db93a361ac81a28447019403582231df1221e342926e865f06c4a274223844601ac0329640844701940358223065e3bea199c03d01b242fa197c59f00ca01ac76d84370ec21f6c319806500d618fc2b480bb019612a428880671cd201a475988dd06623b9ca3a8ecd0cb2032406383bb07465a2c1ba88868447019403596071df104be06580bb025e12b419780651dba0ccc1978223060537b60328e90860701ac0328ef92ce23c1a111cfed060605eca01812f865e0ccc181822300d601946f6812f1f5a407474696871c9d4076032901d1c9a5a1c745501d80ca40742b596631c8540761f184870a96032c064806500b63fb48018e9102f6072c26594091c724a24768901d0eb61cf4211852f0b2a196c2ea8f08a03b021416280db0d7d3eb6097832f06060194743856b1db904be1978065204a0cbc181806b00ca04bcb318e4e9f5315a432c412f86060cbc7d48021002e158c0978fec9f53088c1818333065e3ea432c85692006132c7d6500380ce01947364fad86660cbc1818fa90cb215a47f686891f593fb60328e529f5b241c0bd882d03d6217a7d4cfa900ca10b4b318e4c9f5301942c38fa92cb239627d4c657002e008c31f823d2bbe0d026f7c3d128e137b6197830300d2019475696631c8d0cbe181806b00d20cbc6f6917b2cc63fba6f6c32f060601ac6f68def20ce158c064806b2cc63eb41e88fa89f5b51c47d4c25d200937beb038ded865e0c0c03591fd2cc640aa406c297013d1fd62b59606865f01d419743c9858a1fd2197c431085e088c1998303019602ec0358fa907925974256806922f237bc6f684cb0396121c02d856b105a443c26980dd101a09744b3832f0c6654d42f243c986060ccc21783c900d240740bd8fed1f5a1444a36825d200540761118303066610bc7d48ff3899620b27d6d60720453ea60338021002e42240978fa8879310bc1998223019602ec03383c900ea20b426584a921390f261818333085e0f240bd8333019602ec03584a92cb90f2606580bb0952408a199c025002e10341e483030042005c09783329e63019c03281c103963972728c74907650cce2298223203a121c1e483030a2a031c034805b1fe614447d681cb0996527c728843120723fe4231846f0ad615a481a8f311fb2196404580d702b60ccc0a38fc529ee4082728c453090e01a4032805b1ca6391c72c84630b1e39443f583e90eaa5a463b28440a93f088c80e830307923fcc7d684cb07fa167c31f949f08721d843ed863312cd527e1e4949f1fe55a3e78d967384ba3c7aa4fc51128da15fca4f80692ccf09741318fdaa93f01a47f492a384b23f7a7d6c5110192019c7d685690cb24a8cb408fa4a547019c0328e3f00d209747d14ff38446407424383c90606) (q (ReplayFast.packedGroup 6 0x86c0fa8223086210bc26e823f030201a410e910321f215fc87587d904c643d210ec1f509ba08fc06580c901760874a3884ad0ac60f4210ec21b09ba08fc111821d03020974218910d04b215fc876421d8436088c21784dd047e060412e9106843707d426e80cb0176086c2b184ac843707d41118431085e04bc26e823f019602ec10d825d095a06f406e803902aa03f40648025002e152c2ad856909c608742068453065e157c1d494911f1e51d47c1455f81ba032405d86cd0dea07ec12c83af06223e142bf8f60843b06f407e821d0d9a1bd40fc81fb03620ebca388f7e89c7152c0de80dd019202ec00b9049043a1b3437a81fb04b20ebc0548311286e450a10ec3a92922474a10dc0dd03ea088c218842f025e00e40aa84dd2c0e15a4269821b0176005c05580a908de50dc2c3421b89ba156c2a581bd025e03f4111806904363db48cb81b1264a0ea210dc4dd0ab6152c0de812f01fa088c034805b004a005c206845308c6157c358857f065e36746cd8f711eee3d7c24083e909960ea44b386cb0da618cc3b2868d0eb61f5421f821d04361fac27186150f991ac607e8f7923563eb4a5883a88abf02140458f7083eb088c218842f025e137411f818100d21ac471d8f010abe1f848d0919328da15fc0fa47e184ba1f8412c8f4c8fc3097421887e123c20ac47c347e1885e15fca36825d239d157e21784311002157c7c8857f1f3d157e218842f00d21f842af91a08fc306c404280dd0072016c00b80230fc21b2c355941501351f860de80dd007203f43f387e1048a09042088415265120062188069100245827a6d46d228d3c06217843100d23c0271dc12f044608fc26e86b1086210bc0c0815500d238ec780d11d21fa44b42bf825921e138ee111843109ba04bc07e8e3b08e63c041d496509e03009400b840d08a600e403486cb0d563eb47b98f9f04b215fc7b24e3b89ba08fc111842f086248f4400c63f09a91ac621781810196031c01280210d62143428896850aaa0694228911d2476438c91a84cb09ca4ed2358c42f08621ac471d961d00d2200271dc06907a220068f091cf22e215fc12c91468d6310c421782eb00d209748d081f50abf15fc8c9452f897a182226ec12f022e01a426e88010a5e467c2af95eb2c3a58522afc80104461374217852f24725a14034919f025e056411f8ff30abe15ec71d86b123bd38ee034825d233d157e12e855e8a5f04bc2978e3a9ccb06c40d58f4c9c77019408b8067204914be400822309ba04bc0ac823f0ace15842979699105a132c71d452f825e045c40095eb0ac2152c11184dd02b203f42978e3b819201a48d2825d260114be06480c700d2072c24384cb0752241c369873d119e14bc32d8385075647cc8c54801819602ec256822309ba10bc91c8069233e59a4b4d452b824e251226ec12f0446045c033806509ba14ac0c38801082a20b2400c4dd00ca04bc08b80670a56061c4008e9300d23ae411f82231c760cc47769697037a01a40328eb901fa032c05d805b28ea3b4c16280e1016e1ad437b84cb241a12b406480c7017601942a581fb03f20ebc0d583ab293639f271dc801037a01940348eb901fa032405d805b0fce1b2c732933301b203847818e3b1da6412477a83e3008a407476282a70619399603480651d720b141688ed32cd63bb2295c0651e061374111812f019602ec29584ac91af0ee42a988818f4a1d1a295c0fd018e02ec0328021002e152c2b08f0b0396121c26583a90da61cf442f852b09c2069473e81af09ca38ec780883188ce02aa26ec065044604bc06380bb02aa055c7498f0309ba084c2b08f0b099620c226ec8812c0d08fe0978065047e137446b81591dbd235e26e8067211d13760978117047e414c032806709ba39943fa88d689bb04bc08b823f20a60554111806502b241642658ee10aba07a426e5059847e20c4097423f80ca08fc82c8edca0cf0cc44675059819602ec82c84ac849700f404280fd037a3eb406c86ad0d521b3434787630496050a82cd059047e01942b58edea0b30194033823f1cca088c0978117030a20b476f84cb0ab63b82824c0cb0176504211fc073047d11ce012801708e6103211fc223086201ac034823f2cba487c8bf50218afe454211fc223085e032c06480bb00d208fc8fc917904ba47047c6c30d28e212b42b195de847f08fc3ec857f20ed1f6606580c9017651c425484ad061a11b4aef423f844610c406580bb047e4824383c463095108fe1118431025e01a48c2825d239209648ab8067212603f403596610072016c045848107d208fc36587f5222e1f9c0de8f8d048a4d1a11fc067212601a48c280c90176016c346901d048208fc8da9333054a06f40e48309222e0f148fa43a98396132c0a242238e0e01ac11183a9019602ec9e191fc8e0f01ac8ff8223875201ac358870723ae1c1c3ec82229eaf09748ce4def804a005c231840c8e0f1c1c11183a90d621fd47ab857f1bdd3ea614b809a9f2b072c0a14f578d6201ac034961f233a09748ec47078752088c035870724661fd436e4707844601ac1d487072cea4902440c2072bcd1c1eb0385610ace1fd4b4c87068fb301ac03487d88e0f1ac403580690e0e52843ecc25d23351c1e2b5964e8dbb48c421992428d630f3cb0e43a9844604bc03580690752444487d86dd2212) (ReplayFast.packedGroup 6 0x1b1e06580bb004a005c361c4a7081a07d226ec065016a019c19796071cd90fae0d88fa8865f02d411f8223025e13743618da30ab615ac06480c700ce0cbc36381bb037e070482683eb21311b1e03380c9018e417c0e381cd208641541f5c35907760e8a197c56b00ce01a4197904f04360974828432f885e01a4033832f07d641b410d825d20fd0fae033806920923cdc10d825d1e750cbe0ae80dd0072152c197845307d51b0e26e855b0ad6019c03280b5044604bc72e8e711e62368c36386c31c511b1e243806700ca02ec00b90490156200c733845308ce396c1f18e6b01fe06ac272843f0ed20662361c06700ca02d426e856b0ab639c47988e5d0ac6152c097803d01b206c4361828f113a525a361c065016a019c0348e61047e032405d90891cbe095c7c08e6289bb019c05a80651cda088c05a81f500ce01a421890ad20e215fc12c906883eb019c801842f213902d626e823f03ea02d21afc4b5097d02d626e8223025e0d7c05a815900d2019436186c70b1e3adc3fa8e808d8f252c09188ac8d87019478387f51d2d1a3e3bb879f0aa50d7e0978157016b02d48d982228497197c9358630843b00f419741f58c7e136c05ac4dd025e08fc11181f5043a092c05a43038d520fa4ab040b583020554034806500b6009400b835f06063adc74880b508a61032181c35f07fa06040aa902708a6086c181431ba9ca154a181c03d010a03f4034806500b60c0c7408eab1d6a06f40d880d91f5a12041f490bf0d5a1aa435786c70d9a1a3c36c874b0ec61bdc09583a9063610fc161941286070254032805b016a3a147479557058a12041f4830303963a542ad96508607016c05a803d012a021407e806500424ccc18183310d564074744809d1d06555473a40b5807a021407e81bd01b202d47d6435f8302055407e80cb018e01a4032805b06be41248138e371c5a38c4229808b09020fa40de821b1c6a038416287cd0606132c3b28e3d087e1ac62ad948486bf06040328e911c7211cc1af946d1da10d7e23981bd00ca3bfc240808b00d23adc0aa80fd00b6038416287cd0da64ccc26583311dd659442a58d9703f207ec0d583af0cb23e5c73d424b843a009400b840d043a08fc234946d06bd02d635686ab0d9a0c0c0a280b50822092a1afc21d08d637bc0fa806506be021471c435f843a13746f781f5047e06040328e91043a11ac2298def03ea01941af8e388abf14040d2435f837a07d40aa812f01fa088c034806500b606c406c8fed0d560c0c75b82c51da108760fa84dd047e04bc111855f043a1ac4b03815503020d7c36880fd0a96156c3f083e3008a0fac0de806508a6119c36180b3090e0cbc71e46c380d2019402d86c31d56092c71a46c3837a03f4034806501c20cbc71886c31c791f860de806900ca3ac47658ef7058a038426584870d691b4607e80bb00d2019400b8e811d0a0b14b03855b1d2a072c24384cb0d6a20c4aab46b1844613740fa821d06be157c11f818102aa04bc07e806900ca016c35886d109020fa43f08eb11d163b2c77282c5037a0384b2447e181fa01a4032805b008a1f847408e851d120b140e4949106624ccc36595570d1a407410c8e83274e39fa3f0c04501fa01a4032805b037a1f847648eab29220cc416886cb26661a3480e80d904323afc71a93a71d391f860de842d01fa01a4032805b01c21f8475e8eaf0c7e0ec416386d3279207ea3f0c0e1037a03f406580bb00b60b1499987cd099650ac48846d180d2019402d8e8f1d6a3b3c77481bd01c20b141d886d303f6152cb0346b1844613740fa821d06be157c11f818102aa04bc07e80c900d2019402d80230d623a3c75a8ef11d9e06f41f1804501c20b1418186db0d561a3480e82191d823a8c3688313051a39e41a481ab29e51b4614782ab295e38da358c23f044613740fa821d0abe04bc06480c709021ac41dd86d1074602ec00b837501511b4632b835f0302055407e80cb017601a4032847b094e156c3688eb11d963bdc16284cb1d161f360de80e10d691b4632b847b018e008474680651cea216420188548d631374358821c8d87072c26580e1058a1ad21afc35f0d63032c05d83c39b4612b21afc087010a0224063806500420f0c7158e3306be068a1e1c087011602ec0328017100602ac2338e7886071b2c35886b6843b088c0fa80650abe3b4426e823f025e1b0c71c8801043a0b140c08ded01c206f40aa80fd018e0194010830329220cc436886cd0e761bd4a5681f7069206ac0d18e7a86070194779804507c60c0c31f81811bda06f410e967102aa03f402d8eeb0f9a0f0c3f081f70da601947758d93010e203cafb8807100a49b440447e180ca031c05d8021002e06ac05480ab0b0e39eca1b850f03491f360de80fd00ca016c40586d303f607dc2a587e10f9a3b0c80e86b6900301940fa855f05fe3b423f0c065004206acaaa8e7a8d87088c0fa821d00ca157c76882c509ba08fc0c08ded01c206f40aa812f01fa016c042803d03621b4c0fc81f70a960ec47798eeb07c61f343b1824b0d86100c09647cd80ca032c0638489090e3c249f58f048da71bd437886cd0ec61ac620a81448abf07d426e823f030205540978065043637b40de96792c3a161c14783af056238e4271c03d03620364a26421d80d2019475b421b8196032405d8f8c83eb))) (q (ReplayFast.packedGroup 6 0x1822a68c517211249729a0c05f268152d618a8324a95f58ac33054ad8a4a5952a51c2370649527e83483852c555276292865ea9374a9c11e50c5896e4312a4cc23723654e1e3259386a92f1e9c3a083b8a8db17142f0445d81321172a27c4191cf55136266930f8f0a1e3a8dbc67f236d3b061b98ec10d064c3aa20c04f015106ce0f681b2a237047c0f5911aa85745fc12e8edca853185430b8d7a8c5f182c3175415895e18c2696c317023e34b40db54138132534aa08c281057950260f895cca807183c8b053eb870a49e29e9c4b716ad4f461c2943ea79312dc6ab53b98cae06941b753b7896635c29d3c60d0f4d4e3e09184c0a6fb1c849be5387896a48229bec5f306494d9e13982bca6a307c488d531b8242275a987c39911594c06ac884c4a5c700749bf52e18a42197a95ec19f0742141c3018678a4db09242ce523f8f321f4a767c23307fa3b3a91dc249083245b291ac1f1077146e63d291b8a4671d249ca52318466160a910c4b32b3656b290fc5030c114826306956aa3eb048c4cf50eba1d649828f9d5912c0947569308b8ca3a707c40f589d0a36f189c33a51b580a202ba8d9c3170649465e1fc8608a05f40bc328517186e604e222fc09908bd4586a688650a2b7180c2835157a4e20a828a3c127208d451605a88c4a28701440555139862e443a89bc2eb056d44762468570a08f576c823511b870a3fb288bc0eb01551a3e34784c4a21f08cc19251098976068428351058c0a38aa87ec71f0e421df432885f709853cfe0938f3e9d17049c74584c2a1f34d9c3ff48ad915a19e287acc45070a357a877d2b906d207640d250ed86820612875c3172c95439605382baa1c7049ca8850c7a5ca4c327c6cf8d0c61431629284e6a17f187429292aaa143033c1d5509f86ee04e284ec67f1d61426e05a8936a13302d449948fb816a23ea849c60b0c1e22ca845c881077142263c69516a10300bc00f8134a0ff4dac83bd58f097d41c60918326a0db1c642ff8324a0d3187c1c28660a0b31a0c33a50578c9a414e3079572a09f0fc42c04f098b4220d478487f8a09b1684af047bb8b8e16843dd504b83ae04340d250498466161a823c631204f1f54812c7190eee3a3280ec23320370ff42c3500381ea12b27f9d64b0c653fb638d95ac9d830e647604fe383e206e27d6cecb09813ea63c884c2906b186c41a4f97a5ae0caa7c8cba7070a2e027c7c13d25c126b6093812313593e36b3287d49f07049c7c14f878a4a35d24cec127024626727c1c1f11f0356b47bfc98f07713d6e2598f5a9eef4b5c3c74f73839e0f6a418c83103193b063418ec09ee35374977936a9edb049c9864f65824e07c47b0c68f26193d6e0938f5a9ebf049c20c902c9eb7185ca894f4d9fc6498279fc7212b593cf618b8127261e498279bc40b0476161a798d00d2036197480b4f098fae4dd2751c61f070a3a8a782c20709b53c06305860d17bd3bfe2e395529def073c0694ef1a5ae56b2361c58f0d853bae32487a70faa4dd244bc0b5112d3ba632486132b3d3b9617f95329da3049c7674851816a2142767c4c51d97563c1954ec9816a248a761c1f3132d3b062da867a9d6b049c0f88fd49d63189c33c4eaf820e04da751c249047d3a3e0e782109d1b1304745c5ff064d3a2632694ee910b183409388849d074df43194003858e000a73fc0d9292d1aee0e286ba87d703841f5421d81b2087273dc61b23a939e606d9386832f02140cb4e7589225592406c1cb296900fe01f880c9cdb10c4b384e6ba47e48ca0e3c1c72bf1399e28795d49ccb03dcaa34e6183aa537a72fc2db2aa1397625995949cb700f4a5744ef896e13ba13bc2cd04ed38f624087f08fdb0b3c3f647eb80c61faa116c22d04a138ee0bf84728793076c1e4455f83b6157a71cc03d1f5938de16e92889c630e143da4e2d83c24f423f3c05f0fcd38ae1b992bc9c5319fcb3e4def808e57ba27fc1db09fd37b633f92e29b3b05ac9584d9b810e0224a6e4d97893e0b8c0694d938936109a696d2d9064d2446324864b12f122b63028368913b0bac1ed469b8d36499a42cd271053d00361cc8676800f0b641294001800e000400694a290ab0894128483182a2515c0c7480b81d602b2404c21f2be5201e3408678900b015409b48038eee1302400ce651eb643123fac0f701e615ca3f0c5ad0b4a34b23b4c7691e051f6607783108ed35a5492046d3824e1dba368c16f283d1b1e072949c8d87184c98d865e8a8b0eb41d5837306dd137689b825d228911ce07680808793125c2808544865f11242db4303850a0ada11fc5c70cc21fe439387ad066a17f42cc422380a602a210dc04d00f107d60778080825f020403f80c1003e109205ac067025e01a405a822303ea41cc855842f213e1f64b0741f580ce0194737412f80ce019405a823f04460cbc09781f51cba1fd473641f5819602ec01280170d8610bc36980c70176019c0fa905b030208320fac0670fea11b482b412f865e019c05a823f044604bc03484dd007210bc21886c708e607d4b0386d083eb114c033806900b6143ca4c81f508da11948368f3d208e426c10d808509020f2483f41f588a601a403381f520e242b479f904b08d215fc0428fad01fe42a4181906888e71b1c369847308e207d2369c0cb017612b403380690da341c4a36825d2101) (q (ReplayFast.packedGroup 6 0x3ac633f8eb0828f01840a3533380be4ccaa55c1bf29551d6602f8758af3b06f4bad555d810e55727bfcf7f26dd5e6e183830501a55de6340850d2ef15646b0283192b215e663a093709d63189c33a82e91d615e5e9619732aa6b54d431857958b664922bc9cdef05715e46093936eaf1f134c322578d80ae1032bc5c5390aed5e2607a9364a6234c4496c936ea9df19dc17194ef06da044c0d2578784125dea1dbc2fd076d5e1608f95a4af071684b8b5781896a048426092e526215dfe1eb977d85ba5532bbdc39d0736034abbcc5350aed54161b99504ad9b5b34bac577783e2153abbad0151dbe056484757578a361ed277ad763061939ae7358ef52eae3c32001c0db0005398e0ae81571cc55dce36d86a2aee312d4261576f8a2a15d2bb6c38113b142ce11c85829ddf14849a54e879dde3a1c8598e4aaecf0c64bb351af85220eca89fc27328893dee8d78f7b227d5dae2db84632a595d7e049975eaed30e141c08b0caecf0e041a7576586fa2e42bb1c2d705ba16e2ba5c5832e965ae602c85808dfb033437e422984525ae2bb0c1d7021a0532a5ec02d29795d7e1f880329dd7182c775505da0ba3f5472a815b1f5d5d761248d60aeb703f40a2505d9d2639bc0ae905c9d27055c0ac8e9287f30fe4228471b8e360c921fdc60707f53c063078f00ad275a4c78655218c3e5482bacc38107695d5e2168efaaeab47c4909865d242d4ede9e493b71ab928de51b901eae6f0e046014e9f8b860a8a1c1d7371d3e0e0c89a5753846e09aaba8c23726d55d3e66e8381193d5d360888608ae9716f4ba4d3a50b055d160ef818cae6f5d14b9b44a78922129a935c61324d5092e309824aae8f46048a982591dbd5d1613182571d595d0e25b852526153b8e77191c904ba4612ba0cca126d62f82744c60f1d115cfe1c0838518115cf64e78525139928de51b9096ae770e041a656d386fa280251bc1591dd928beb698a370a4a28bab9cca3d0a2e28d2b9bd16b07063b1ab9ac32326bd00060318000ae67015c09a539198e20e2c60c466587020d349c88664ae63325c2928c98ae5f1c9c3fc572d8212042c3045715ae2a45ac1308ec6ab8b1834ae2572b86320c5c6065729ab524dd2978d2f120d15c9e12492c6ae4b0bfcb1646bb843e1aeab91c3811dfd5c861248d8aae3f1c84325971d8b7e1942b8dd6b70bc95996b3287beae3316fca9957178b7e18baa14c62d26ea50a2b8ac25f04d23ab2b89cb7f07162e4ab88cba104922df2b87c5bf2b3d5c369bd92568f870bfc3e1570b85fe2ed2b84c4a90ae55c1e92b8bd0ae0b19c430457038c5616cab80c0bf017a0eaa1fdc3fb2a195bfe1bd889cadfb0b6c1d556fb870a0ecab77c4b5096633828c5d1cb1dda09748c556a5ad4a1f9232fc61d2dde197a987c4b7261d549630e8525096e549432f48f58d0a134c47a53d3896a4f4ab7cce2925925bde269833ea79312d49e454ef873e53bc1b456f58946128406956f3846e43aab78c77509815bbe3c484ceaddb17fc274565d8a2a5972b75c6170c32313ab74c155068d5b9e17c8270adcb1d2c35456e38a2a171433e530f8c4a4c3ab70d58f09855b7eb528716a61f04f498755b5ac821182987d30f09d11ef6ada87bcadbb187425b85252a4a4bcab6dcc59070a360a838c31720e15b660ac9082929b25342a756d79c624bc697891b2adab187430f8b86ada7146c2908a2ca7b34f642f356d1ad6e0ecaa36c2fd2a721e9c1bd87bf28da37b2b67c2e31bd95b364c78326ad971c6436a56c984921662b63c67f1bda127c758530fa61e133ab62c4970a815b0e0919656ad834b5ca4c54f38c4e53cab5fc13d02c15af61249172ad770be42f2559182465642b5cc58100b208f2935c63124d61982b5bc6990e895ad6ab180f701a20c3aad8c0d105c656c2b59c49f0a8156c634195b0ad6304440a75609ac121532b57c0751e055ab617f8b2ead574c3c92e5535aa6a179a919d2330ca15aa617c85e0ad4f0bf43e1558185fa5602b52d2dd09d15466a8c92c4ad474be41af56a181b21aac72d569d8c825a6e19e84d6ad2f148441a56958f4a1f1ab46c51503d15a2e1bd9370ad1312dc28b92d4ad0f100c9045685862a443a4b9c36f12e60daab41c61b1a3159f60168031097947ce09191f2ac97183cb2556798b3259d63cc87bca9bf00c4a6f42fb85f60bbc05b567185ee1782b35c233054559a60608546ab8b15343cf87772b89598e20192c4acc314542a6565d8b8a19d2b2bc31725d91d36345874d080d594628a8678ac9f145433a564b862e1b04b24d2d7294559063b8877aac3f4b2c3185275a4ea54f2b0ec01d00621032a6cd4f50e420c942fc85f329b155c625a9570ac2b16cc2c056078812161aafcc5c10c5d57de30c8615189157ce30f8660abdf0be414e423f8c3e08faaf5c2f70765578605a8824abab478c12b91a4ab2b14fc90954df805a12f4a6f5573aa1a0da2ab5c02304620a1c069496ba30225ac76f55658c2650a2844d39d0a2e4222ab0c497093246daaabc6190c2e2e1aaa9c5ab0b462feaaa8d55117e6145c5f555518a42146c5f14e838c163a0aa8bc08f01220db2a89c49f2535543618f832100654bb630792eca20b4414a72550587320f62a7ac7df29e953de23d80eb095953ce33f950ca9df0b8c33b54e58d060e6433c54df863e) (ReplayFast.packedGroup 6 0x164e086855e878f0f1c1de86588a57072ca18451f82ba056c7d242158832381a109c7770eb9050e349805b042a451428f814303d219fc94885150cf202d4109813d1049084e034806700ca39bc83990ab28ea583a0a1c52b028624ac8a2813d0a3e031c05d82130686208c88a81f11021050e8a2852b027a147c02d806902860e641a29181066247c2295c51f00ce0d14847451fa28a016c26c88972bc204f433f821503d2145433c837b0c4a02d418b83370e4a1ddcb0289228993565c9b7422186f659420a1c8171072207c93387d50e321ddc9b588db104d016e110892b00b6050c45c84c924cd088602d81431256499c11084c98a424b2a110c05b0286499c3ea87770a3d050e02d88a3128a411c295885e80b71a4c495805b116622e429081e880b7050c02d892b00d601a4033860f0442189418b813d099207a429089570966048cb028da91f563e8c3ba86010b262632264c05b044204f406580c70a8e24ac03397a527524242110c05b02aa5ec449588df03d1050eb1f805b8286032c06385471256088402d84c903d222cc46e817b022e25444c886c30ede1e0c19897a289935ea4495405b8442050c06580c70a8e24ac26480b500b65e9c0f4405b830201ac034806700ca016c84989912f4a203c45989510ee61b4c48b881b11ba5b5c12b962c903722fc48b46d38f0602d40348065075e23740a086d306623aecbda8ff68da71b4c3b7812910351e0e259861d00d601a40338065099e197c7389075214a1e0c244859501ba1ddca5292c4903705049ae8ebb0c3a0cc4b1847739d2a3f5c880912520be00e408e877289930884495806700ca06140f284c92f4a22cc4a886c38a9e1e7c3bb97b92619132649597a903d10886264892a8287032c0638547125659640a18220899320e441e81e88443019c032818b2eea20f49094143acb2032c0638547125601ac034806721361924416860b0c2653843e992690d261484331920d248e4694857903d10360b4426486c301fa07240ac8143044250f2416d09b2cb2032c0638547042a019c03288411146259c4a28867105a048c7d7888d20b9219e06480c7017601a4032891306220eac433918a911b031c05d8069105a084c09183c1203e419c7fa4841925601ac034806700ca016c29081e9241a491c8d290af207a386c407803902b203f441c818703ca25443b9c4c90c3a1484324854f0f3e1e743bb926904424b1433183e3287252421f6c5bf0ee508561f6892b108208540f488b3112623744a8888d03ca153c483879e911b07a4308892b111a23744a8806900ca59bc48049078e321ddc46d91b2920312cc2a7879f0f421ea438c87850e9246cc26783b9076a0cc41318e80917f264406480c700d223741d5918c9127210410a81e912cd0856420892b042a5eac4b34215912621041f6898706822374495806b117e59bc10a9110917f01a403384cb049241aa449d7ab12552236495891703d2189c48d8521120d21061f688411126184448388bf21d608cc31887d50eee1d544804847a0360d7a420c88d125607cc0f888111256210430883ed111a07c442383172b4a045c0f2862b00ce0194876488d8c2218c43ef87492c6d2106495888d24c21f743d28d951081233e30286030a0e195c1b54867920e0e14467481b80d2019c8d28331215d1a4e05a8924898f112ca5d43edaf5e24ac1f684c68bf7064c9ce44c78c22587a1f6c8972f5e131c349881b07da184431887d50e3217ec43348db84661d52433c8db10ce252c4b0c1272b5917ee05a86110c621f54265881b039614542fd892291933b0428245fb8eee4c340938847016a05541d7806b00d217ec12497b7233517ee12497a287db05543418611119e0c5c31887d50fb61f4c3bb879b0e460fb44a24103820603f426043ed816a233c4b081cb0a2a44c42d3833506f619ec2e2859d0b32121c2fd83ed0982107c957975a9037184431887d50e321ddc464881b2bce56b2464c8cf105a217c18b978490e70c641a7469392561a4c44b97af0c22217c46f83170a5656923aad01b25891a4ebd7892b24ce1f543bb8521112e147e4ab930d024e21ca263c8972f5e184426388cf12c20c5c89885a72af20ce2263c89712565ebc30586110a3e131c46d831724ce1f543e987190e460ce434984b312951a4e4648781016a1344110860107da108434987549193019c03288c8898f5ebc44b8611098e18c43e987231b220c5c12483389b23184431887d30f02134420c88c49193364412c83249037211c7b688c8898f01ac03480670966131c40d906eaf770c7419a57b389661332125c5c504951b0e2ca86c2af5f5eccbd788dd130e01ac034824909aa466abdcc12710d95ede035806500d23acc0bd81811fde43ecbdac12702524d7606e81f726ba01dabd9d7af12ce261c20c8932af6324acbd280cb018e151c4a88021002e20e409a84d9024640f2bd7c92b2f5607a2bd6c42f24795eae31397a9816a5e9a41ec83d0a4220b2bd3c9250a4224dabd2c9910a42259a46fc8cf0a42237abd1c06b00d245ec26591829d2f05640ab8e969c7f3e8c03380651f62098471f556faade18b2bd0c31d06fa0cd2bcfc23304e60ada6e1c3751b8524ae05a892a87d700f41f5579d82ae5e72a82c6832a090c0e1ba8302807f036c01f4e6181ce398272dc0d91cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x5e1435e87b9005e5bdc79797b70b2a10a479357b78cba5ed444656f79e425bdc4a2578589121214bc257b5858200b499797b4838f071c79455cd8ce6573425d8548af6b3c6c0108f2b266b0b4c79997a109264cd2afac2d309961654afa57b19e46072478981c51e2a04340df8f172f4205a40a653ab85d203bc9d5536585ba4d92bd7c257283a3c62bd5d7351e3d5e86bd08f2aaf5302f404057a1af42389cbd3cf211d4e3cb2bd2c25d1e355e86bd08f1b1e5a3c84b3980cf017a12b406696811b45037e07080df1e2e5ce471356cdad9a01e2bd1d32f1e355e8606682528df70a94186414983ba054a007c55b1e59002e0e4805f066200249a3935b0df6003c12640098012002c0a455f5849a1b3cafa574d821e5d32bc2cf29092a3c9abafc4cb2ebd57360f086730b6a57342a4577f854a0c2abbec1bf058e1d8abb9c089059a4d1a99ac2c505963c7c99a8f1caedb124c339855b0a8d0fd61fa927aaed31384825575f82a63c4aba9c0310849024e24380931e5d5ce671d8f2cae6f0f3c79052e3a5c64a2ab9ac25704ba3c647138773a83a3caa049c4811e523cac0498772ae2b098c78c56f782e23cb2b69c0ef01025b360b68f20ad93547443952b983064d827e1d5eb131e528a7dcd239085e3c0a731ce631f7132de7e18cb706fa31a2596cfc3070a0e046074b23965a2c3c591838b167d2cb6bb48b2106fa2cb2504c9db2da628224edc9db13d9419660f838b18ed3cee1ba92b89e6b3cd414a82911e753cd679a829320c9292666e8ab1024e2ed2515c9ad145526564ca96c914aa048c52456c9823e048457f4995936e265409389aea06740cc22a8f2aad07013c09b441f80ae04da008c011083d59be32096f70c854ae695c81d906d159660ff8572aca307fc2ba560f93522b440918a749dc75c54771531b83b613d40d349dbaeda276a4d6c9ad263629e2805c381070a3032753c18312253a568058e951cb209747fc4e9d8226068a74ad60f04be391a12dcea704b63a54b288ea704b63a5474e5655870a5cda672cc4d19420df466f4ca99952315c1be8ce484b73a9c132826704b63aaab28c25f1d310a862e182a0ac7f19243268c8cac571874b41562981de060c0404d9188d213cc6c8513d870244f2b13c12725d93aee25a8121098120064008eba9f4b3e9471856258a2e4d2ab07c26104d23fa2ad5d30d0c1a1e42a9cc29505263f7a96fd2df09d942d62e095389f8f05648064fb386325b3236ec59f08621b727a8d5ab1f653d3e7a790b5035e3f1a74ac26104d2099c8994e35835e3d42719cf491d2938be719960f1c5e0a4471a560f85260a5474e55cd8a8e143428553d78ed6110a75fc1ad03f13a6e048808f06e60db23f5c7eb27ae071a719ce331d360a5c75f55bd806200bc19155a5805e12e4a5d894b0a0955e60c19600aacf00bc142832129c616f495c849903421142a48c28506ea0c0c15e80e90155520624c942ca8cf2704a1ec9e1024e2662a1cc4450b6d50c6280929aa7cf1864ab391b2a7b7064c5cc53a9a7b61b0a9b6cd0d024e2af29aec46f29714ce60938bd2a5970724bad52af95d6049c6b1524795a6048c53b4a43939a26940938a20945f28bcb9c8a42a43f188cb645213a6f65d4a906c1d5039e44128c6c3992d8e42746f683730d0646323ccc3170c460924a5185990f321c5a8c6d77f2a0944de1be8255076609cc89b514b86fa44f63269278a2630e641eb512587661714ade511d8b8a177a888c5c50bc9440632586c0a17b03b410650b9893e5df2852c43504260d7a849c2492f753a9e84996271d4d424e849825d04b2452a849d13d04c645d2734c05d00be018c7345091a36e51646f6508f8a36595283ac1b1007a036404d85c31c71419e28681a4a0bf195c15d504587160c741a64fd5a43e0dba2afc28506da0da4089855f0b7939c6306860f1395398e7ea8e631ce1407e083810b0a0d3f5e04882e32f113f560d88e709e8706c40d58f429f8733dc63c838b18413ef631182492f413ede247842a9f6b09541be936c9f571a0cbbd86789f4b58a4ae64f558ae203d42ba4f479e8e06bc0d58f549e8f3d1c0d890bc9d2b3a547934e819d023c6a7b6c1ad1f6d3d1693d801f25153aee7968fc3035a3f5274acfd1035a3ef2740cfb5035a3f22738cf5303563d12731c1af2171386e025949a9c0f1704a994da99dbe056c8474145806e026a080c101028908be117828c86cb07641b2948a9b23125cafd499189c206924c6c1bf2089261e01b807692cf16fc5a04957817a033c2544951863a0d3a4a5c1db034525160ef81508a3f147c7318e48925700c401797349237055c7904917a59a15ea489c0f101010fee1fd8368920f03c42568def094a123423d49018d0a15ea46fca8904922ba246ec80f04a60444a4048bf81de4e0a45cc151029e02f4a3348b39dfe0bfcb1548a385ba4f14943489389161532446c48b0b9d219e28685350a0d217e17382529083048cb12483d8a6644742824839892e11423f4c5c70b421fa2416c44f0a09209e1b9836d07b6073cbc4482380b25d7a274d2df09d1207e27290cc903716542c69202902f073c04780f526712046106820b0a220f32407d31504a11e0e01c80ff035603740cc977300ed1dce078806503c24f9a369c0ed0af51b0e24083e9083d180607f81bb0331) (q (ReplayFast.packedGroup 6 0x3caa126c7f11e4e22341268f1a81f7223478d87f11e4e03ec0448f1d05c63ccc126c5950dd503ee1268f1f017e223478d80711e265ed407d801b2666055412e80791c4d09364468f1b0fe23c9c0388f1300be5ed416e82d71e663c742ca8089264e202210cc0131e2a1fc479384e10a0238f479441c7892e50c2005c021004e5e8406a80d309223caa004d3d700e23c4c004833100163c8a004d7351e3e1fc479381c71e66165410c80711e26072c26597b501f62034004935a8017002c78b97351e3e1fc479381c71e66165410c851500263c540388f132f6a03ecbd08f21077e476c1d58f1d236e022412680dd0fb2389a126c1cb09965ba435a400bae6a3c7c3f88f27038e3ccc2ca800b04331fc479380711e2603ec16b82db1e3a3c8c19886cf0a55002e0388f130016203479583310d763c8a005c7f11e4e071c79985952e6a3c7c0388f1309965ed40058f231e420efc9c541c7ae6a3c7c0388f1303961fc479384cb2f6a03ecbd082dd0f2e024c35a935b038e05541988f171e460f14079820a838f5cd478f82dd0f2e01c478981cb0fe23c9c26597b501f61ad49ad815b12360cc471393ab1e45024e044808b07223c72009c013012502ce95c8e268027004c7998021004e5e8416e80b301a6044607b8f2a8167004c2968f328127004c799852d1e3e037c0388f1303865ed4043805f04321afc39e86b7269e223478d80931e420cc479180b300263ccc0c8802f0036008401397a1049a3cbc0e38f1d0222223478d821f0fe23c9c0388f130996004c79981c32f6a00bcbd0865b0cd614c427084e51e52114413d834907460eec32c84651e55071e3f88f2700e23c4cbd0819100263ccc78f80b30126223478d83311e463c841268f2f0996037c0e197b5010e017c10c86bf0e7a1adc36d80fb038e196c29884e5072316d479441c7af420eb42da8349038d09360138021005e006c3398e2d075a0eeca8695cd06dd08660388f13111a3c6c04983311e463c7c05980131e6606443f88f27005e006c01080272f42121c2408f2f1e5219cc2da8111875a54342a240939e3e02cc4468f1b0fe23c9c0888f230432024c6ce42199e3e044479180df00263ccc0388f130386021c3f88f272f6a03ec9ad84cb288e3cba088c0b301be004c799888d1e3601c478981c3010e1fc4793805f2f6a008401397a104321adc35e87ef280a1d9439d84cb1e3a3cbc796811101a616d479483e90886138438285410cb615741c883b11e2d086601080272f4211fc0698f2b01e23672059c0df00263ccc4468f1b00e23c4c0e187f11e4e03ecbd080d105d20b8c7918f1d06620d2c05994050336121c2708f2f0ba61522009c88d1e3601c47898219049a3c7c06f87730026389c19894511e45093610c80d10fe23c9c4468f1b00e23c4c0e180fb2f420b5c16d8f1d1e46087c1a583312bea1fb47978f2d0df21b6c79586b1033508663f88f27111a3c6c2ca80711e2603ec01080272f42086406a80df101a034c7958f1f066212442468f231e423cbc79483bf284e1faa10cc88d1e365eac0388f13111a3c6c0098f2106623c8c3f88f270912070cbda808700be1af43dc85952f420efc2e783aa80271fc4793848900e23c4c0e197b5010e017c35f875b0d7a1a544468f1b0b2a03ec999824d2e6a004c10c8f1f08423c6403a807d1c4d20363f88f2700e23c4c07d8021004e5e8406a80d31e5612442468f2f101a3ca2b39c4910ab61502a10c6730e0950163f88f2700e23c4c04381c301f65ed49ad8f2d09963cbc999815500be1af439d834b284252ac1d794051e2d516611585b8a8a30b6cb3953cf80e23c4c01080272f42516407b8f23279e0cc478d47f1a8a2123c79546cf8d9e2022059c6e10e761c2410f833104ee0bdca104071803602cc05f80711e660b7478f82e70fe23c6ab47c16d00f11fc612e96cd1c4d01c6b7b80b32d1e3c7c16c8f1b00c2043478a82db1e460b5c78e834b021e0dc43f880872f6a5e1435b97391e4e1654b698f211c4e03740388f1702d227f2b9cc0b301a25142b7bc10d1e2a02ccb478f1f05b63c8c16b8f1d06960b6478d821f2f6a4d3c13d568fae6a4f5e78d888d805a09423b9c2570ee63c623f8c0b301a2043478a8021004e06ec0e28f171e465ce472f82e52d1e389a2e7c65b0b9d093e1f493d70d7d02ce0598f23049e3c6c79597351e3e1aeea3a8f20822311fc24e849f09323c9c79786bb1e5102ce1278f1b00c2043478a80872f6a07140598797022211fc24e849f09321afc7938f2f1e521dac35dc4e50fe104460598797021a3c541278f1b0222043c017888d2dee1aec79456f7805e02ccb7b95ff1e4e1e5c0868f15010e5ed40e2824f1e3601840878111111a1afc3b583e92f42110c27086090cde1522b7bc0b30f2e043478a80872f6a07141278f1b00c200bc0878111111a1afc3b58f2f2f6e3ca4272844307d25bdabdbcf150d7701842da86bb1e3922364468f2f090e5bdeaff8f269b3b0974713488d8baa1ede33786088f2f008401397a101aa034c296c4931e5502ce0868f15038a093c78d97b501f6008401397a11e665bdc06a80d31e56123c2488f271e5e165432e8f2d01661edc44640b39e561244797848d1e52139405986df0f2e0664296854b03de367478b56f79e66043478a80872f6a07141278f1b00c2) (ReplayFast.packedGroup 6 0x560607b9464804f0744013498781ae261a300c1ab0c014c1e2889306a6bb03ac9ae54ef873e53baab5c31f2ad5536630794d8a9eb182ca7a555f8b82560287ec60d21f952ae07094aaaa9f0e6cad853b98a1a4ee295ec53d25794c1e34495ec9d7f345469285211a3d1d6624a854308f11cee280873a80ab0154983442381b23afa080c1c30201091626582450492108a122c2450eb1051614981448e0f12343834fb99f724902aa4d41d241554de1728252aa1f1854bc148d783e2235aa83c5212c6149b62d4926caa071484a18549785fe525aa5bc7a70f3e561cb2e854ca8f30f6c17593e8a1cb171cac34f1d8d063c72849c62321250d9e1b390e52a1912be2579266a8a34a3424880bd0a8d4ff60ea93fca86307c47d254278b7e177aa11c5fd066949b6312841924d94f662df93d8a80b1444a0d53f383265a929f4d5370c591a5e34b86308fc718343f153d78bb20eca9e7c5c10d814f2e2498278a75716a4124919ca73314d48db53838b8257ba9b2cf55095215c29b1c12709894d6e2d28abea69f124c256533582fa0202999ccdf024e2aca993d2d101a614f47d552d18a76174482c52bf813249c415152b98b7a16dc79cc2e30ba93cd604493629e333c6479a8f38a4eb0bfc3a09392a393092409e833882bf04f40af51578456094c1728368a2630c641945117a1ee41ac0ad8eaca22b0bfc8e450ef8c1a543a83cc1ab25e93c7678e8678a0c74bf419a4f33a62a4fba797c3991e3a5392796c23324ad3cae0f893d89e5309248b54f278c460cd2792c68306e644c2791c7c11e431eb490f478382ba1e0a78fc11f02462a9a408c0f310210f2621085871cce014415583c89e3b1a0c1ec83d7217219da1a7c7f70e5a1e34b76834e9e37068c0d481db0a093c6604a8f3520c60a5c83c4f17812a0a4c7bd4f1585ca5172789d60f1e26048409389d29e27289c08f8bdc9d1f039c0564e658d1253a208ac2a50229108e24384cb08453946a1186789c7b0df41c58cc69c4f120ca834da986ea0a14ab390ee9b3b041c0d2404f809e445a60dc04f0155057e08f815f2d9656b2504d4790851276e04a827305752536b9f8c1a9237146c4a6488d8b7a0af424c95fc833300c414682e3065d010602080d9035a540c0cc480d850a0dd415e48098c1e49e23f8c5ad0c620bfc9cb47efada217823f6c2b9057e195c2da84788fd716fcb4347e38242543a3dcc797159a047c5ec47978242048c5384773a11a404c0ac8edc8eb735bc2908d7e8e7b195c1ec473b83b65b1237dc4190b391be61b981a28db736a488a46cf824e585c26246bd8b8602648ab46bb8536503c19246b18b8a16e234ac2730b7119ae21d85cf8b8a16da2a2c2ff1ca114c639085c10ca114b61c295ea8a5707842a3447f850a16f2210c44b0b790f2605480eb25a10e4607580a8854f192c306927484f30ba4aa7424d82aa08660998e86838f276c5048385071627ba088c24d0ba9037e00480e9054e5522038c33f068218fc0c34009801201c40888f1e80e3037c713826304ba01c478c82251e35031605f932e80e3002405f80df1c4e0974bd1400b8aba071a004c0090016037c713800910aa5c52013c16b029900267958f1f2f42002424780c51e36009c25680710616037c71382591e320abc790947d0681031616c95e4804f002424780c4801300247958027018b01c41c8409380e2577c2564027818a3cac0048f2701be389c13c8f290e0e3c942178f2700123cac13c8f290e0e3c941f180271e66122410c80df1c4e017421093450d760f241888f231e2e0b5c06e809287933cac00480df1c4e09641858f19055e15bc25642799e56002406f8e2704f2037478b84ad0ad63cb213cc08b1e56009c79982d31e4e122406f8e2700ba1aec188830b1e420b5c14797b11e3a1af410f8278818b4e0c78d40099e4e03441e483110a563c6c79580df1c4e5cdc78b80dd08fe034406580c500ba0024bd0802727d2123499a8f331e5e3ca40e0808b268e4d14baf955e8a574f2c32b822b26ee0af21e4c0d106220e461e88f208433001c78d821927c23ccc2ca8f27092a3cac7328543091e01c423d4219800e3c6c10c9463061a3ccc16b85951e4e12542de4219800e3c6c18282191e55093624c85bc84335e840138f330b2a3c9c24787e30056109208ac04b274903ee16b86fa81bf5e9c79540b3a57e10aa049cf1d037e5dca013c09301e2389c0138f1f2f4a02fc1294093804e3c7c24997a101263c6c12e97af1c4d024e17395e4804f0b7407b8f212d02009c796407189521444256402789260f0a009c1c12ab5003e07b936480131fc479380131e2a044c08a80090912121c2408f331e5e3ca479586090cde003c1e4400bae6a3c6a004c88d1e36002479787f11e4e5e84796802701be002c7958f1f01a2156c9e782dd05ae15047998f1d0b2a2024b368218804f01c47898f2d00123cbc0098f150042009c04981bd03923c5c79180b3296e3caa059c55d017e0344a00839b1d1d024e4468f1b07223c8c04982db2f55024e0598093049a3cca059c0711e26223478d80fb1e420e447918f2d00263c5402f97b52f421adc9a7824101663c7c1df91db07463c741a49399051e0c2a059c25704ba02cc78c439180e23c4c4468f1b066203ee07d888d1e36002479780131e2a0084b9a8f1f27e6))) (q (ReplayFast.packedGroup 6 0x2314428892312420c5c12497cd08aa3fc202dc05b016a01ac412405b818e426484d81e90a2a016c05a909d0732225c764892511ce590c264522f885e464a032c0c700ce0194bba83cf20b948ae2f785f72add485e8ff91810b2a485a84cd0990d2602d49338ec92c6a1f528d2c54d284e3fa628a85c520b13f7e8b18f0b04b246927edc127244108fe12485a5047d008e00b80231fbe08f2724c06900ca3f6c7f48e4704ae39227f4c25904c63fa27efd2b3018d3f6e03480651fb6391412e8fdea44f3fa49518e48a37f04847d151458832466284dc4d3237d01ae0aa8ec9016a249405d806b00ce01940108017026a225c84d97750246501c8a251afadb240228c8c4e108a124de18b91f2926748bc8c8858f244d23ee1be91af04a903262d0862e818f02d49158933118a032405d806900ca031c47d831104b523ee05a88c5018e225c18b88fb046646cc38b892f0e46188c1249727066a24dc1bd86270cfe4274b37968c818f031c31f80b511f6032405d806906220bfcb5e892eaddb0c5cbaf566d826e061a34dc69b258948aeb7680c6a37f019cb3651459f4e40442659016818f451484d8117018e426444b90471d9145160f280c7213202d447d88c5112e49843ef874921d60ee411982eb2455426e0338065030a3a1caf040c7a28a032406397e3075623ec05d8311237e426abf1d2910042005cbf184d3026e031c05d806700ca08440c257e3818e02ec033806512ba57841058e86a37f0e1417f91bea45701a40328382a12f48ac84b57e18c0e56ec145836e9e5f0dcc1cc95171e5d5f7e0c99088af5b3c1cbd69242845f16dc2de82e3045d5f7618e831917155f6e4a293c721393ea687e83270bf217fc7d45675acea1782becc2511ea308942c14f419e823d42bebd7d7035e06b47e957d7801206ac7ac57b789ca439a7a7c1931d113bde0478ef69e833d3c0d881ab1e815546aa897b717d95f5628684bcafa73e2406d91c4afa3197491457cf813200227b1c2911ec50eb61d1905907595f369b181272be95f2e32685bf25514d060439340a22b13f424b83f8a21b16b488a50dd83265b727c2d10d1f0a06b486e57c986ea0da2be3c6cb0e9e101a915d22b0996488abe2c4b719ad5f06be08540af871824addc4bb097200ca854d5bb21515f062a486810ced4f2e0e98210a6b351c4068937aa1771a044038575279615c2402c805083e161a82ac47f0932538a27dd4e308fe0a14a8d83691e764d641748659075613ec31392650c11410e10280f89f8f19243268cb8931b0a0c2dc41c5838a070c0de81c9217507164c681bb038a41524c6c98d20853b667e38ed8af7f0dd414282baaf7b183c093902eaf7706941b84d978122365abdcc1d906c63a72a31c0f728c6124c04993e0ac1f30bc630841918a14f8e05e80cf09592a8e9f1960f15450f7632b83dd07be080c13c57b797f214945f257b58a36145c68e55a9ab5218b2bd8c3992f5f0dcc1b4521b8c92500a062c0c52515057e5a289b516222bec0af8a509037486c40d9184af571134bd55539aa720022bd5c50d0a66142285cc677217219e2bd2c08905864d1a9bdc0f7095943e687e832684e34dec138486da1f23bfa111c479044611d213fcadd15a65e94563827f15d65eac1fe92c50eee1e7c2a6851715ca21b4b2957ab86ee2ac413f8ac109aa5e9456386570caa161ca1b82af05fe11f423d8907092a5e9ea508ed2af2b4b14109843490db2b745608aef0b46106426a954b2f2909fe569827f15ca2b0456e8aef10da42961fe961490db10642d190a484ff5e94563886d10e23cdc32b8375088e0ab42258421253e0a0c13f80332dea12ec0ce84c6af4b2b4c56e83751542193453b860f0b7e1f2c3be966315815e8e2df87e4af4316cc2c15063a0c60ed2bc0c1ed2f015e16325864d173951ae1be946b1f795e0e0ed81a6aee71cbc3bc882aaedb5d8ca3842ad855a0ad42c3952f0b795d960c3928b01de03c48ef575f8c32597ab9cd6551919241e9668906a5ff1e7c3a081f32e724bfabacd153238e095c8c057398442153a80dd01b097d3e9628a8fa4ae6f1264228573583a639427d2c1e51f495c5604682b8874f195c32a848f074d28ae997822b05b20ae24d6c9ad14562b5408f8be0ada75b4c195566d802e0084032966cad9715d40b481d12d955b7e0c996deadef16fcb1356dfadbe4dba274c193096a13a44a856ed8c560d02b74cb7d14f6049c60356d3974a2a8c0938ca0ada32a3c0938c4ca7c7583c9f1566d826e062a001c1af0005583eb36960f15655b36961841eac1f0e2c53e47b98f72288c09389cea75b4eb4b0789c2ad973d541058574ac2f585c4155247ad96491c090811f17bd5b2e51489ab024e2752b62c38507022df2b43d76517495a0606c809eace30df44a8566d87020df4547565d8b8e509ab26c11f0fc617fc97650619fb23a5c83056318c1a183c5d55053824e414ab07d60f152e048c4cd560f824e047c4fa4fed83e2049c7f64ef19de21ba241ec83d26c957f60d59758abeb563c19455ef821e0522af6c38b0f69108e0dd8422abcb1704b3853cb81ea4f2a3c1c1bb0f0556960f0976ca5c318749704447888e56922afc3750abd20f6286883caa9f0334aa74003838a000aaacc25d2ab15736240964cab6303dc9a752e381de4b8a9a6c1792699) (q (ReplayFast.packedGroup 6 0x32c5d3813f0292043c0a0413f81962e9c09f81418196019460a837b0bf217bc0a083250e2e1c8c19a82491985050611b8b2f06ea13ea09fc0cb197e189c0328c15073e07a4326864b0c0e0d8c1b084c710ce12946dc8dc71bb604fc0a0819b0dc200143848dd504820b2c13d48978a6a533a34bc2ff0d2d1f8626092f72eed0ca6287844b0b760a261ab865884334c0cbbb41e983d20864144864b0196330403285ef1a4618b43ed869929c60b7c5a342198c9608640f4c64b019633041448329168e0bf40f48d1f236e37b428a837b07664d0c3a34329a9c60192144c64b1a4216943258d210b8a1f820f4c64b03d2189c69188970b8a19bc33883290511225e325806503d2538c5a380cb1982189c6918d210bde193c2d082fd2a69214629b9468904b0e7c2e986768f334e54b5b95e4867715748db41e98c9607a4691833b0f32192c69085c50b3e192c3f0c0cb198230b432785f505fe59d490f47998c9617e471484d30f323452321c5a50c850cee32581e91a4617e46f68d15067638a426987999a1628448f98bbe8677167c325837b0196330417f864b0196330432783b32a621d120f4c6810c9607a432580cb198201942f7862d0fbe1d2414485c50cee0dec1d982fd29c62d1a144c5ef0c96032c660864f05fe4fa2065c01700ca17bc327864b0d060dcc1cc8e9b01960a2429a85390a6e0cec69187990cee17142e98d2101a616849f4820911391e6606582890a6a0cec32580650c0a5ec46168d2104561f842d9864384923762144c0cb00ca0a24302866f1c561cec2db42898c960a2419d8d23019601941cc83730d0617bc32786770b8a127c69085a127d20bac94d83da8677192c0658065073217d46f68bbf1a42171461685a50f32157c5a3428981960194341853b05120cec19e83c5094a135c7084289802e0e6474d8f2f1e4a5414302954d05125ec219dc33b06890f1628794e88677005c032837307323a6c065853b0a7a0cec341864f0c860f6c175979b104a53d41e28721185e2d24a4c8bc0904b17e43278bc5169a528c11b871d0e221a649c185e10d2709cc3584643830216cc70f43c58bde18b43ee87a52cc2032a19dc0650676005c2cf8e2907323a6cb4d918c867701941b98683017702ec32c4143894a3842065c0650732050c19480b501950ca684e864b0433348c0f4c5a11a41050e0328399213a192c06580b51a16348c55d922b024e2efa065c06507321a0c84e867b2a96441491b8373115a08ac063c4d51c3a38046eb8e091b76132c1988c2a816b5394301850d1191019606585b3002e032c326806518da58fc3258c85018e321c29a80b503ca5de4341850d0aea23ac31388f51d62427431f932713e24f1c0788218819758fc326806518da031c64385f90196322c31388f513e2320c64091f31729032e2f7864f0b5a18b43ed8699223a17bcb1f864d00ca31b4341864b190a031c6438535016a07942d6862d0fa61c8c7108c8918065de42fc867b1c4a320c7db837b1c161654265833a818f19340328c6d0c9632142fc80c70a1e320c5ca80cb213e2c945498c81026b049c986877f0e4208dc19440cb8c9a58fc0328c6d018e192c6428c8b01960e740a186732ca5032e326864b190a2e54b2980b503ca58fc326806518da1a0c2fc864f0b8a32242d0904d0faa1f6c38c86990bc20bac1ed837729462c92063c54b094a19340328c6d1806031c28a80cb190617dc2a687a10f0a4b544f8833d1bed032e32685ef2c3e322a063c54b094a384426a864d00ca31b4b1f8c0318fe1a0c2fa8627236e171464480c7067a190c2cf8f23284d031e32680b513e207b454940b5ac7e19340328c6d0c96321405a8c8b018e42741ce80cb0286129409a83c11bed050e287844b29fa142425d81a2826b12946e740cb802e19340328c6d2c7e031c60188eb0c96321405a8c8b0c4e4b447d5909d11ea08244f88c83278e04f46d940c7802e192c3268c852c7e019463680b51916189c968868311d614d4063937b019642e46e740cb878a373a063c0c7002e19343258c852c7e320c29a8c870a7a14540328c6d016a322c31392d111d617dc2e9867301a6032c10189f10a9e1e843c292d51805032e326963f00ca31b434183db1b920ddc17c8b24818f005c325864d190a58fc29a806518da02d4645862725a223ac6f6977b018e373cb2984a4818f14d41e0820309ae4a4205dc50f094a135470840b58c9a02d42d08c88816b19345ca864d152617e42f7965f024e3202032c64d00ca2e52035c5350d0215d2034c5532d2a0b7a032c64d190217e40328719064e049c54940658c9a019464387410f3e01a428a9777152501a63268065190e58fc0348c8b213a0dec1da81f115250196326806900ca322a034c64d190217dc2f7864f29b218c4033c2330faa1ddc80d4065802e192c3268c850a1a58fc29a88eb0bf2189c9cc90bb09a627c464191f31901016e9848552804b14342878d008047192c93b4021ae9a053200bc0c72132016c19e95e1002e031c84c805b067a008409a802500460194af38e48804b016c05a80c721320cf403480670042005c31f88251246225c34988c5026a048c09e8e3e8047031c84c805b067a050c05a892f002e031c84c805b01761a1c011851101560cf44ae95e70012032c012850d08a202d41198069112e) (ReplayFast.packedGroup 6 0x146c0c9834e9c1f14442bd4e0b9d7e146c2928d168f9f1fdc39687ce9c13064c3f293570f9d380e7018c151c0638f46364e03ae720df4b2a8c349c0314e4b284dfbabc613b249cc9390ce9376e05f948884170304067820a9bb359dc7794dd79f12481c22a91f69b9f55dc41e4dcb8cf2544c33b4dc9931e4e526e3c627127246da6dfc5f123e936ee02d92ec9b730e6434194e52d6619da3f1c4b30fc536d627f81a50642182205ac535016902b607480ac9b2f3b2c4154017802e365a6d9c0171ded36b600b97c29987005cadd495d802e3cba49cc01721750f7600b83dc80ab005c02a492f802e42e2492c0172319248e00b93269243005c78e4367802e0d9a475c0172675208e00b8822801f005c0074279802e09e2473c0171f55233e00b90909193005c7eb48c5802e55ca1fdc01707f5227600b979a907b005cbbd482d802e5e1a40bc017102d209e00b8826901f005cb7a47e1802e54323abc0172bb11c2600b875685c3005c17046e1802e54ea336c0171cbd199e00b94be81a7005c0694033802e00ca31dc1f12c6d17c60938121138d14ce28b84ae863716fc18d44fd8a6a53f227cc127099113dea75889686cb112c28443638b7e4d2a1add48b0a110a2690485f12b3d07a61bd90b48287064c04c81b68283180c1fc911528d104fe2df93868177079497a406986ee0f7a033c5d1236d019671685b880b7005c324805b0c96349449c806500ce112c2de828b0792102c20495bb0066068426340678c92016c03380bb00ca341c25280690abe2b0c5a780991b4e02be05795cb00a2161a034c067094a192402d8068818f005cbc495811b91019e324805b0c9634940338533018e112c95c40c78c92016c3258d250a1a01947328cc71a2617e43278d07018e34c4342950915862d3c5e3809905fa30d4093896121f21c741fe87112cd6161a063c64900b6192c69280671a26341c28680651cca331c05d85f70bde157c5618b4f0132031ca96859f178e049cab740c78c92016c17e864f0b7a09cc14f8c3529fe1c3a033c0170c92016c3258d2512720194033844b29fa16f4301860707920a2c20597c280cf192402d864b1a4a14340328e65198e44246898d0700ce1a14a848ac3100a2d3c5e3812705fa02646d680092ec64e8a033c64900b6344c2fc85f71a62031ca8f859f178e18cc0338ff2818f016c3248d310c96349468985f90bde1414561952d0b3e031cb2f8bc6818f192402d8127178d02ee0a181e1027e192402d864b1a4a02ec0639652817704fc2528e110c92016c09f8d2b094a344c0a185150176192c69285f70a9a1e7c3bb84bf07fa160431a9447028213f42db4143827e1924325805b1a4a0ca425280699a5602ec324805b1a26341c03285f70c9e38440348ac302860ff425f877b0ee2496c230843b013211fc5a74143802e195c324805b0c96349449c80650b02161c7018635028213e427b97e11c1e014422a8da68283016c3248d2f101e30d41248dd480d3192402d864b1a4a01a4a96951f0a0901a6324805b00ca167c31d950929d22b0c5a78cc703e201a209fc13f0176016c324864b1a4a14340328e6528fa38b41ab85b8827f1924325805b1a4a143405d868500ca17e4689813f06b20d5c5e397ab08424d9468e84d323e6285a09fc05b0c92192c69280cb8a1a51f2063c49f0a8d02ee02d86491a622f1c689864900b6411c0938ac280b702ec0f480cb00ca016c28a8535028237b42e2855f027e032c3278143018e2a9465e81272b89031e3278289018e5ddc5a187a305fa55fa144c64f14a20bf42a696950bc5057e00b957725d60a241e441438bf217dc686936d2b2504fe5e185a5174e2f045348afb2eee5a54af240c78bee049c3f0405b83d202ec84e8329027e0dec2fc85f702be050c02d80c7094a38446fb863f26b6385a02dcbc100b629a2194c50f089610841b2850882bf02ec8db954b213a04fc03283a10b8a07a433f80cb0c961434194947d22125424269835906ae054c402815f0a121084a96859f0c7e37cc6da8dfb1b5e36fc26593b50f31050e55b8d0d00b707c402d40c7824e564a05dc6e103d2031c1ad86690286195c05d435b83d216dcb2984fa8287005c0f480c70e121b84abb80650cd219bc32c961502860a26210840b05160d6cbe141418cda19cc2db85b909e60a22063c6e103d201940a083630ca6195c33c867b115a08ac467954b246e031a1b1c1e90cce594c1b14667802e07a4032961502821b84abb882d0cce0d8ca7e84210816181c14597c286c707a403291092c2a55dcb0e836300b25e82416c5d32a9601940f49109257a19e40a98603018e53f498f932f2c3a161a384c4d50dc307a429a850d0282201c30194fd0a0a13ee2d9952c86c7005cadd882d00650ca628686810a6a066c30194fd1079057e59789b502be07ac528419b802e14d4ad090bb112d05060658341027e01941d0837b03d2193c6fc819b29ea1d2439083b503ca05046fd84d50a1a5de488481531b6a0ca42658df3092a49ec25c8504865330ac5de8ab912c234220cdcdf9028237ec68d806507422b040cd8db5099637cc13dc4952a9616da0cdd457246e05440b58daf1b7e06ac6e5414183d2019433686730a6a0ca42528df6827f032c5d3813f0196331460a85f70bde18c487587d504661ddc80d8cbc827f)))) (q (q (ReplayFast.packedGroup 6 0x63ea4880531019062e0c7818b03a2054ab9aca511622258457d42238896594c95c8ca90926088ab93d7030b055bd620c8df2addf16fc97d56db8d123cbab6cc50d0a0d5ace69b809916bd5a9e1309172a62b59f498a569ba83e244c23b5695aaee59ba48bc04d252a245ab46c73b1d8159feb37867aacef1374b3f8eb2acbf0bfcb2f56758aaa061ab37c5d30ba2034ab35c7772cd31e7c3df91a496a317042df8b50acbf0be459e565b86a6530cb28c2732c8710ec2de563f84ae0cd2b1cd639159612dc5664f2b85fe3caab1dc5bf186d58e625a84b315ad58d61eb8ef507b113f603584fd033558960a98186ac47112c4a153e985f24fa28dfc249027a46fab08c5c10b7e2d52aa7d54f2a8557f62e096a6abeb1534b4a85e4abcf192c32689f8a53f203c94f55e39aae35742fd8d62a8ff51fc33d55e18b7a16dc2e9954287e344141f885bc92f7588c4bd42e7a65e4cc4173467d8aba39440e98678851b0a3496980cd01a2174cbe0867ca0a34f1c4a286789f97069c0ec81db0cf13a164ff837d13d5147e28f8fcb1d0a05648284fddaa723f72297d35f0a5d523e33788390b6d485626c9214a0cb127c95c44fd8c06523c43343298a6a13f419491d2a01726ec41589b69b1b3634805906499e35b6c67341f399e257840f98aeaabc3281c6788ab0abb31714b29539181322162854c36921d20eaa6ecd5bb1bb2056485450e986d207641b74f1981a24cba717cf1902b238ba739d0e91355056e0ad8e731cb10e9e1d3842aa6f75d144184c6fa6f60e2c1c28c6ea6f730141c08c169faf3f5c80150a181a242828c4c58d0b1646220ccc199089136366598cf306fa3192654c0bf018217524a6cca9129a0e2cb9f8c728d3f192434f475b8eb63632672cce5245b4e441c08385180d46f62de956f0b6d33c60f681eb19e143a652081f1140d42c6325864d1955421e32693ce8eb71d6c6c385171af536363ad8d8c9db33b648434449889216f2830d3cd26f540fe84691ef066245fa7e8c9df049228727d8c57b0aea03dc24884a89e8340fc8588f0c9d3f026474f4e419e8239020add06102ba056c7d84003a3ca43a48de922d207e000c7d04fbb849226a27a3ce331c8210bc7a380091fa206b47dd55c5abf64ae2addd03320453f467e7842f1fa1391672282571c8d48e6857815920793a5e91c8f030866493a739ce971ce53d067a082591c69560e115885f0b7155fe17483d6aae755cc2c6858f240955ce8bd858b230d3bd60798ef4aadf0b8c1464111822216e2ab5c2491c694dfe9bf933107b55536b08963b1d4a09748a451af8ce218a2839d07304ba46ba839cff502b241caa9dc57f1f714da62b793689ea7035c06e8f529d7f3afc75c51c1a38647042178ec6a45f48bc75b553582920f628cad4a104ba3afe8ca842f2335382e05f80cd041934ae7058ebf2f6a34aa917d22f233154c606e81fa8dbb1b74bd65517a3fa596c76e5513894a3ee2a86d44b2a0b552c8db409381260c32a77d4ef23f1058603a8160aa0358e42f354f58326437aa77cedf085e47fa958d2b1200553ae2d194cf88065e52a5fc40329171064bca523fa47e18b2a44d7672bfa4dba173c2e70ced51a61c58efea8af0244046958291271434a0d406b8a1a01aa37fc5bf284e154c2a685e711260b240e086fea88f37bc756543586fa4dc2a03cbd7177610645ee53f395962b4420c8ab6a7bf37bca4a82bea6075bbc981532b8a02076c99553b585fe4e4a78fc2732089281617c8b34933b267478f8a04a747094400e807ea73309245d951d38c06201a2f8c5f11b7e29a2761d1d31d8538063408e00828b035c0a24e6d8c0a39b2223c50f088d4e1e0ba8132848b121c122536d8c9a4fca446c88d0b71209e325962486cf3a6c413435d86ba0d9a9b3c6852cdd0feea8b83faa6cb0334a77535b805255aa78bc2eb1e2d4cee070977ca5531934954445d8b861172462d51711893b0e7618a729cdb181c7368866a64f124c2545309901e15da858c159216144963ef87490fb61a6417e91252bc91b861d0839f0dc14c0ebe28cd49d035cd4403418d83c24f7a0a4c18d1d02052285bc207031d0eb6248849307593d0e2598faa9d03063c082818c996f315c4b08ade965b2cb465b4e359d023d0c71a90b69f0f1854981475b8eb6146c7c34c9599a60df464a53038c2e1864629501ba0360ada96ac12726014b4618b9626a57f039c15d52a383260d4a736c5352f72201a6dac1db1b691b7636e8e6d1df149de0759142a3e7184c3304289a3e60a2292dc92b081948ae09980089b830dcc6e051f58e2e1c8c96351f38bee12fa8c6c17502f60f6288ec20b0ae544562048580a20b16e42de85d108a143e644e820906ee0f6a5a9c5c10b7e2d4a85dc3bb286942e62188e52a123424425f509ba65e4fbcae950998c9a3282848c4b509662f8c2ff84b509665f3456b501ba2860aea7adca0f1eb628327f9d3612c0216227f8c2290b053f5e06080cf04213eae09390ee9e5f143432c4f2583120634024c04924fd3c8e05e96689e3b54043fb4ef787de57fa764c54703b6142a72fc6130a36587a724c21d054538fe2e192be833714340cd498fa6d6263c9c949398d0224e271ec5bf220138b632487f29c4b12cc09395f50981388608381309c3b08cc9b34e11868a48521a7c38b2eae) (q (ReplayFast.packedGroup 6 0x1cac341839906e634744568b449a3b3464684c5a505f2092490994988e57342455c8d191a3a171c0648cbf0c1e016c09385a52d522d141bb872b1a361a1c61589612cae1c5c2df926919fa49bcb9f8d2b10691cae68c85a52c5659ec6154303864e17fc9c741e98b4a5aa2064cd190192346c2d085b30b0608cc9f38c2a81930bfc064860f1a32016c2d281e92d522d120f4cd190606347433f81e9190651ac61541e9860634741d7860f124e016c1ba88ad1e760dec97d85bf19f903261818d1d0c1e346402d85c50e562d140648d1b03d237b2064c5c10c2a0322395d4e3190616e413983031a3a3464395837b1bda346c2d9904d0b061f5411995a68e571caca2243039a32171c18192f118550c0ec168c832c5608ccc1794af05d60bf41818b44b05f0e14615582dac560e04c1686610ffe522455c582d8b8e3462c15c2ff27a1516eb80945ab05303b4a4954898e921c8439a9488aad734c4662838119152d2e5888b4b2ad62942c13c23b047200ca7cac0fd1f293d5e32489ad1b5d0dc63f0837084bf609c7ab8efd04be3aca7abc2691ead609e8ec8ecd04c245b2c12c0e722853d7e031808b09024d1a78ac85f1e293a766c2824918b939ae74b927b1cd531ae1e48c4b07fa3a7463596530b8a60946318f1d18a93a765468c5518ce2e3cb2985d1304a3a741e484bb084e312c4028c3309aa3d7a74ed4fd2ca619a433784c729fa076c0af8e9d0c11609619482238a1e5cfc11157c7ad521a4c93947e78632064c3f3950708760d4cbd2c2730b79263e17f898ea26312cc3f54f77846e4aa23f3c127032644c47bb94c2883712cc30d852125c23c7432f87f70ff21ff43bb87850f4a4c34266854f008a1f9c20d97c6aa3716bc2f350fd8b7e43f2932c25904ae3b6ca4a91c2a15312547db931908e93cee1ba97ef29c60a1479b8449118a1f84174951b1e7642a49329704ad1f08cc954567d8b8249ccafe88a184662282847c127189540be307902e8ea71f543e9878d24d2423a049c0cf017a033404994708d93036cbd240118d921d4c265848700220ea2aead67d254d53c60a78151003602f4b4749b388ca19620eac2f905fe26ca0e9c1d303aa42728b1d5d522c54e36a7882db2719523684e8ded0a7259ba83dc55d291a5b627fec2ff149d3b167fe8ec502b241ea502c2ff14093c566f68f15236d4f1606893c4b047092452e4fbb9f76266288ed44b08563edc88e58218102244c07689009e833d048398eb904be3b4ac0fc22b000e0ae28cbd19708a15e1ea0f97870101607604086d381e21b4a797c68524de3cbca9695c520ca16dcbb9820b218615ca8dfce971f7218dc504505b85b637b26ecd53710be37b2681cdd9184e2ad467d8d03237e33f27d1c249027a3e8a7e9cfd31d22056482d581ba022392c217900eafaf285c5228419146955a6a25954b0ce9430e24985d49f83194cab44f35a2f6121c8c142cb80c2087c1658f349e975f5c86197d71e963f02c0cc64d302f16fca5b5815a6624fbc6f658138472161a95fd2bf20354be628d92f9105554a6287909ea5ef4bdca9444dfa48e137c0999036a5ef4bdc41556979e6e1eda41bc8372d2d3db67b68008a9d71064a755811a896125421483f70a091e263c48834ac9f1f94afe87810b8a593cb23580f8b465972c06c5c11611602e2e197f4acf3561c2ef85f50bde59e2ab6c5c10b4a171cab656a98b8255b6ab696a8b013146cc0058078a426002c02c60d0c1e2eeac01d3190b0160062a6883710695ffe2e08994affb4cbcb3e8004a5b30aac23d41b9a5b206e2a9ccd67024e2bba9b6cb5f024e297a7fdc51526d903e605280f8852f0024a9c82971ff55fee0c98bf0aff3064c43957f78c3a149434f47bd8f7a579284cc64921315fd63248eee9e3b3c7497050e58c924392bf9c6210b8e5fca1c8c05107211d6624a875908f55fce290869e8e7b194c39e5715a9fa112c832557181e211f2912c0912e29419683285b6a31f4ef41ea46e18936127433d432f865e16e414580328b7706acab840a7a44a16548c7408d86ea0a1440680a7014a112404687e1118a43a4370966f088a16ea854c28521515fc64b08aaaab9f1a241b9926ea11f423c33595ceafdf112c23f57eb90565facab857ed9932258454d57eb835654a2963c257258d02ee28a80baafd31924360578b862e192497656a581e212a29a0c6812f1509160e582449c13193470450f98c965a921eec0b921f10d8632983dc80cb0d8403241c383864d02bb9c0d12571541e0939772a2b71874a83435d811e0d72020c1bb008141668ad9058915b0a142af88acafcf185c325959eafcb0a1408857e38b8a538abf0c5f90e32528abe6c2f9054522be4579528ab7b56f48cb57c58e0a1fd2598c5c10b7e2cc2be1d4270cd61162b3bc12715491e5e262835f0f2e1ee44d35333a6662eda750c4dd2cee3a82bdcd72d10095ed6325864d18155eb618e8352af571a4c82255db849235a2813c1272bb6409c316579b8b8216fc58956e1824e5b844b057898b7e179abc3c0ef057d5df62df85c115f95dee5f1819314dd5d7e8a98edf04c6471aba2c127151d080e0fe82032d295cfe22596530a1e11fc95c849f019e0d6aa5dc375050a22323dbc44b2ca610841418033198652eca7e81130f6d5ce64a68e0308322cb2a48c657057d) (ReplayFast.packedGroup 6 0x46020a2d181032e02e48c380f11d5a03d487b80eb1ed603dc8b580d5052605147f5954b0375051635386f70d461aac350805d1ba2374c0d88e5b20ea07e40fb814505de45a42da934b002645f2149c1c1037e460cad29176837745ec35386f7032e02e48c380f11d5a017407a90f701d63dac07b916b01aa02f40dd84811e6a45f42ad95a50e7645dc86683b128dd06ee3508085267645dcad29183002241ac0b3931c832f03c475680f521ee02f414940b981e23ab40758f6b006e03d487b80d51f92065c8c184852b9202e403b8155222e05749d98fea817312148bd8489032e460c07b916b059203c4756805d01d63dac04280f521ee035435080b90ec606ec8664485a302065c8c18fc922f203dc8b580eb1ed6030405e84252ce612541f084e122fa121422a843f0ed61acc17c94a8832f03d487b81c101d63dac0788ead091603dc8b582c91f9245e402e81970d4a02f42c995c9070649ec24a917d294e0a3c98b45939d5a43dc4c3829382aa363a05cc6a30d561a847e4917901ee45ac16480f11d5a01740758f6b006e021407a90f701aa02e499d876322ee06f4835810d052611542c9917c8527027c1498fe3aaaa45a205cc0bd017e02e4244848522f645f49428501101e4ada7e4c0f722d603c475683831c8715fcaac4d8fa22e057498e8fea9b1719fc31391b728ba19da6c2d317297a12f26b3c623070a171ca574d4d8c7e475a67ad61d302532d61d996b70bc5319e17e93d097f70f240af84092d2e0de255bc3c908420a0ca91840b198517c62f88a0d156e047c5dd4b779f9209647214aef85c2005cbe04445888a4fec2db4893ad2a17521b6d7910e2e4b749ab94c32ca253721a7c34f19ea0db465a8aef16ee359c4498c671b15224e5fd8b7706da32d41ba95391b1e50144498d4d1b0a16fc32591aa9b1f2ddc1b68cb51b1e16fc6158d4c9b1f363c32495392355319e5fd953918ce25847c1871f05d61bb4bdf80951fc546aeb2b8c669f535d8c80d4f778b823cbe224901d2f7935e62fb85f92b250db65778bfb06da359a4c5c37b0cf219dc28a85c525ea0ec42f149678b823dda3f9d5d90cc111263068fa886db049cbc8871f0efa4c346bc434f869e259a1aec3771b860a14a71847f0abe1124302836d266e1264473928706b90d3e3f9834f196a2ddc4c58f371b860a1422487e092cf2bbc6338bfb1e5e35342df831712cd3b061bb828529c611fc2af8ec1093232a4943901a9e5f1fcc1a78cb516ee0ddc3248d8f0d0622b23f9c34f196a2ddc1ca83992fc90d3e5778b7706ee0d3c3418bfb0fe616fc6a692eb1b0a359c0c987e72a0e53741198273111a161a3f9cbfb15de319c18e864d12cd0d3e797864d18ce363c30f838b069e1fcc32885c50e6a3c7c2dc434f9b1e2bbc5bb837718ce16fc6a6973f1b0a0d3ca058d8a8373047cad781ed037136fe2e08dbe9e5f183c5fd4b7797f6359c5778b7718ce0c5c09a8d789c6f5b043974dbfa93208dc38e87112f9925ce139964309d9259eb138d668c83592439743ab8c924faa0b9c0dd285d052e0a5920a82d30e14588414baa964e3c34285710a1a144432b8573266a052c71b885f075604442da8169026650340b9954d304a15fc68189c7141a282c6df95ba82d315cc34285710cae1444286938f266a552c0a58e370756217c0b9816887570344bb982e32b8a114495f82fba62e161a0b9d37d1f7105a69c786850ae2552c2b99335022216d4b2c8207075605a40b9814b10be38dc2cf851103ca1714c0280c9212e380c1428e8f2a9a15fc17d94970f32259a0a5c6850ae2143428886570ae61da432085812a5a032430296cd25865874ae2977302964cbc06790671e5e081c850897325fd3cbe06485811e5e0f3c74a9311135a17c47898525185209242d291aaa66b03b499a549780b60794a4b538f8ae6427494883c129e6074c1029694a6fb15fcaa642fb99762e9c65e82fb15494c466858bbf024e2aea847d08f15193e467c88bc6a5ff380c84b445797a608dc5aa42fb824e56ea13ac5212c5e4b8211ac6af08ae120c04580d91cb602dc0fb823504ea0bec939512387ca115471396e50139429e0aa813d214e18fc89390a329e250340b28efb22460574816512788523edc017814f2155429e0aa90a708523edc017814f2159429e0aa90a3281a059445c91272062057477e50a3a14e18fc8514fdd97620bf45824e2f9c5e0a5e14b8fdca5f744b489084311d21006600c802b08194bc6270853ea4271a2432b83bd0aed3dce9b68b089a3b4ef47b94d1b8b7e16b42f34d19a9f253b268bc3fd079134561bd84e899fb17047d54cbf8d0a5e3a641c65126fa18ba615cf3706ea0a14a71847f089252044624bbd8a2215d20c7c2850b0e52ec210818e968b187c19a972f0f692ae633f8a0f87320dcc45649238492248a493c3751159248ea4c82f724251cae09192ff06071c643bb830281932ef461580c91a3a2d12064cd190192346c2d093e707bb08ccbd040c9819232fc39592f107ba0e741bd837719060c5c68c90930e4a1c643968325288a08cc13985b9056e0c1cb4a43dd8e56032465f86831906183c02d909d2d8e145449180bd07ba4adc68b952906c633f2491c0c9197e1cac6f685d3124e189c1bb8921067a283ca4689231a2e345455c811f03da4c42978c0c9197e))) (q (ReplayFast.packedGroup 6 0x45e4022800b22fa035c24181c10a2a022c0ae8ead00ba4d1c352904b00ee1414ae484b924f5042e8c080b10ac615a400880371fd6023c8bc800b22fa035c24181c10116057401f80fd02561ad47b584cb22f649ec017801f07ee040678d9509015102c68c08011001645f4047917907ca00dc7f5804501ae120c0e0808b007e12942568453091e45ec03180db268e1adc36687510d56101471c95c91ed6024e3688093052502467738600802300fc04880111d5a009c7a2917a804f009c06b401180da023c0088fb72b910046047806d058200dc7f5917901ae079401f801122f6123c93d802b01a604040c285f08023057401b8feb008a02c403b86a10582002c8be8483007e5294008906b0202110424988928203002c8be81d7103e06ea048c0b1006e3fac0479179008a002c8be815d01223ab47db917b2b92059a048c10120d602448b5918102de07d2048c03f058e0b0c164917722d2461c04894188203002c8be80371fd65e740868ead0202042a086d2ad0d4e1b3437a80b1058200dc7f5808f22f2011406b81c102ba00fc03680772b92123c256854b028a07ea047c0d7038200dc7f5815d0262023c835810d2f3a1b3437a8173058202c40fb417381ae023c835810d006e3fac07e800b22fa120c0e0808b02ba1ad43e680dd22d65254756410d89961212047d2cd03f24334bb4854322f64b340fc90cd011e002c8be92cd1d5a037402e813101ae120c0e0808b02ba05cc35b854b0eca573422984a4811f04340eb808f007e0b040698493230e0b541678fe322ed07e675680dd006e3fac02e8131001645f406b84830382022c0ae84e50c021b7c36c80b70de20b040fbc1f7028b0ebc179947122d504c601b8feb03624d747b5412b88aa0cca06bc0d72301042e6f78f6a81af035c8c140db81b20374a238f6a81af00fc8bf8491095a156c8bf40419d9214fa005c49501ae3dac00590f7006e3fac0d8917f028a45e4022918102ba04c422980411d5a57241f140d781ae119c8bf40d7826245fa02bc6c71d59009e02b81f88017460401f800b1ed645fc24684670215002e0a2918122fe009c00584952b91002e01b9181028a3fac00590cd035e45fc0138ead22f201140ae83e308a604aa013c17f1225002e0429181006e3fac0ae802720d603f40059183039645fc40b82c1092a45ec79a84cb0d6a035c06d8ead22d605fc0fa4145828a45fa013c10d004d06ee01b8feb03a2075c0dd90f682cf4ea403b414588c604c2095c03f22fe4604246810b8ad612aa080c1bd006e3fac07e805f0362036401e808b02ba00fc6e88dd32f3a051436586cd255a152c35586c50dea38e4095845308aa45e4026840d094e0f848c182350d210106229843b08c6119c08591791ed61ab435786ab010a036436686f7008243341fa8166808300dc7f5815d01fe108c02094d1020241ac0b7891282cf059c0ed85012ce50a4ebce906a82cf45ec03180371fd6057401f91831e6a070404986b72eb60b0483581d711d504c6246803f0951042e01b8feb08a6119c71c8f6a820f138493e40b981c24f72049c4cb0526015e26580b9230100ee0b79452806f4604082803b00ae00dc8bc83ef2f1a14443ac4037820e00fc082934d1d5a015c7b5803701ae021402e803b0a9605748bf856b0ab6123c87b91830382042c8be848307ca115409890cd011e059ca9882b50ed61acc04986be856b0ebc8be843f09c236740ec917707621bf48b5416781ae00dc09890cd011e11540e0805d007e1bcc37886ab2ab6024eb4082c105da034c049916a826306b4891410b892a00ea083d17f051e00fc082934d1d5a015c7b580370076152c0ae856b0ac6156c2b490f72306070473f9509035a433424a927b020e0fdc78d4057807e04149a68ead2882015c89a917f1b460acc131916a80af041401f9441056a368c8bf403ba2fe45ec01f8105269a156c8c1803b22f2015c0b384d320d6132c08596cc80af4d747b58057020a156c8c1856b21ee158c0ae97971c4204c423190cd203e45f40d684e5134d00ee082856b21ee156c8c1803f269a3ab406e917b02ba10bc01d80770d420044835816726f10f8e4c380d7274104168c08105278243da082c03f23024d3475680dd020a45e401d815d252e04cc0b3906b22fe49ec8bd95c907c601dc06486a309961d3c8c184a708a6101a106c31723ea56b2082c105083d042e756815d08de3dac231917d041a10c42d99184820b4b0c082906b020e042c98c917b2302135c26a81791d5a5cb431a8627230a10c406484cb2306131c29f420da752261a0aed18102ba43dc01f815522fe15ac9f1820c890b150c8bd44418b92461a177c57f07050a4ebb0906a82bb0574756815503f300fc040415d80da07940ae8feb282e445a0ddc7832199065e27095fa807f00fc8bf414583624c94bce40b982de41aa01fc0d501ee03ac078916b1ed63ab401b8197007e098c03b91350172390cae440b98172552c8c3403f8172461c07880f521ee03ac7b580f722d61a8435186a50e961aac0a281bb03f2460c01f854322f257fc24a83e122fa11542418440807f3ab402e808522f6572479a843126761b248c2917722d215fc89a803f27f2114c0d692c32aaa433204fc28f013d07e675691810ab6552c8bd95c9086246142528453007e15fc89a41bb8526) (q (ReplayFast.packedGroup 6 0x5de42b480b5011e02f41ad9811260e03ac078851d1cda139c313909d0c1254b409990bb1bb212ec281859f1d0e07dc2be961d10460e0a2bec5c90b2615f47a389a28b9326a47a38a128afb164c7a3857d1349164e5a58d0913b915f67a38419299e26822b4c5350a0e1a04286832913111476bbc84e705ba521a283c0cf0a6a02d4286844d06b514062d6834e89cf1a0428692b2898f0f6c175826a894f5aacb44444183ee4dac9f389d887eb4a441e0909c83ef1104245843f1ce21a0c4e981f713aa41343eb83f50a1e4ad4a7489af210e270a1fac9d303ee275482687d50eee272c852879683ef07dc17589d30882122c21f8997139639c434188190c4e0fd417c89af256a54a41bb89cf094e270c7e58193098e24847e089c11bb20e749b4824921a507de4e58e7103ee0fd422081f713a6169424584a71386193427396a92a5226ba273c441091610fc4cb81f7094e270c4e781930c4e1a0c7e5864d13a61694b5489af256a14444e08dd90492436486595b121a5131e4e985a5087e27046ec824921aa18fc86b44a793a6169421f844109161a0ca748a0f0a1e26bc4e7864b2d510fd6220848b087e265c2e291b71bda14541bd83991382594c4e184e9139d07de4e989d5209a1f6c34c89d513a60fd42f285c50b7208ac0fb4441887e122c4e2844113aa271c93187d30fbe1e043a489cb13a6129c1dc81e51d86144434089cd09b65dbcb2344a785fe2712220c43f138a122c4cb82ff0882501446b89d0888310fc24584410b8226bc40c86270cfe271c09989c505fe265c4e98bfb06ea0ab44e6950d139e3f2c4e18419032638cc86d945f125d11064e282ff0882274446b8996888310fc24589c5138e0bfc4e989cb1ce2110433f8511139a543420c84c713865424253830b1bc1131e17f946b1381129e245843f139a144433f86272a12593c4d7448b9392274c4e589c729d62732244c33f090b37640b341f783ee2702233c6832c35115617f913c887f11044e9843f139216fc73890e513ad11062d789c6887f271c4e98223139a275c4e7973d0f125d0a211c64b0f4d101e2889508880b5d8c9fa43f78492177cb3c87c10bd23c821fac5ab138d0fbea0693c707b50f9e31384da87cb5acc04c933887c72c245af8f7308910f86b74832a8787049c22443b18be23c4c20c8a4287534c34b1e8397880603221bfc6792bde18221b6d6b90b050cce03e953a85d30ba498b927a85e7423c5c742ed855e1962174c5430b0d0b567c490df035e404a167c19306d90b0e1cb9618858355cc40d42b598d63172159c37326450a6630697f4852708cc7124265a48e48aa11ac121023e2e1210ecb87172214945c441fb83265ddc0f894d32986146428e83b507720dfc14c94a683f31e3c397965a83ef0d140b341d788fe08e411d9567089e00ca0e8c4b50ea506eebbe8eea82e7149425b94ad0cd6139a0b3c249002105768459776808b3f9c7fb82591cad005602283e70d1a00543a6857d0d9610647ca84d0828b0c94098c7210fbe16b4319410d8c2a48fc2cc410b8b8e2a2a07fc0ff17b504069b0978681ff03fc0858c472eba560c008833d144a343403a8101021a04b6b00812ba6c2161a086c4a51d6d040607f810b188e5d74ac18011067a2894686807502022d6c79b8acf026601fc08f8e468217311c66c82ff02162f6c18b83b30e863584bae87271e4d042e0808b5b01fe0dec1c2837d1aca326c33f892681ff358c2d680ff1ac504065ed8c471a12358207fcbdb188e036e9f380d784665c9a058c5c12c95024e2e0860f046e5f1a048c385295d023ebb089452d62141a02ec535112e0ba4403400d8d06003202bcfe12002098c725403f84b63ccc01f80571e22098c8b3405784d20994754403fa3d63b5c133914c807746849298595248500de8d1858f2489009eaed8c4c80275a7c75c4011a2fe004c00890f7007e4f0c8c040138026123c8bf4013802243dc00581d1230205ac0a8400b806e3fac009906b01fa002c8be917b07d212040ae917f004e460c1d496910d95009e008928f21ed004e8bf8453002243dca3b9180802345fc8c08011011e45e406b81c1001645f401b8feb02ba015c04880271ed6036422a8e3902561ab435486ab0a2e1b3400980b12f3a01748bd906b1d5a123c0eb803a804f015c8c08011011e035c0e0800b22fa00dc7f580ff22f6036c7af80270d9a024cae440ff80ae03fc8c04027802200dc7f5808f22f2011406b81c1001645f40ae80db1ebe4d1435280268123015c04891810022002c8be808f22f20f9401b8feb008a035c24181c102ba04047b580ff22f6036c7af80b1268a1a943b2843f0806009e03b86c3004e3ab207fc00b007e03fa080c3e508aa38e4b72843e81ff49ec1fb801f005e123caa384710786195408040b18022002c8be80d709060704045806301b61ada02bc091001645f4047917907ca035c01b8feb219a139430086e30ed6389c229845508063dac3c18056812300dc7f5808f22f2011406b800b22fa057405890cd01fe06ac2728091025902c68c0808f22f2035c0e0800b22fa00dc7f5815d0162152c0958f6b021603740708ead22d6368c15993488217057401b8feb001645f406b81c1011e45e4058854b02563dac8c0810b20d61b44086412b88aa0872086d1810ac6004401b8feb011e) (ReplayFast.packedGroup 6 0x167c61993750faa1c643bb86a10466161c1fe8e8b18511a8653f86a506551a4617c805b012516263508c290b1230d4463805b14fe049c34d8b110b0630ac1198c0306560b3c38b8c2d24d254a455b8c328b131a84614805b182a1a4453f81272f7a112411983fd0b111aae30786c108924b5c1fe961306551a863508a7e8d4f23d49b346a18d421a960938c288d43309c2df805b0c1e1b0496b923106551a6e30793cf046e3e5a348cc350b822c442c18c2b0466263c601441b88360322346c317258e486a2f4d57708fe208c79d95668afb5c8463144f7aa6e3ae219ac33517e9139e1bd9092866b15f45fb84e709ee560c5c5824900220cf40fb83350ef62f042b4863f0bd254a45f68a731d7603fa2f4c4a5233d15f619a87db20990cd62f48bf7171618645fa85a1066a02d4326857d0bd20cd405a97dd17ea2fdc539904d0d1a1f542dc96530e5a09cc9518bec8d1b0cd405a85e917ee2fd42d084e717161c0c27b8377049241343f497272b0600443e98bf904660d143918683040609acb7f9092866b17a45fb8bf50b42139c5c586190f3613dc45594e30b8a0924826921f0fa617f4391833506f60d761ae8ec08bd317a43468b8b09ce13dca948bed17ea2fe453984f7185602d40c987cf28d11a3627384f70bd203fc539952917da1a1c84f879b0c4e2e2c5078f3717ea560c05a8fcb17821694311824903265f7486b81f90ef2211c2bf90cf21a649fc2328e770b6e10bc2e2859c8bd32f3c5e085af178216fc34c87712f86100c07f45c983264b7ca954593afc641a2273cbf50b4a164c5d882ff09ce2e2a2c9c4f70b262f3c2df8b8b29c617141fb459391563cec27b457dae2e2f3a273c4e7176114d631185c70af913de5e084f717622fd458285a30a6a2fe430d85c70afa2e2a29ac53517ee19fc3138fdd17ea2f94ab48419061637645c5824922d913de5e08bf50a6a2fdc2c985830b0e13dc19e863f1716560c0fb9601049201d475c44f7ab0600442c985c90b0e4c645fa84f724c9164e5fa88550bd2164c00845e98bd201f4830931708522fd429a8bf7067a2e2c0fb82490ad215fc91745e9960a0be45fa853517ee17a419e8b8b03ee4d8412480751d5517a658282f917ea3ca45c545c98bd2560c2e445e98bd241848a84601a92a161a2f4cbf50a6a2fdc19e8b8b000e07dc0fa824900ea3a622e4cb0505f22fd4899859384922e2a2bec3850f7915a62d480751fe63af229aca7317ea18543058b050b82168431687d50fae1c3429a8569179e5c9c04c82332f9915a61e483fd17ca1a6c07f453597da192c9e7451d8682059a283c5a10a0718b43ea87db0e1a1a6427ed2590d26579227bc41917c9139ea3580b4888f111c3db44db8b821f2a246c1d7031d0d9612e8f0c86534f14a304279a83e0204b00957084e309c49b541ff85f208dc13894a2816b03fc64380b5196216ac5cf9027153902d613c80ff065231dc5cf81ff016a328c08b835b89663eb20ffcb9f03fe32ba1acc5bf2a350ca617f8caf065209e45cf8c0d2e1a46ca194c5af190d07fe0ff89fa84f309e45cf4313a02618fc81b427981fe2a74093823301fe161c1fe972b2601082e763863f1da907fe60682490c465cac651813d06721c9442080fe83b30d0400840b5867a02d46578c0d033754dc0b340b5816a2e7c60680ff067a32bc12480111bb2217c003825319660f5406894011e62049c54e40b5867a4a446068caf196609245cf801110be001c129953707aa03449ff8a9d1e6201ae09380fe80bb01740cd85352ef2143484e81d9016a01ac313909d0d0251f41ac8e5080d707fc02e853503365de413c850d04165684758806b213a076406980eb10ce03c440784d30c4e0084007950d06265efca8f859f0c7e3a1c0fb8dd905de15f2189c50d00ba14d40cd9779213a076431380b50d0239420ecc1d906ca255a02ec19b2ef20174194895680bb56840ff819b2ef20c4c10580b500ba180c433923706b50176ad0819b2ef20c4c286820b04f202d429a86810cf2017406980f1074644240a990ec88832c7c5848b5f2dc2297a1adc341030a03c4b3743138336136c03542798a6a1434246849309ed082e2868535203e20120ffc535016a1a041ad419b8a1a14d40ff901f016a1a040cd8e8109fa180c83d419b8a1a14d4ad08681257a066c301850510ce082c2b88f55102e0e7cb3f420ba70e07fa0cdc1ff270e066a0ffc0b50a6a1a04286831301e6110432c83752a8219ec16e81ff041609e2220d46528fd0c4e05a85350d02143418985090a0a180c33c91db0b790c4e05a85350d020c4c1adc8970cf6180c43391db0b710c4e0f280b50a6a1a0428685c5093216d42e983290cb207fc13c80bd1eaa03d407680e70626189c84e8e512a5a0d64a84859f0c7e404c4ca82d50f320d0e4ce8a668627143404783290b8a02d4ad0834306263e1cb93823320260d6c0eb8f130b4241343ea87190ee611021add7ff1e2626542d093e8862702d41a18313248e597c8004313857221540089247200209747254279ab4214d46d9827923a6219a0ffc20503fe5a5205ad5a10a6a1a0428380b5040220b410480d30ba619ea05ac4e70a6a02d4340850d06b6416433d839d034600b418985b886b715a429a93070a1a02d405e835b00d6140c26984fa8a0701ac26d850d0a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a44286873d1f825f1416d818d2fca0c321b7c2070d0e15d42b986572a6a1d94a0e8586822b29d45c681f7026604f472e8faf0a2a14842929237066a5b645f7410b82161a1c08b811517ba1d9c53a8f1309664a445fe836f066a154404b915b0b8a2e841bd94e306e658d21b7c207031356dc85b92370cd9045608592910f061e04307876702161a1c32286110c9204540c480ff1a6a148456885bf012e4bd464e92ab03ca37020c4c127022a19243c0860f0ece042c0358ac50b7e3bba08ac7810ee6045c34386450c0a4a4410395b7216e48dc36386af0cae143439e8fc12f8a06241ca836f022a203418647818ee6042c343878100d6144410386ac8f034a4408587830a961e023c1caf1024e35a2035c06b15d11e063b386870c8a180c94885212e2a56523b9c10b1e251dae5138a45147e1b145094767821635540858be7024e2b6a3b2d49530520f7a3a9c3770cbd0626948868712fa062235fc1670cbf54dc00383d68217042c2f5c2492b0600422f1ccf504a2467a2a8c52125c2197c3fe813b0f4a21a40c4410b8bd61afc3a98551024e2a1408598071511042e2f586bf0aa2049c54284b3024626640858117040e56dc09d86af0a1a197c2928a868aa31d4c35f85eb022e4a446218a83023e178c4f092370aa242dc08f89e1040e310c20d8def083209ec7a447538d7e312436fc12715151afe08b85eb170a298c09085e303ee48dc5c68b87300e0cd410390b70cdb37bc40045eba5225b445c845e3822e4a4411a85e303ee2e1c5c88b8d031256dc0f283350a4220dc2a745e3822e08d494881271886313462489e12b6e1546c0380fe8a57250cbd044db8cda24ba268d36f0169056684181591da512ae91396671c890b7616e905a89030be4b5644438c9a136a1f4d4491db90e362d29256849f442c8418157201107be2e094b683cf4484240912883bf2a145408a83297e2a2a0e1c3172dae0e14b168257168906b69b580b4812f148432484d106c6134422985bf035a17342e5854b0cb612ac29f8e7509c2025c0f681ef03ce093c29585471bfe076c0ef838b1b8a070c6db424f892e126c7068e050116018c12740978cb6152c255853f09c213442298e750bd616fc0d685cd0b96187429085511b9a1e7c3d0879d27fe4ff4373876d0f0a49a424b849b02aa536c97995ed1c1a38141c6806307d2110c3b3876b0d9a1afc04b932d099d12ae26884530a9614842528e12835b148430e865b0a964b8434f92cf0ff61ff434c87a50bc615440d68e231c26124c25580f104d236620d6ce751e46386424f854703b637140d581ad1b62306c6d244d189a2456c1c58521300e09d42a685c50f3e1e342fd965318b5165e43981ab26dd13462688521300e15343cf871917a25e4469a44d1b00e2b12176c5b9022232a47d442438b7e183449892790d32262a081c31726a656b200ac9fd020602d400a8a01048600545008103300202d2121c52113ed040e08189f507fa07dc048801514021d4c4cd89f7275a4b143bd93010f3617f4a2789fc8207040c288874d0d0a19640488e71002a280432487530b02161c4fe93611286171c24a96a91362577c17689ef13ee0bfc20c868c820727cc738801514021d4c2df90e513f9005673886df016a01743a6867f0c4e024400a85bf0b8227cc4d88511280a577c13d89f713363f2c4f789fd275a0bfc1568133083238cc80281d31021005604886df016a0174af389f50d821de43c287ad002a27ccb3189f6802b1b7c05a805d13f212d4af3874d0cfe189c3a98821103a114c4fb92c52b5627f420c930b0c42134428a81030cea171437d859724da090c00a46df8eca16041fe85830466266c36f89f48ecb1d4c4fe80910eca0ff44fa948b13ed1d963b289f30b0e0f244fc8233133627d40fb93ad1b2d1d963a6854b08a612943b2863f1bee16fc3a680910a96114c25289fd0cfe189c3a994b713ee09ec20c8e048ecb152c22984a513fa2764ac18249233d1d4e2d780908b7716ec415475185fe5e223a7d2d722711d364ff81f713ea451c4cd4097812e07bc0da409183ee024450a8f5b133d1d2e615873b8da23cea244d2d724bd02464ee809103ee122450b8a131a1226d436889f10e7608cc95485bf141654a44cf8a110fce283239dc489142e189c5098dd9049200442c1863f2f7217c47fa448983ee016c24480b113691226048865b09120dec1c589f118563b02244c23f1425024650181f713ba0c5c2448a17070a0bfc7e189b5070a187c04883b30b8a1d04a7185b90e5a3c7c4f8448993ba122450946f38c1e2024954865105d608cc39a913f056d1bc61c595f28d1b3b34a50863f23810eae32486c10e4e1a341d546e385d64e4a36fced103ed1b6642e95ac8da31a0c507448daaee123205cc1bf01711b2e0b788b88d932154c0f46c5880654622e1d6012d35117e2e1845e875b033c1d646c3821e053a33ecdb52f0515b62b6867c8d6f1704a7d43ad81a20eb2359c127096a064cb6f82212d911abe34286ad89a624042ba937b24fe3c9400d87b28367047c0d946a586ee161c9ef95348d4316e413992588b13182c641441b986a162420d8c270b7e167c30790e51861106e46386a11862171c3528b11083630544598f3b2ca91a9653f805b0b8208dcbde8c288837114c1bb8887185e106c61446a194fe) (q (ReplayFast.packedGroup 6 0x4174a0f9425022a0af41df876487df04cc0fb83352aa240f411a86af2c110c161bb888681530c14288909f01510ccea0689450ae902a6022830501520cf4288827907a2068eac1954c815352f4022833d2712053c199857f0a2245c49b0868721522154a0596990796252c2bd905d015202440d18ebe8667011419e93610a2242a442a813307a21b0a182c3050d4a010c022833d06660fbc3ad8fe5046a3c4c2f8841904924574024913a8eb708dc4ca900904c6095c72a93a31fe90fee17c899487df1a941828045067a0ccc0fa800720c2457c8cf823704b2265472a4333808a0cf498b94bd26c2053c21483ef079e0f4482e8091066639ac236836e8667418419943ef808a4c5c2148855067a4d84a5e814f0ede1b0c2bf91950f1239547378efb07961e02182c6a5008a0cf434383770eb61da41fd91150852215418283ef0d87097c74a8f4107610c167148305054a04421fdc6a50eb61da4a948377008a0cf43438637047615fc42a8797079e0efc15882a504f60fec048905d2d621b0c30443fb8afe0ccc75f93e3136605441fd81a703451e5e0218045067a1a1c1f787892a1a3edcb1087728f131dbc7dc919527c639547378efb26d21e0674983b08ee714fc7858e551cde28bc09e82348edf02442f890731ca91da6022833d26c11d6e1bb8045067a04043ad47659bda16d42e1475b86ee54a43528045067a1a1c3ad92a5256e4a043b2928d22be467c12c8f028ecb4c549bf475b86ee1d943ad87678456001c15b475b8086011419e954d079e3f7c517875b1a56417420c80750276449c77d4765808a42741df8dd92a991abe25b87b92c711a96022833d02651a3e05f93b089ef382c12944aba0ba0f3caa64477895608ac15b43a9845608b4a9b97ae85230e2c11f4277a75a2992054c0eb00a2450c0548471213d08d6a3382351506048c531424f95ea2bdc1c58b0a834741744008fba82b356ec23b8fd08087011419e804313c605641d482492b06011419e81331fe90566022833d1486010e06483a9008a0cf403a824f0d1e09240218081122602fc129919e8087045c0648045067a13dc75c822b045a094442a8253000e0124bd7802d042e03340d1814f146e39a477d8e6f02b23b147528e7d082603f4044829100864e0413b468f970e047c542424f8192011419e824f026619b603a8e54849f07d404095dd26c222e405f80ed04a6093c7fa82571fc90ea60648045067a1a1c5188c5300ea2f9c5188adb2b5e1c7c3be86d7023e04cc6aa86d91caa058c1d48d6f122607940f68d3d0a1e15ec6ba42c3a77a0b0a323c64901610dbe3b493191d2d0c3611b832b0e3a1c0cb7342b38c9255b210ec37b047d052612491a6822b507ca1282be8217459412c8f0e808b042c0229291022a2e1c5c88b81029220d43fc87852c8e2e120a4c10b170e4a445c880451702601c19a8419043a0524286981103ee608403a8efa8293042c28a852106de0cd2085c1150d0e042c022830d02924c641599291083619b4323859f2c02171c32481330d1e4e7cb228b17046e153a347d2c3029e5dd44f189df22622782159c30d2632052402282b325221a9420d42b3a6320ff4022810b0192278c6288a8503da1a3a0a4c30d07fa011408586870c8e4a4408a86af056615fc20d931902920794347c6a518a21a3c62146a5883247fa159d49530521d94a4982b307a90526343814910621a948c7466d808a17ac336473da48249442ca919e8d5f1a1c1b782070d5e4dec32b87648cdb0114948866d18ad0c3608a9291061a315c022866d883610642a8c27b23fd0c3608a804502164a4420d8551061a10642c393bf262e10a480845518d0e191c02285c7022a042c2cf92911886106c2a88c39080647ec8fb8ca9264d15462c382330a9e2c5c9cf952918a24be4627454facca5aea186c68725220ddc2c3830d2ba65d8cabf430d86ee5f94088954507be4cfc1eb418d86ee0f5c15297ae822b17ac0224049885210ac0188f18808b1a1c323859f022a0634022804918c20c5c186806d020a07fc07680ef00d22dc2186cd2704f653ba082d33d0b0d012608286872522042c02280490c8a181461880c90a9e0dec1c5830d1911153e3b78d0e820b1a1c94886470216045402280490b3e1914302810518a60c5c2a7827b0b0e53bc0368def267a01f40ff91f126465efc5b2454f86f60e2c652830d86e65ebc1eb83d901e603ec2c34105a522042c0c680450092456c13a837b0b8a482ca289754809334bc90590151f6e0124a774045808a063408a86870c8e15fc082830d16e1041634386470afe01141fe81150c1e4a442a78105061a2de22a7cb65061b08dc8a94105aa325fd42e08b5c808b1a1c32383770eca197c0c6810b252215fc082830d2a5214fc3ad8044861b129481b4105861a14fc3ad8104861b54a4b664105820a455412c8ee0831b0454085818d0b7e17042a7830d187a2d4c1bb96db0db2350a186c115273e2d9458e830d126e26f22a7cd35273e2d720c6c11502164a441ca8649031a0e54324854f18a64b4456d454f8c9212ccbc58fab15150e566bd8c69244235a2186c2070a221aba0c6d657189104565ee8be702164a443438b8d17fa045419a8521261a1dbc3bb837b07161e7c5d0854f06e6532208ac6870c8a180c085929117fa0454103836f0d5a) (ReplayFast.packedGroup 6 0xea607f83531b361cc43b894db044624ea1a9c8bb114a025c421429790de22d40d989930c92021c042829706a622144a943538b82222214bc953010e0214a7686e526ae366c47b8279afde12320d9c279036606e20f6d4ed12a506e64b4886f116a021c0428953024e431ca7641b38c4e06cc0f688772a52223c44d8297112225740dc833d03ed0a5e043808b010a022418e83530e621dc46de41ed8d06189c0f6833d12ba571c44f88910b3e183432681ee83db210c0438085011207dc0f681b50dca1bb49ab81b911220d4c2f684428373210c31394e5111e145444f8e5d114906ce313808701160ea40dc8297036604cc45e94e522e208d427a84f31f7d06ce1d483c1052e021c0428d9b0e661bb4a7681b310510a5e1e08155079e0a5c6cd83190c810a5e0438085052d06e61e08087010a06e41e783ef1c6e366c14bc8ef024e53b4972829687df208471b8d9a879f189c043808b12ba53948b8833d09ea13cc0998829024e3efa1e0c0851b7e21221ddc8572a5220fa1d4c627075220fca94884910ae216c1dd8813067a21844ae88530966212c32687ea87770eec425907125de366a1ddc62729ca145496d88608753021c04283bb036e0ea437443bb8c1e189c341811f024e20a443f833d2a522574ae3893b11de167cc0c43a98ef24b5cad683270bfe130446542978c4e0cf44ae88ef261a23c213cc087010a0cd443280ff024e53b4863895e849f177cb71854c83eb143c95a41f383ee4dbc00a41db89a20cd20b2c97b1fa50566bfd8ba2815700c414180a98b725cdc2de408fa48e3f32024c1f31ce50116ada92c48087011419e804300fe4d84489801d04a2467c48981f522be095c8ef40438152023c0218045067a1a1c0ac859f0c6e1294127816501fe02ac04889e7009228fa055d60502461dd439180ab185e349c3128317239102ae33690812f1a02aa0b2c1db0d0e011419e8043011e02a40ac859f0c6e093c2528165012201245138a1d0ed659acb314049849210648cf80492481059618b8625094a04f4b5781650492342419c87251082178c5a141659a1e42ac0918165206d076e3438045067a010c04780a902b2167c31b824f094a076c61896af13d1076e04780a9094a010c022833d04f2024420c81da84f3010c04796af184e30a420d966b2c09093e25281f7066a093c14b8279170252fc5c14297ad5e2f0a13cc1f7027a07dc7819807215601d48288bc6849f07dc5c28bdd027a092485588dd233d0566054808f008a0cf4252836f0122093c42a858125865ccc0a78158849f011419e808f015212941b780910b0a4b0cb0e9733029e09442554159808a41741e78f40815710a4a8940a9811e011419e80a902a250344a280bd019e5c22054c045067a04cc0478043015204bc24a842b00924c642148fb70182007c055824f04f207dc8cf8249287a056213cc1331a0619b47c78234849f04cc789824f0cda09e2054c045067a04cc04780430d0e02a4789824f04f219b47d7941f303a4d840fa813d0cae3f945c682bf0eb509e65e18d0f126e30c2127cf1303ee024450e89e9144e0c5c20193008153011419e8133011e010c0548913049e0a5c0488279083216a41fe961d03b65e5412882492756268c7f78eb31ede15fc26e81b1079e43ea14bc045067a02a4489813320ba0f2c2b74279808a0cf4489808f0086024420c85a903b6092475f8ddb04a5093e022833d122604cc047804324ee03ac9ae80ab003a09442558091083216a475f824903b7277ca6789e08153011419e8133011e02a4a0f81db1f7202442f8905d079e0f2cc1284771d1d076ea0f81332c3a52e412880e92a9a15fc36140a9808a0cf4099808f00861a1c0ed92c32c025874128824f01220dbc20c919f0afe3a847dd83cf1f6239040548572849f011419e960120ba12ac1e7857f1e81076e022833d0266010c3438279052e076cc0e857b1f7212ac1e083cf04560ea46ec86c9146e38bc1dd824e852f011419e813326c221547dc905d079e1dba0edc045067a04cc13c804303b63ee425585f10456001c364829715f60eee5a18333926e2c420edc50d0cae011419e813304f2023c021868708e6020403f81f5020215cc05f801d003e0f6c382825310720e6496981db1f460a5cadd8b1284f3023c022833d0d0e02447dc981d08e6020403f81f50cae14342b9801f07b620e4a1085b683b708d49898f128153076c833408f808a0cf4343808f0a22607405441158a2209e2054c6a50d0e011419e808f0a220ccc05481f720ba0f2c937408f808a0cf408a97a9008a0cf40478115283e58042e184971cce150208ac045067a023c4a280a903ee1a1c352905d0796196428792b72501023e022833d022a143c04780a9066a1a1c09986590086011419e81f707760f2c84e83f50a4226b4ace8a78822b011419e81330086011419e80a903ee0cd43438115283e22e41f783f52aa2145c31394e514e23f2c40043f5a07a42bc0ab912e87df011419e83cf1c160fd49f692952aa2580c8b14115808a0cf405481150eca4f1c0a78151213a00b4a5e80cd2aa24cbc7ef4115808a0cf405480432a520c1408a86af0eca4f1c84e83ee8ecb011419e8133008607dc82e83f52aa248e43b946af808a0cf41bb8100822b011419e8133060a54a41bb80a903ee251495b853f2502))) (q (ReplayFast.packedGroup 6 0xd4414b80cb01be0e5c4a480ff12060d4c3c594d6872f021c04294ed21c61ba446a92d712c10d4606580870116218c42d94c30f1e4b5c2554297810e022c14b86e90dca4b5c96e83510196218c4538949024e56b446a42978196021c0428397052e218c45394ed12910e5e06f8087010a213423b8894852f021c04582971086216c42494c30f1e1e5496b87352366366c119818f10950a5e043808b052e0d46a6184ed096e251a14bc78f0f2a4b5c39a8297113e232c8d98d9b0466063c47742978f2a1cd496e864b052e021c04280890c1a53b4447825511220dd4a0297a311350a5e06580870116021414b897910ea2564a6187950dde110a14bc297072e0d4406580ff12de021c045808529861e5437794ed06690e5e1a880cb01be021c0458085072e24341d494c30f2a1bbca7688948753037c481439786a2032c48883a907ea251c1d483f5010e022c044860d298612d43ca92dd0b921bbc1cb97a307750ea60dc86850196021c04289490752144449f85bf110a229a1d4c0cb2a1223cc453812707510fd6043808b09de1e4c3fe8525096e02242e48e312a4a1714a7188bc877706e40438085110e0eeca76889a877706e4443893a872f0dd4478435186a21e4c1cb435181960d4443143979092037c42687330ffa164c22d4351810e022c2778860852f032c06f8297109a21d443183f510910a5e06f80cb010e022c042829712f224740f88dfb096e25b214bc0cb010e022c14b94d70dca4b74a8a88a71292049c9a888d4852f032c06f80870116021444a890d2a2a1e54377847681970e5c06588bb019606e406f805d1086225419a94d703e21bb43a394e7094d032e06f8087010a0d441dd80cb120653b40938ef081970d4424b81b9019619fc1dd829701be021c04594d703e21ba437692d70e8e46cc4b083b9076a08cc175837b213a23bc1ba9509057e13d42798e612181125e065805d07760d440438085099a1c7c3768496899b01744b080fe81970eec1a8839701be247426680cb13051336a6b86e925ae25844ac43bb872e0eec06f891d06a2032c4c194d70dd225643bc8127261a25b2065c297072e23e41ba80cb03710eee02e88d906a2037c46088cb29ae049c3748779261a23421a8c39710ea06e433f82971096022c042885b2a12143c42b886110a6598c20183ba852f0a5c421835110b512ae42491b310c208cc3bc875486a3366c3978779010e02247b888db10c10a5e1a88087010a0a5c02e8335099a03fa14bc397010e02144ac82970e661bb4221d4ed11750a5e1cb829686a30e5c22181b9010e0224a6b86e526ae366c1a8837b1176129ea6b86ef0f52427428a97768887037c0438085094e21321cbc0df09560e5c42684432fde238c04b890888870e5c06f864911fe536c2df87710885133668c8d9a898b123447644ab8372037c0438085072e213448786850a1a542447184a7912a366c39986ed08ef53b4481439784f2037c23b884b11e2224430e84a7070a0e5a253c649010e021425388ed0b7e221447744a7810e021447794ed0dca49a43f94497a9da03fa23bc087011254ac396927488b7037c0438089109654ac42644439f2622521fac385010e022ca8a93732ead0fbe044870d0d6d0e5e460838111790a5e6cd88ba8367021404486b70b8249c206fc0df0366010c2698087010a0a5c44f882910b634b446542978086134c14b88430086134c14b88130086134c14b83970efe1c848388848872f048c9868860852f0a5c37492d70ef20e5c1e0c1271d190e5e0fb95bf11490a5e043808529da06dc0f6c12103ed06ce45a886f010e02140d9837311ee366c39986ed03d906ce43780df010e022c04296db12ea254ca61878b29d9037e043808b010a06cc14b80df12ea254ca6187950dde22d4a76886e81bf037c1cb83c110520f040458947094e232a1e7c4d700850f061e081f701162294253888e8783022c04394c30f1e1de4a888845024e204a1cbc39712b50eeeb20845a875354746cd439781be20bc45389492c0a1dfc390907111a9037e0418087010a0cf41cb88a71292037c49288f31b361ccc37694ed10c5037e021894912b60cf43438085011225e429f852123721ccc3fe8d9b0cc623cc1bd837307ae4634431812701be3ffa1cbc087010a0d4c3ca86ef072e0ea44a394ed10c10ea6041833d0d0e0d4c3ca87351b360ea449283730f1a1e7c04383bb12b222bcb6e43bb8a2e12dc1a987950dde1e3c3c28087010a53b4375930b10a50e5e1a9878f0f0a229444c8397113d0ea61a9878f0f0a23bc47888e9072f145cb2386ea86a7021c04594c324ba251a14bc1b3130225bc4af84b70106021c04584ed066a1e5439a8d9b016a0a5c46c8627124a539419e8515261e20ca14bc98311b2257c30f8087011612dc29284ef0f1e1e14266892d08321baa0d9c087010a06cc14b8353072e0cd44af892d01fe45c42878865128253b49729662872f0d4c1cb91710a1e216c43a885710c21b144294397a2e2143c1d4860f072e256449d89473016123443f4397810e021409394ed0dd21de4262930d072e24f21d4c8bb113e226c45286c511310d4e1a988f90c920ea44778891010e0214442884a875317042df887b2a5223b21a9c3a907760d4c19a43bb810e02140448d9b0e621ccc3b886ed29da536c74485c10775) (q (ReplayFast.packedGroup 6 0x1c0c11984c6827f189c1a7845b027e318c17c8237280a30fc74f870f25ae063209fc627027d0dae313834f04aa0fbc1b5845b951a342452f436b8c4e0d3c12a83ef083a105c1b585fb0f1e4b5c221c3dd26d5107662a8d0916cd0dae3138255069e0fbc20b8605083a17041b5441d963e2d7c7b986d8882f31746848b6c86d7192c30787cb0f264e740c8836b1656342460843efaaee0d74150c62707de2b9456e8517054208cc0fe83f5a6861c7a1f7c6270a960fbc64f95e30f1e0a8496b823303f90fbe1f68127194e585c6b84255aaee1a0c02e81e903ea0d441ae86271e020d3c12a833517a60fbc5d142558c4e3c041a783d904aa0fd457583ef1541095678080ff0b4a327c326825487eb189c09383f51aee565c0ed43f58c4e0d3c1f68ca707df19342d2825487db049c264930d18223cfc3bf43d9958e34fc69b84f919250d462d681e903ea5c9c11986110c621f5438c80bb07521f6c34c87030eee189c1a28683072e1714101942707b60bac1a890eb2e0d06b60d68334875318146e141e983d2189c05d83452e4e08cc2d68683072e4bac30883a90d061714101947887af3a0c1d4d79b27ce5df20f4c68303d217141cbc67b068f16dc279865883d31a0c9758627069e0d1c5c781e9163d0d1e313834f0b4a58441fb41e98b4a5aec0f497e10f7d07a630781e883fb46cc0c6c2f3065502ee0fe86830cbe00441ec83d70cb2017417581e50d06189c30886050a1e02ec77a83472e4e08cc0c686310faa1f6c38c87770d320d461a896e926d6346c5c143519a3630e49868c36868f15f462a82f31ec2312a05dcef50c4e02ec124850081771a0c313860504920d3cb938233031a4f9c3138f010a1e017434183352e222f4432680ba8583049c1ad41fd8d0607f41eb957707b208040798ef52bbe1564b3f41fd8d06197c16085150cf60f641eb80f32aee0d1c0fe966e868f189c00883470b5a189c2d99214868f0d3c74e857d0a2e0d1a160c68307b2197c160434782ce3152160c351058207943088347282a35d21a3c6830c4e0d1a1aacd6f02ce313a160c35103ca0b042578c5902ce35fa160c1e506a214cc19a86830c4e16cc2c182c1046643ac63043518d06189c1a783478b660b06008858106a21b84160866f068d0d4694d8427068f48642c792008543189cbd040bb8b7e561ca9985c505d619ec05d83d484ab16fc9a595b32b0d083e1fe9770811f07dc047820f0029075e18c864d0c1e16fc36092d7221e032e2df85870b060ff42cf83ed0cd6561a047c08f140e07dc4f580cb0da204fc4df40cb8196291a09fcd09069d023e0eb8a3b0c9607dc307808f143e04fc3a68e3d25ae09542c18233064a0c546d489bf05fa38fc4d542558b3e075c04781f70c1e28ec3258a1f0b7e1e9c3df813f0e9a0bfc04985e12fc626fa09fc1d7011e287c51d8a2904aa08cc2c383fd027d09560478a1f2f9607da047c255002a3a14047429bac86530a12aca29135607dc09381d71476192c41d874b1eee26fa0f1d6270bfe3eaa0ebca2903ae291c02e8a41075e07dc26c81e2841f28a492384c91465078e4d5820f02663ad2024c3470091075e0eb874d019707dc4d586490cb6032c51492471e5d075e1c0808f83ee26ac9b887410e325e4451440498266083c024808e8367183432840df85f25f1a065c5c10b7e26fc6158a1e81172f4c53b80991611022620b841d0191021e314966f235e078a041c0cb01061f541fa4085891a36a2041c72d01060224042808712760ea43a588ee810f022404580870f1a530c042872d01be226c49f8d9b0989037e041874b036502163738087010a0e5c04283ef01bd022606580892e4e1c64386823305420d42044c1d7046602220ebd7270195022622987190dce02248d9835481131e3439680df01060224447829b04aa075c44842a1810a022415040df8196037c1fac6310196186430b88d08753366c44f4355810e021442494ed11950a6e043808b0751037e3ea80df05360d5436881b38e5a021c04481b3111e5eb4448435585361f543e992690eda020c1aa85c507ea223c45d86f111221d2ca6d889a87eb0a6c3ea81b30e32020c3a5818f03ae08cca5a8da883671cb46cd86e7010e02140d943bb850a1d2c176435585361f5439683550faa1cb46cd86e7010e02141dd94ed29c623ba1aac0870112223c45d94e306aa22421ddd4e310950d461a888788537021c3ea86e7010a0a6c1cbc87710fe53b441f4351a36621da14dc5c10faa1c34a8541b3909653b447740df912a23040658087010a53fc374890329da2132065c1b301be225446080cb10fa02146df41b3819606cc43b8351019606cc14d888329ae1bb43a3863a853706cc1a880cb10f20a6c445805d072e21fa14dc2ff1ace1baa0dcc6ed0e8e4e520d9c1b9036608cc11b888f05ee032c06f808b010a160c375859f0616092429a88bb1bb2161c8b7952f1ed106ce0d9835105ee0214044829b0e261bb4a6b87110e8a1c2c96e808701160cd4447852d117601741d4c8a72986227a0d9c60f05fa021404481b286a74c149c943518196037c0428089107e213442d860d10860d4411b81b38d7617e40d9435181be213406582f7107d0a5e28b925d096e188420c944c81970a5c06580df010e022c0428351114e22544218335113e12d40f88dfa86a3) (ReplayFast.packedGroup 6 0x35d402e84d31ade28c46aa812300ea314c2d79617062e07fc6528ab916c91c3e6aa854b0c4e010c5f3860f0d0625941f7859f0c7e2494652864d12ce605c5b28d3d03ea2b6c1678d6e8e0f3724a4c46fb98a60d3cb798be6872b1e0c1ca40a7a312029a194ccdb183209243838cc919b632f41948cdf301e1f043d68c190c46171c2d186fb19a90ca665e87070dfe337466d85a31832189c5d58dd9049234240b38b330e1e18fc389874d0652255c66a950d08321c1429b96a51d4215fc75f47058c4e19fc8db8e510e0a5a523a6c6ff19ba336c65e8cd52a1a4512389ccdb1756306412486ff19ba3764b188707199216fc2528dd505c91c3e9b3870b894a4682383ccdb0e0e2ccc60c8d0917551c1e3838c2b19b6337c60c829118e11c1e55386ff19ba336c65e8c190cfe189c0af80ff1bb20174a0285110492335c1ba90a919aa31c47e584190326434237fcc1917560c5c66d862b0dfd1c1607597be8dff33742d9904d0faa1c64918832482bf152c0af4215a9c6574c6c5415f81fe2a9c4828cd502be16fc2e08cc916663cdc79d844718e25f7c66b415f81fe32f466a86270cfe58c44138cd70b5e52dc3268c7102be129466d827b04291be697685ff21dd1bde9cc8b7e87df189cb4e92c880270fbc009453f950a2aa452b8a6f0a7e2b6a163c1bf058e02e437b80b68dd70db49d246e986ea0a1482a847f0e963f548cb46e5991e409c54a46e195fa1d4457c46c9ac02161a362cb970ea22e4a361c23b2e4d16262c485ef0bf24d5217dc6090a5e0bec25e46bb80b634445e28d05024e16fcb2b841a86474b0cb0e83228d6f016cb2b964d1851020e041943a8d6b020c37f46af81064ca2352c0830f99051e04181468d43020c35a468d810652aa345c0830d1502de04180b68cdb020c3b1466ba04247da331c2f905fe2cfa320cca909261c1c95c46298a6e2bba30bd35725ba064c4b994dc8bdb21543b345eb96ce170417e860f0f561a642f385af01910da62e0955f0f56032c2e2871104661a82172c6c10e9e032a16cc2e505b20f52114c37304520da22f1c6492261173e30785af0b51172607892cd02090a5e28b84b7052e4c2c21d87870f36173c93645a985f2381a257c63f2a2d058631381d30a7215cc19f863f0d4d030e2a0844102c2134ca868dd9018616a425745c38b3e0c5c11b81ff294215fc8a445a98a82110431386a70b3e32fc27785a9183a316c17f84190b0916a627784d3088237642d48ce9049210648cd45a988823764277858f0b27106412482ff22d912be6708c4f1ade0bfcb5e40c389de110433f816109a65434313854127364f1406184db001e383c2578d531a722f8c6278ad712c2049c20190fc895f110431386a70b3e32fc26984411bb213bc2c78419233613bc20c8249171231145438127261a40b43bf81770e4212bc12c832a801f003c467458f97de316c5718fdb1ab505862a081608b0b35348ec44af9df618fc77e4161888253cc19f8dd902c227940b38a3882c311046ec835509de543433f862720a212bc0b08584895f12bc5c445418882189c27788f50a8207dc5f18bef0b5e10645c48dd9214e059a2a0c04309de110431388f50a8228b451c950d0b5e106451c89e51bb209242b445418882189c47a8441008613bca8685410b0b311462d8c4f024616bc03a84190b0a18fc80895dd1db5161677e95dd206115a6008863f2339150627784412a1a19fc31390511bb205846a983551ade16bc03a81230c7e09247fc95dd1d79058618b813d0a82048c42086d502c115066ad8249083241ba29fc5a9124514d602194f28a67372c161452da41a119a27ac9372b22302a277c4f509dd1406119862d0faa1c6426644f5977e342c988904689df110424b8d2289bb0e641ae44d185fa59f2266d36b27ce302a263cb1914b25bb40938b58898b1694b5d44af82ce2fba253cd391876286c49b8d32892f125c6168d21177e0c5c17f892928d634246428b470e964c446dd85bf19fd125e3138cc1092e23d42538d20892f330424b80c8894f33040218a11094e18fc6168bbf1a16048c2d282491bb212ae0998ff8894f30b42428d20892f010c6858bbf1252135c19e8925190a4c44264447785f20bfc59b444188823492237cbf30b5a11ba220c4411b1216c45f9846f9abe409c57344518b5e07fa220c4510882010c3438bf30c7e361c62f8d0902ce1d4c5b7444197e61104237420b84163b4a237ca3d19da11bc0f58ae688df28f467696370e820c0c6af44518882317c51e8d8704925f642b444419b0e16a42208d830d0a134c0218c5f19da092417f9583234e45cc008830b278a5db445197630c6e4a2495c94e31c1e1116ade8450888311042378d870b522dbc17c85c10bce1f043af854b1ae6106492a843707fa01b413d844520c21a32237c4410a96361c2d48d73083209ec22284a5185632b45738d5f2f2a2fcc1fe83190526161a222d2410c7e47f2220cd730a96361c2d484193006490c2c084a508c611bc236844525710c0e0918302882f17040f89232852b3dec78b829522810fbe1f7825d04d2469a1f7d6a723c90dae1ce83072aee59bc2dc4255834a1be412a418d8c4e0d3c1a085ea827f0dac313834f04aa02ec1a28417083a12dc313834f0d0604fc58f8b730b4a09241038f73088256b41fe871d0b0e)))) (q (q (ReplayFast.packedGroup 6 0x95630880df0c621f543bb82b504aa0ff41af92c517c6451c56b434787fa0952173c1272de10b9601b8466856b180cb29866f29f90a9e3258517054e41e4ad542958e4e424a06fc62701be0d3c2d285ef09aa16ccbec91a684ab189cb0a42098c0a370c33894e284031d2c04240df8c4e0d3c302825501be318c6848b7304020a5404280b48403189c631820104110a563138d77096635242df864d2552407490440df84aa189c1a780df052a0ad420e961109663eac22d42b5852a037c12a86270c0a02141ec8f010b7e1be484782a18b7e0b9214ac0df04aa189c302864d0bf20a540428ca707da2a8214ac627069e1074acc845a81bf0954313834f01be192c15a8295083a4884093845a852b3cdc31395770e96111c85840df84aa189c1a78f012aee5e8411980df1e6e1d2c22382a081bf107406f83171c4a116a06fcb1f0b4a170406f425581fe189c1a78c4b1a122d7c4aa958302ce0d0426e8c9f2f4208cc95485bf1a6e07d4150420995d61d4c6c0418d831a0e641d4420183ea0632090d31505cd03ee25786dc80773dec14a8f631ef900de34180370c4e00ec2db8ded236e55841cc83bd068e111201dc0fb006e080c1e7403781f61294001834f0b66160c2c08855263200dc101800309bd00de01b803a81f7080410496950b6e55dc02e868301f64ad41e386770cf65234a4785b30b1503ee2ac952d236e16ca001c62b000602ec9cf80fb04020824b4a84fb0b6d03ee00180bb0c5616cc9cf825501f6547c1b240fb8d06000c05d862b0b665c9c9cf837702420f6c18380fb07e2160205dd7270b5a18ac0908003256a144c05d857f08da135492742bb9bde01f482f428dab525ba213bd7b9030d0956368800280f3451c603400384aa01e4ae783990006048434185331b71095612a97268283186430a95f72aae409c545407980060484341972700f257840a095bd254e0a34882425580060484043d4bd2baa3614adc4079ae4e01e434181210a2653a203cc0030d060e6424594e512ba3a6c1b981210c5614e49b2867d01a638ac96082090c0e0c843e28e1b02a63994b3a834480071a0c302972700060dcc1cc8e2b00f2347400d82548007000c0908277003e021c882427780065c9c0909317274a02a2043c0032e4e04843419543044e55bc1cd839680f34e94bd84003800618ac341926f010e080410482070796054405d840b026601e41f39775012216ac2d98276817718acb0a40878c56585400186832e4e102c28893a50b7a16e4231866f0aed000e24681210c561a0cb9393172bc2553c88280030cb211a4b0a4003ae4e52f4043815302421234aa785b92d2a4c5c88285ad0ce206a4315865701760aec9df8003030e0d1426c4003a69203bc078847d0afe000a26cc3d501ee03a423e857f241d02eeb93808702421234aa785b910aa18ac10186b9217a0f2c26c408782425c9c246954f0b72215431593bd0176021c10183cb2a7e136626c896a810f048424697272a9e16e49de80bd0b5a19bc33894bd035255dc31583d5010e0d140b8816d2e4e215431593bd0b665a4a05dc6710c561a0c05d83db04060d12246c6050c5638acb4685b32e95122e33c849f0ced0e5ea47867a86cf1a0c1cc836708ce14b4464436b913a0c1c29c88e6857718ac26a412180ba18ac26a970302410a961248b82824316b470f858304660484152842107ad0a961b697488243160c090868306ee07d4859848d05760a941b5839704060f6a1b5c36d2aee330c1b2c58106465c141a8d52d0b6d0aee2c18855234e07d41a8836b06ee479415d86c706c90d461bb868306a219e4abb853b0a7a227495f83da84ef18ac708412180ba18ac26c81330c5604841a2901482435c9c119870f0e2609dc2468f130c2a1684a8781212b521b92090c48b14d604845e442778c9e1934a6c848d04ed1c4e78997ff0c2a1684317862b068a37e2387d7270d06143c97594e92c451a868d9936b18091636724902e814f425c22880a71265162e98b8582806f00dc2c6858b2331072e0e586a08df70e545fe46e78192148469841fbaf6a1c640d6878d0eee1b9c30587a703f629ec603902716f907ee9b58b8514c607ec5c445ef84922e3a0fdc1fb06bd106e9b596d28513106c5c041e9866a2c1c2e086fb0c92192c32685ef17fa2fbc5d086310faa1f6c3ee87770d321e945ee828907fa161c2d683c90466140c5e88bb3234a0dcc1cc81e88df7182c36087d723a91a7625b86168b870a14a9685bc88a32b6c1e28d3d1aaa2f9c09380c90b7e100c22443c597ce0f14671845115b6355409385c3228e0d3c33f86851af635d40f892f71f6635bcbf78ca48b872b6c6aa81270b86143c6b786d918a5170e2288adb1aaa049ca848ca52c2e1b3c68b8d6e8a630e1418b87490e421a741d992c7236511465b2853114622f9c06480750e9a1142298c3c519c62d9429882fd0df6134c629830b17ce08dc6338d7b2a1a38a42e180c88a632d9456d8c53078a338c6ba81f10e0e2f9a1e2c7130e1e35ec3a78be70c1e19241e28b650a62528a1e2cd550e261c3c6bd874f17ce19241bb83c51a7a5bdc56d43c597ce1c4c34392eb078a35bc56d82cf19490f163898c5317ce1a1c1e28d5515b635bc3a9c1270db11d3e5f3874d862e314a389cbe7069e35548a38ada8e1f010c5f380c90e1e) (q (ReplayFast.packedGroup 6 0xeaa06fcac103de07ec06f8cc5069255ac9b887410e3208a20fdc1ef04aa34a402e81fa84ab07bc1a480df198a183c49a805b082e2d3412a81f51a0a3cdc22341f58c1e07d212ac1ef03f7348c1678d1083df322c0fd81ef0b0e0ff41e18d1083f7016c0f782332f7a34420f7c1fb0b822d3206fcbc51582037c5a68d11024e17040f740df926a037c694825519161374560939f0d75095606f8d29178a2b04307805b1a225e4496b9527273e341206fcbc50c1e24d402d82551a62137464580df1a0a07d62df968f0195037e49a82551a62137464586830a962f1456081f51a46037c3598d1084ab196c5608bc50c1e0324373861d012e322c0fd97e30d3d08a6bc88d1083f724d42df874b1a0907be02d9657186507ae81c90b9205507a6064893714fd058e09181552fb60ebc33f80bb03d604cc18186d502c601b40f485652a1215b20f4cfd90c7e3a1a0d7c62326e24bf497341458b065d2c2da8228826307a40988bdd035e2f5c20c80ff0d0e189cab483ef0b3e0cf46f891fd03de129457f952917b20a5c5c24131826205120d7c14502622eea0a2c33d035e2b4456580ff0d0e189cab483ef0b3e0cf420c8df1296e07bc0a241e98c4e0cf44ae86870c9a016c64b95692dea3272098c33d026206be6878dd902ce30a2098c6270d0e0fbc2cf833d12ba03fc30794b703de605c0988145083237640b38c42828b1a1c31395692aee0cf48fe93e3001e470c6ec85d902ce481458a85d106c2427a098c451193a2d7469a95292fbe356a03cc62b0262000c0d783412e4e560c008823300f2035c0fd81450b5a07a206bc62b0682004406b86f680f35c44875807914f507eeb93823303f6051618c814483f719343618003026206bcac1862b068200440309727046655dcaab85ad0c665c3c3ea87dd0fbe1e943a494351706111c0fd41af835e0a2c2dc85d3000655dc05d831f0dd218aca6f84212e4e08cc98f834104aa16b46fe83d6835f000c05d957705be16f4b81858306da1604827823307fa17a43f08f870c1236b425886310faa1ddc0d784bf07520aba16fc2850569095611980030c5604c405d859f0afe0d04a5e863300221f540f4871904aa0c941e4831505f507a6aab81e90dee140c1248af4856b18acb9385b30dd50a9619a9445016905062e8943882630504098868100ba000c05d865b2dd613bc2d5862d0faa1c6415282b5224a2c0c8138a58856b3074bf88bae854b017432d84ef0b5604c4340800301761bfc8928b58828304c430582a502820ad4afb94c68283192c2d681410c5a18bc3ea85c10e325cd2152d7270b560504001813104660a9415786fe854b08cc2d581410c5a1f5438c8003026201741a391b305bd0a367318dd7049a26820d7c329260612fa098c0bb2f7216b414681312aae298c31681af0fa90a362d680032b0618ac1a080112e4e08cc05d97b90c3218b43ea93e7035e092453a41af80061a0431583412e4e08e4abb805d051a0a94288874b286e16cc7e58f8b203206bc870428d8c56182c3d385b31bf904c6b938233026207f6abb936b06560c94b7483150401035e37f85ad27ce29f461081270c2a3e3205dc6271e0202ec02e81fd077a035c001828d04120f1c001805d01560a9612883410b7e00441528bd0878f5e143f287a726ae1f549338b87175a2e6cbbd9670851b035c00180bb00ba07f41de86112e4e5df411983c70b4218bc325828d175d0f1e22897e717dd035e1de862703fa2f4c5f4834f01ae2f14aa994be877b07f406b80bb077a01743138bf117d22e3c1e395cf14ee2e8c0ac831d03f21de485292c4878f0d3cac185ef03b10ef630894d50eee189c05d80d700ba0e5ebd082330b66532c8484347868e2ecc5d78af90b42192cafc434784660a34325959f0b822c1c57a82490fe10a365f78507160507f605d805d01ae07f4001828d0c220b7c8758f4d0c6208cc09387d50b0e58e43bb8f9a85bf18c482387db024e1a645258a7d1516168416f428d868e55dc0fe80d70c221d2cb9385ad04664f9c1469046868f07f430886052e4e08cc12a80850b5a3e349f3828c84ab43acbcd94d883fb189c05d805d276e035c2d985810b060ff4119907703f906362b88f050aed035e313818d01ae0d3c5ef8c4b1a122d7a06bc18d00061bfc30883a90c5a1f543ed870d0d32035c12a42b580b64f3c5a142af8c5a1f543ed870d0d32095612a84fd15fd09569f385890b822c520c6c0bb00ba189c308818d00061bfc1049727068208cc2d68255280a0abc2d9910c84ab18b43ea871904aa192c266978484ab18b431787d50e3216fc3508bc8831b02ec02e8627276e35745ef8c4b15a6063464f86170e2e0f748d940bb81be09541a386110c621f5438c80bb2e4e08cc8d9963b29b102ee06f80bb04aa184437f80ff056a0e5a1d4c5a10b56343a1cbc6310fba1e94b0f855303e22b2c28b8acc868f037c05d82550c2218c437f80ff17ae2f742d0834717920ad45ec85170e522eea1a3c7db0d321d4212ac6110c4e037c05d86310fb61a643ea82551e0218141a383970b7e1e9c32685ad2f120be436280850dc10e5eb9382330c2218c43e987230fb61a643ea870d17a22e0c5d485a109fa2bf41048fbd172d0d1e06f86110c621f543bb8397068e12fa1cbd727046641b43ea43658e321ddc25f901d2365) (ReplayFast.packedGroup 6 0x2ec4ae405b80b604c4160cbf115ca0abc62e8d5d244235c2157c1271ab904c609880030882184c32482c111522e24157874b29c22e743ea831d07161cb4935869306990b0600184410c26192416082af8b5a0aba160c13106ee000c22085ad0c2655dc3a5850126ea1f5439687190b0e1d2c446827305824114bf642c1950e409c62242afae4e08cc31785bf179a4f9c61d41318006110430986490b5a04c4afc84c6826357e45814087a28e311202dc05b0086009404384d30a8204c43248c4f1aa628b4b6185c10b7e2d8c1828d3880b7010c012808709a61504098860f0c920abc5668c4514460c5cad787170e421c8cb8e805b1a66573c64c42af810e150401285e30966010c26981310c921a1c253939f0a2253a427a89a719fa26ea098c64914e207dc5ec8be30fc6178c2e08bcd273e2c0a043c0250d0e0f3c19e8289026229c44548bd917c62fbc20c98072c1a168ca679795088214545e683fd00ce09ec3138925236e161cbdc88e71f96080c04380a51c6504c615783cf051204c419e82c12372601c38f8ae312c2316a160d58306a90abe1e7833d0d0e110431382af02420d52157c4410b1e1a1c3138121079e0cf4313895d051204c40b38a8709f2302a098cd531ab604c4c03844085130cd45708c5901fe3f6c6b64255992251ac6a142438b3a166c32e942284532ae40fe42118c925c3a0f4d1b30e425c72004d7b9001105a6078934e81b75e74a588e3881934fc4008409181e6084202dc61d07164ba201cc7410c7500960128c31004a2f0c0648d0f1fb62afa012c025012200e406d81fd191a07a45e3805b1a0e54a40b4405b978e016c0fa41e9804a00e404881fd191a331c17f946b186905a656184ef059e344a012c091004a00e41144025807255dc0488377077602440f485bf004a2ee4160939f0669009606d8091213e07a42df8243004a05a49cf8ab519fe31fc1678cfa82d305a405a8abd059e03fa121c09101b607a42df82432a522ad41578c7e848700e41218c85055e2aea121c5c70c36146c48d88350fee1ddc3c68243190216ec549424385220a220f4c1e904860954160cb9514d20abe04b80c884ab00e40fe80908487183c0f497f3019107a60f48039012208a60fe80391c0608fc01c828883fb55dc1ba83ba83d300e404881e901fe0cd41bb957700b60eec55e9053016907a606d80910b4a010c01c939f09a633d42f8813321360bec14441699a02143c68f409181b602441d7816905fa07a418585a5056637746f4863f1bc907a6048816905fa00e402d85a501262f1a0b4c09100722d3c0b488b2812360140488afb00720acc5e3409183d2169434881fd01222d0c19980c883fb036c01c8b4f0086134c0649807169107a65d38b2f0072331c30782b2807308a406d805b300a00e40f48c151622170485a87a706f61efc6f685c5098907a6114803901b63764240830b0b4a09248ba80110c7e45ca03bc5c128d900e606d8dd9045219fc313865b00b600e403b8249002218fc0f48ba711fa0ca455283172c4e16fc65d8f3b1e6e31b422386b309dd07a6c0281e905fe51ac2d28b9504aa063c3808f2c83d3036c17f946b0c4e06bc1bd909d2f7207f40f4855f152507f62af8c8083d309240938ff480ef601406d867f0c4e196c02d8b81182a30a453f82ff00ee30bc02e84ef0d66300ca848511184e16fc93c816386f6249a03bcc29170229fc09380db182a0bfc463867f0c4e016c12181f1184e3dfc79d8c02807308a406d8163012216946ec828f0c4e38a49649367030605ec0c080c903d20bfc0fe803904922e046148c2f14fe0abc09381f116ed00e606a8ebd1ff2440c8ba803900ee03a435196a11ef107f606d8229019207a417f85a51bb2160c11981fd06f637b4157824927c245d2157cb8118520b0453f41fd85fe16949b887410e861c64380925703fa2e020f4cba7182a0ca47ed8aa482c708a406d815529e619fc3138dd9067e16940b38b81182a30a43958c2f02c607a2114c0db00b6010c2d2822909a6032404885f10266376417d8b811852231cac8869b18061374588422981b616940218dd904522e041248011067a18fc2f884aa8453036c11480431572376495a85a5055e02442f8813305be0bee12481670c7e3fe216fc0db0cfe189c53f8c2918061adc35985bf092e143c61342af81b6376419e81310192059c53f84f9180508a6c02865b00b608a415782df1686294409386f90b7e2d0428784ef0db22c4216fc5a50d210abe06d86270b4a19fc02d8afb2d524f3c2e287270cee0dec1cc8b8121262e52114d80501b6189c2d2867f00b645c41148afb172a5aa49e785c50e4e19dc1bd9093170108a606d91710086135c06d85a500b604c40648229052f0be40494229964a13e452841fbae4652243ff40dfad761a4c9c140db81b6037c0fd822881b7037c06d82290c32182c03c85ad0c5a1f543e987df0fae1cb49348297055e14c45a742af81be036c1148079055e16b430c862d0fbe1d241d7818f1c064dc2157c3af046616b493093e70fbe3e442a2422980f20a2206dc0df045216b493081fb01b62e9cb7696770651036e3e992690faa1cb43eb80df0c16000c06d829795f62f1c12a8b952f561bc212ad57700b61d2ca938bb884530a240018c1483f7170402d95a281bf037c5e241ef8c1e))) (q (ReplayFast.packedGroup 6 0x19e010800b25220a3c31386850a9621549f6941d1c1e24042b986c72ad24d8403e933d05765ee40aa816d2f7e035405f80432636362ca2185b51e9648a40e2919f00c20b447ce9037007a026c73f86a903ce19b2005c02109a64d84010805d0c4e575434280670ab615ac2b18807286e5414aef95091f96134c09997db26620cfc743800b1cc63eea033d50d0c4e019c2ae88070156484c1ba856c8157019c34285650cb1019e010868500ce50dc1558511004a01741f880fa80cf134c099802100ba189caea8025051e605407d857f25924bec0f58f130b46013c0ad83b12756428ca598f98809f134cbed402180ba189c02782dd00ce02f407780f301ee03a405584d3051a14443ac81332ffa160c01080f8851b02ac269804f00ce03a407b80f301de0c1c06080bd05c2109c24a842528a600bc84084d300ba0694b7c863f05190b860558025009e019c26980e901ee03cc07780bd01f6587496197331456054c084c58301f3009407d863f20264544005824d07624992055c04f00ce03a407b80f301de02f4a8680a1804a24043428e0f00ba016c3258fb925865b3483381531e96061c82e89a1134644c44d24067809e0b7403380430621019e02780a10aaa019c32b958d05ba189c473939b01a5028616e92b50621013e313804f057202840558067244a013ca48862705720284055893909a646dc40382e111ce1d5c9a083a10b6a12a423d821b06c102ae02e85390c51028602794910d0a028436980ab009e524402e86270d0a54242c38323258614ba055c0a1009e128c82185348143013c07c80a101f2013c02e80ab0c7e0422055c0ab14560e0a084c2b90456096a07cc4d30d91028625180f90fda0cea027c3551c524a44021834d0cae0adc912804f02c202841708537068d02861aa8043252248941a68e29009e058431380a101cf5d340a940a1a44a0d3428886c706aa010c9488e29009e039c050807125221b1c3139683021200941e991be85c3034c17096ce809f144436386270ace03ac0278557100e46dca0c807086ab0d3428885551d621b1c02e86272ffa0d542c1434d869a134ca0f86270d0a542495a93670c7e0d621b0c4d3067e0d6678a838286ab18fc1c1434da44a01743138dc70a7214dc1aa8685069a0dd49b243558cce034c0758900869b010c78a8def2a990d1e0a591b683c346dc29b8ded03c2017431385b70b720b84a21835700ca221c8cb430595522eb41a3830506510d1e09383288667017402d4305804a242c18285bf0b82332c59a874b18e60b3c3678d1700b50c1622486f907fa100c3258ccb0792016a181c5811d9e160a17dd3ad152e048c53242df866a29dc5d185fb17d10b06bf7805a855f40a41af42898a1e016a13ec223072d095690182611db507ee1ac802482bf545c0124119894a47f2061c5a30049021e1c086f280b7057c1608087018609540fd860f0232192402d87a70f7e258c62d405b85fe016a12ac05b04aa07ec08c81ee84ab030c04341fb80b6057c0438bf117120bfc12a8bee80b7016c0af8ceb010e030c02d8c1d175e0c5c55581190c92589c1944119810e04640fd805b08ee170458c8b3716d609566b380c283f7057c2e08b6c8233057c043805b02321a04342844115ca33ac5f889770b7e35143a582af19564dbc1c081638e325e6208cc0870232101c0b1837500b6515c2df8c3b1a862f341dd88ad06f606ba0b1c05b0b7e333208cc15f010e016c08c8ceb18ea30746748291018504660af81191956057c5f88ae5055e4dbc38f8d710efa4c346ae41198b7e0bfc0fd811902c62e745c4946b17dd07ee12a8c3a82c7021c061816303f6359c605416398b6356c7ed83c482bf057c02d816315561bfc79e8c1c82c7057c03c84412dd6058c1c290f5228e2a1a0b1c6310c92182c3ea87d30fbe1e9c934874927ae47ca0afc07908825bac02d8baf17120e1434b40878512021c02d8163175e2aac63a827d088201e4675815f024e1324670427d8512058c02d808718ea2aac04b8ce082c70a2407182ff010e046654d8ae328d62a1a071c2ff11ad021e04382df01c60cd408c91b3293208cc0c78b688233016c67389710e3a1c6434c874126e20dec6788ded092e17142d795e5284e2da479d8d4081c70b7c043816300b6038c2208119175e057c093922119c104660b182df01c613bc043811904fa07c417d8719236608cc02d818f08ee235a13ec5a303e2016c45482ff1e564f642e08bcd1e762c0a08ccbef03e20bec38c89611ab5038e32d864902c60b7c02d830301c602c40fe8b3681c70c5c307861f0c92016c0f8838522364d4420b9503281207bca18886d20c61c6c08c87430e8a1cfc29182330e4e49a4a9090690b9a17640e580d504b2038c04a8b6b06ea0af415f827d06210c0e32d805b175e5544b9242fb8e821e7c1da837b070a1104ae1909c85bf058c02d8b89183a316431d87410e321ddc1e08c44810f058c16f8b89010e317216fc16305f6016c18182df19cd0c0e93087df0e92016c181863b175d0c0e02d914705be0ca217dc05b02c633ac5f88d8105fe3e0c6ae416380b62aac543816315ca0b7e30c94c70e860bfcb7d807908dd058e02d8aab150e29c40b1864930560b7c119818f14b1058e538805b1556110433f8ae31a1206bc0b18a5885bf29c42e780248263) (q (ReplayFast.packedGroup 6 0x1e34381879b0d3249a4391817304da3c2418082f5301e000206bc0ab0c92555c06b40c58c9202acaab80c501af035cb878bd081af19243f4970f1705031605b827901562e5c5d085a7209a1f6c34c965c815702ac03c973f016d02ae03c80b70c5655dcac180ab273e16b4b93874b068250a411980110fbe035cb88874926e20e04b4340ab80b601e419a80ab14ea29e453681d1209902ae19a80790c5602ac5fe8be1209a1f543bb827c8157016c05b80c501562e145cc87e917b904368d9936b07c102de03c80b702ee05842d694290fa649a43ed86990faa1e343869727044608cc02d80df02e62c0205bc17702c2056c1d785ad28521f6c34c879b0faa1c643869727044608cc02d972901be4f9c19285fd163a16b43dd8f090b8e39ec0e68527021a018c123838f0e7202dc18085e482ef058430986490b5a50a43ed86990faa1c34b93823302ee037c9f3970f162505de0b085ad037505862d694290fb61a643ea87190e1a5c9c11980df02c1056e2d694290fb61a643ea87190e1a5c9c11980df02b605865308b0b0656049c5b0415b8b5a50a43ea870d0fb61a64b93823301be1c6477485bf02b65df4529832b024e2d420adc5ad28521f5438687db0d325c9c11980df044618ac02d9727297a16b4a1487d324d216cc15a85811fe25d2c2dc811107fa520406682af2f762d745999723164d04ae17c82ff1675000629382430a520002090c2ff161d04262d38249272e413207dc60920aa11fc1fc837508fe0a147ea40f9ab5a2f72069ce6b0049031602d851b0496538a055d4e10fba1e943ea878d0eee5faa050c2b7080a0af203dcc9d276a35a202ec50500b5014e6378c9480a316bc012404f88060092026cc9f20ae2f7a01fc749036500ae30787e4803f0d4cbb3400b807e0134005801f00560144012404d803e134c005812a8043014c92d400b803e134c01f802125864ebcbcb8d930aba00ac005805d009e02fc0269601262e01ea026c0bf2f2e1034a2a804d00f7189cbfe8108809f008400c803f0a6e14e4069801f007e157401084d30056002c961805d1b261a142aa821b0c4e4ebcb0e82dd009e0e6c8b883d5302a18fc495945504b5013ebcb80250c4e0484027857f01f1008601080bf0056570400586270d0a49bc412948d07360de2027c13300b6192c0f581651e2626540fb8e710b4601dc4ce402180f6013c205800b00ba189c0108582809f007c01f8d9309a604cc2ae802b00ba189c2bf804f025a5ff407c407b803e00fc015802500164a4c9a48051a89603ea01fc01f09a60144b0097db236e17143138807005601743429319024201eca729213125604cca05803728aa4b0c2bb80f92faa4b241df803e80f70174342801f0c4e048402884d32c02002c9b3833f06160bba028c01f09a600ac01286270d0a04acab480fa805700ac00f84d3026500ae313801f0ab6201c2b5802509a600ac9e38051015601ec2d7815a80f7007c269800b0c4e156c40391b700f6124c2e2837b004a017402d864b03ee39c405088152abe2674a7288e7002a128c2d782f9046e1f4422291dd09ca47a2050c01f09a6002c313855b100e46dc03d8eb1018a02840f940c5803e156c8db85c5004a1c7434c85af2d7502ae00f84d3001601744ca80ab046603140fb8ecb20150316313800b0056007c2ad8807236e01ec269899500a202ac119805d00b64f4c9e3856b0c96056c28f85dd205e43bc57f40ab8056160a050c36726cd014601592c91d4e007a015c01f0ab646dc269800b0c7e552c015805080f7124c07b8dcf2b010146012891328c647041fd981a8057189c00f855b0c7e46dc249880709a6002c02e807b24fa01442bf802b081a128ca028dcf0b7a0d5c1bc402b803e18fc2ad91b7003a00aa028c07b236e00c42bf802ba8c64fbc1c1401f8c4e1a1402192911c5202ac050802f07e6007c96681e10056155c20f837f00e100ae0f080ab003e14d496680a1005e38040a9841f030d007e0558535014200ac948801f040a05f402181610c4e24ac0288685068e14dc26d80d3073e05dc6f6401f814200bc018950d003e4a4402180ab02c2054c02e81a50c4e4d7c18a8e290b3e002c3428e0f083e572c038806d292a031401288010a7e077c0e98a4f0b2629720e9c1ff05f248ec53a40a1aa1a02ac948804300161a140e9816103c2383c20695cb009a02820f0c1e10016010c29a929110be0c2c028817d2a99074e0f080ab00164b3442f80430616074a0f0c04303c10756b8d937083a70144aa641c58c1e1f0a0bbc85f2a9902ae028858680ab05dcaee40519c524a440058627297a4c5c2bf80512a1a026c9f68e1b2faa2402028c051001638a40128043061615fc98b94bd00ba189ca0e927b2f4e015494194050ade201c4ab81a5277e4c847a38ebf05f2019ec118a4a80ab38a4a0e800b00860c2c012857f262e49ecbd394bd2b16017431386571b8e14e494e815300ce4a8402a4067830e41740ea405180160174313805100433614a4d400b80ce002c8db855700421a1432c82a90b71002e033802100ba189c34284930016155c33986592a120aa42de9577291a128c222400b801602ac34285750a22019c9488627100e51d402189570e0902ae033849303a6158407a8eb11125019ea86800b00ce026c010800b0afe38a204dcfb90049) (ReplayFast.packedGroup 6 0xa5432582fd00b6022c0488de31016368202dc289083e016a14ac0a901ae031419a81f102b248ca101c0c50152035c0ac864d2afa19443a086ef0c9a0d2419a81f102b2100c16383b705fa4e441a59412815303140ac8223015209b415882c7052a09f4abe8741083a1934bd193570666064c101441d8c760cd214ac2b1058e088c136864d02b20a54a93957d0e4e1e7c05480bb0892107412d44498666598419a441d869e02a4341822304da139c33c42df8ba210742db429581521a0c158822304da03140c982df01760d3c42883670152096c111826d006e02ec1bb868306d60f6c1bd8951052a1cba16fc22304da19340ac87e525ba0b7a158c22304da193405480c502b21f9496e82b10d064ad4144824b0176064ca9e85150cf2096c1bd831c8563088c136815905620314abe8741066a18ec13e42b18152088c136864d018a0564199939f032609f41588650886b1a0c95a8289263602ec0d3839d0cf1009621a8024886f10dc012443988720092209c413004910462088024882b1054012440f881e00921ffc3ff004910be217802480df01bc012407380e60092218c431004901d603a8024885b10b4012443388660092200c4010049106620c8024888f1384289444589c21522220c4e10979069e27081a6835313840d4405b8a12016a210c50b00b5107e225805a883b113402d419f833e016a20dc44f00b506760ce805a881b14f402d440b89e6016a202c4f100b506860d0805a87f312e402d43e58976016a1ebc50d00b50806abb8200878b188c973438daaee1cea041c28f07ad017e02f808286ff04cc7ab432faaee0cba1aed5770e950c76326943284f30c8c12596630049088e78080a904460b1c1b3827900b6137412d834f1c7a1c040c7823306fe0e32111c3670e9507e63f18322815305dc0fc822302b20a1413c847f0d6202a402d904f04b6167c30f92cf0a4a0c8a111c22304da05dc0ac8f0106ba1434aef831c86bb05dc7808159066a5fd419142239e02016c0bb864902b21f2c3c982230b8a16dc21d90c506450c7622a827c8447016c0ac8f012fee0c8a0fcc0c502ee0d9c3a5826d03f20d7419a41f986ce1d2c13680c502ee4e7c111827d080a016a0acc367078a16fc163874b02b205dc111840a82b30d9c06285bf058e0f143a58f37088e016c12584b502b207e427682df087614aca0241f9818a16fc16383c506ce1d2c79b844702b207e413e826d0f2a0ac639a8203ace2096a0fcc5bf058e0f141b3874b04da3cdc062939f066a0fe40bb84470d06016c12580bb04b607e433a86770a2a34520fcc367018a16fc16383c50e963cdc9cf833507f205dc223805b0496056413683772f02023c12d831d03f21c9c34180bb1f965ee4101885f069e5e8484983e506f638d415883da8817016c13685bf078a0b1c1fc8335018a4e7c13e84058702437419143f9878a0d9c3a583f904d9100e14783c504da193478087cb08061df402d83230496345c9624403851e0f1419a882706450fee780953287f303141aec0970645087610e835c81231bf4062808b04fa07c405680912d6a3d621f9c60f011636921f8c6490fc50fbe09382f4810f021c0ad406b80d60cd21b7c36f00490fb618c831703590f9e396871926d63874a22400180024aba026c00100990b7e00082de87cb00042f7404980020122045c001011504fe000813e87c700042f543e18002116a179c00105e5023e000808e82b300040ac43d9800215f21ebc00107c90996000826487a700041f143c980023dca1a7c001069d0f1e0008456878b0004c0643c180024db21dec0012c210ed60008fc687570004b2f43a98002491a13fc00104fd0e7e0008a48872f0004ba7438f80024f221bfc0012e150db6000929886cf000445b4361800222c21acc00110d50d56000887086a700046ab434d800231521a3c001194d0cee0008d76864700045f44307800231ea17ac0011a6d0b860008c3e85a300045aa42c780022f4a15dc0011a7d0ade0008cd0856b00046a442af80022b1a154c00115d50a360008a5e84fb00045da426d80022e8a12dc001171d092e0008bde84870004611421b8002312a108c00116bd08160008b7283e7000459e41eb80022dea0f3c00118c507860008cf883bf00046a841d9800232e20e9c0011af907460008d6a839b000464941bb80022caa0d6c001182106960008c9e82ef00045ff417380022c7a0b0c0011561056e0008aa08213000457940e180022d9a06bc001161103160008a76816f000456e40ab80022a3203dc00115a500e64b08719007101e617f8c24800302dc03c81fd00f65c9c11980012aca02ac2d694290faa1c649b5841b04222a52055c0792aca02dc0fe807b000201e4b9382330c1618c424487d50e324dac20d832b0c92049ca938c8e80f718ac2d980250b62000405b85810b060ff4119807901564e7c0fe82232852016c3ea87df055e1c643a4832926d65d0403d97311e1102ae03c8583046600942d88001016e18aca1487d50e321ddc9b581fd04fa088c65081ad1cbe016a001c0e1058d000600080ab2e4e2154aab80c50006193403c970f17a9031605b807903f9000e3158ba52e22000c0ec400181565c9c42a82332aae02dc315865b018a016c06b81fd2e222e5c5d08b7d0022169c8268109068a1f543ed87d302aa))))) (q (q (q (ReplayFast.packedGroup 6 0x83c0d242718476028478083d70c96194439080bb2f72194c138867906f642d41468211052b25840b94271815e0f5c32586570a2a4a0c011843b0b7a16dc13985c509a20b441468211078240cc1e1423b87ae192c78080a1015209f402d838f01ae022c28a82fd10b2594401141b39e020f5c05081b3018a09f402d838f1ff506ce1eb864b0142195c11d816100f606cc95487490e6a09c414688fb015509c69548233226e02aa11dc3d70c963c0405087e5071e185a050c3bd047605640508285043e09c41eb85bf055e0a2e16782f484e305643278265043a5e4438c87410b7e18ec15a426583ea0aba050c3bd0cae02841de8265043e16cc2e14265877a08cc05d85bd0876056411d86570ca60d24132840b0cf2510c9c6901a84cb4dac38c87410e2e4b7405d82650a2a5a2c33c4265a8e613ac0c9807a847716fc15b421f8b7e073210ec1f505e9081e02885e6838307041824203a62e581a0fcc3f9083610820e0c3e30645069e17f82b6834312cc261418d869e16cc061818c832b609cbd0418da73e0084344818d066602ec0d081c10cf2539433a839d034e065424c904f232107060c681a1256a00842ab9038834302ecbdc418da73e0ddc0108689256616040fe82ed07ae063479c85b5019e127c0d396cd032b40d482084e51f8906369cf835083133c04054416587da0c9a04cc0ab2ff206b204ace4b085e4042041c177024e0422022d40f1d3d00860b281b71e02020c0228021273e0fbc054402182ca06dc1e48099032a05940db80450106026409382f500420f241038095036208dc0288f01031a06242ad912d21e215fc949418d83a219242d4418981761444344818d260e19e42508dce813305940db819f07920be42e0805107f501160418165036e16fc0c483c9013206841258323009e01120d0c099032b36fc179418982ca06dc0418f010152049c1a983770b7e01441038689023a192c2118e3d2a661c9496b82eb07b60bcc1bd83170c4a58fc8d9411d8d12045e1eb92b2810705940db807b016e12cc08b83330212192408e8083055d04760b281b7018a4e7cae781a0822f05940db80c500f604a408e835900a2045c157939f0792170417c82372b9e056cba882710e3a1c7c03987030e221df413582a3053a0d7c10f809d08021a2c35441178c9601ec05b84b3010716fc0279208804305940db80511e02081c0aa81170d12020c1aa807b018a04a40c482f3062e0704101851107ae0abc2df804f03f2056c10e826500420f841a7402181760f5c28886890a9600841df848b06d5008614780bb07b600841bd8233047646cc3e8925b0e3a065488387711cfe1182132c0c500f60abc027815b0b7e0bac17c83db051a0dec010823323661c7438b877126ae11844ed9444804302ec2c38021292108762df864b0212187c1c597e9217e561ca99831d0e4e0b242e583012aba0cda0fcc165036e020c03d82030a220abc02785bf00a207e4a7182850b8a16f42ef843b0f7e1db422c41f984060f5c3258165036e020c0fc4203838253120fcc0c505e602c41e441c182ca06dc04180c506e60ddc0d0c15b12ce0f220c4c2070d1242dc0c486570b9215ea0c4c68907be01f603e8600810705941038117031205940db85b302ca06dc1798f012462020c9cf95df01520f5c09391b32e3e0bd2041c165246206840db8051040e0f24a5e82f90382020c8da8fa083831a24288940b1c1e15d41e883730722252c7c241a182ca0144103811721e606ac0d890c91ece37bc0d041b789a6010a0b2c165038226541d480430aca11cc09c9171079a0f2c0db41c18752010c2b2909e82cb0ea400589ad0c92010c08b868903820dcc11a81f9132a0b0c0a88da3025a02c40b281f683f30ea40e08235001626b440a821d1e2507061d48235001626b40dc82911e2506e617d8014836f0be4763807503ee259c00a41b5849608dc10841a1a46e57a20abd121225a10c4748413da11a055c8894125ae024284256411b89225212063c41f051246f4210805d005a252a047c05b04fa046c0478125027a0c8c0bb8159018d04f6250930706ce20f41a78fb7064604f420c9118818f187485f80c71c5904960548124811f046c02d827d0d12067c05480c502b206842888577040e023c0fc824a827b081c04786890cf6096c1a78323281a552c09e84192129068604582c701ae0314125804f0d120684103857707ae0d7c3bd877f0ee21bbc22f81b509ca3d74ae5911e834309941d481332b963a3c7e7411b8152046c092c2c7033e035c06295d1058e013c125411b8152016c13e811b033e03140ac87e524d2096c0bb81590c3e19840638e092b9e09b208dc25b0666079434480d7018a05641b383610342092c05d839907360e7433a826d032613a44a881c10e621ccc38886ed0f26530c24181b9058e022c21e829b036e09ccab78125023659bc14f821701aa0bc435741b98a224c2202dc0a901ae016c0cf90b500b60dec0d08177070a096a0d0c0bb100d067e324864b066605da063c5c5083e16da051c741272a035a02dc335018a0a5405481f1040609b40dc805b082e035a02dc3af01ae0d9c324864b02ee0a2402d841f0342067c02e82fd07f216f42db82e3051659bc0638033014611e20dcc0c5066a07c405480d7058e06e4a094295866a0ebc05480d70322) (q (ReplayFast.packedGroup 6 0x564045801f0b7e0bd415a82af0576047416781cd010a063c18a8292811f0d74a05808e8117007c2e083bd040a14440108e650b8206ec0ac8211051a0384259959b2f21007e2e0864f003e0a3410881590782070425984c10efe1c8414a401f82b255dc04881fd01be007c052808a827f02d4057c0af059e0a2206fc1fd0b7e077c17a821f055e0adcbc887190e82069c9c940a5aaee07f4052801f0a22037c0ad816104fe042418c8143027e16dc2de85c504e6199429280b6828708cc4c7413f8702161ca9783e7057e1d0437140fbb02608e4141821c81bf07f4abb80af03b203ec2de86b10876049c0a1901d01bd03eeabb80af024e12d407d843b028608cc2c383fd098604fc3ba414386561c5c09fd2dd218a0d1a07dd577015e16dc2e280df07fa4b642c340df824e12d426187750efe49a43908327068e17cca4e40c788124b64b0340a58a223cdc20f97730b6e16f414180ad014a3c6c1fc8032814b14441f2819d00ba4a7c0528016815f3cdcbc882cf0e2e107c9ab85bd04e60a0ca6e8191015b07e421083e50065007e0fe81d1065201ec0d2839706320bfc9b8801f0e82064c396841f2f4a5cea048c00906ba0244199851128360e3c13f80ad034a185c38b8442815b0ccc093882b0efe1c841ee832a812300241ae9577011f03fc045c33b00020aa404580b509661c7c167877d09860ff403283e507f20652045c00103b50196144841f0b0e031c23d82ab0b7900ae00485110d0253a2004c02b012201ec004828b015a1934045808f1e021f949ab86c125ae02ec032868306c60c6c28a867906f6165a048c009051602b4326808b011e3c043d380bb00ca12cc90494cd2cd1023e17a822f2b55022e056864d064607d415d40258832030c012406580ca0a2c056864d1e0219443a482b7015a50d41704065815a075c015c0ad0c9a02441634009801202b419a828b0002415a004c00903120024045806504fe02b4199864d05160e3c30b802a80cb1a040328658811700240c68009006e02b41a785a5069e0cec310818906321a0c1bb81e72b060f640b3834501160f6c175808f0e3a1c5c381872304de0ce4036813b09aa02ec13b408f80024dba045c37706920dec1df90930e4a1c64396936b2f3e0a92004c08f001202bc056802126de1c5c38f86ed069e0ccc05680df07c2022c30b84b701c1037e157869d0575022e010833302860f82004c3350042022c004408f815a0a2c04780d704fa0bf4185834104b637748a5408f811e02be1028237015a0a2c954408f815a259c056864d051607cc168808f255208cc2c1859f0389002605d80af001101162fc8045064902b607d81ad015a0f1c16882c7027e17e4a51871d0e221a6416180de827f02b416382d101620b82056c2d504460a2c05681e90bea17e409f834f0b8a16942f087bf0f821c643d68327243e0bca0f4c2c9053607a2164c60f046e38fc055d64b015507a630781e902e50a6e0658237062e0a34b138210815b0b5417293cd04460a2c14d9563015a022c6d383f305910a6e16a802105350b56111830b0682377c1458ddd05931eac34c82068543094c1c1429b85ca02b404580bb0011088e17582e5075504fe1b98399027e003207dc2a10c960a6c111860f0516194439080fa858716941a7429b851609b415080bb053a0a6a150c2c3035b0734ac181ad04da183c05d829d05425ee41a782491b550b0eabb82c8851755dc1de828b0586087c164c47f2ace106c0ca42c38b7e0bd40ac82c3055d0a2e0ac85bf055e0b24145821e85930ef436882e10682560c0b3834e84cb0804132847e85870c643269627024e13242df82ba856b16fc15a42bd85124ad2158d48509164bc214fd20f08623b7213cc095201d020e0e9808303a109c614484788107020c986426588361f8211dc289083e11d2117c2f5024e0aba10ec2bd08d616f20e7c1cf132108267299039086240aa0d9c34105a90666016831f2582089c8748990819708dc0b940a1a4521cf4596408f869e17142dc827308a60ef41998f4f07c1008e06b834908061a0401185151e0202ec33c837b011d008e06b834908060ccc1c780bb1e020d240cc8023087646f4117802d0881008e1998159004502460ac8f010d821de413c4065814201940b082b704fa183c0d986510196024439081f301f65a3c18341b38c9a09c2048c7ab01961dc4119845d2ca21af2032c1b300ca0b1c19a8189015e035c045809105fa367c6d0836880cb06cc03281e70156019410480a103e202ec0b9865305fa4e5411d87470a2a5622032c0a10366082410e86530176019433a86790b8a0dec13282fd040a3fb410842658fde2284a1f4065817606cc223840d080a102c30485bd045e0c84032822b02a60c2c1d5834120f908763078653055e0a3415082fd0bee02ec03d823b043a0d943cf423b8cea19e42e2837b19690876b3082a884130284104864d06320994b13821c841306ccabb84470412559c0c7847f0836609a104c1b302b6069405a8f65068d03ee10480fa83670f5c0d98271071e08ea138c0bb2f7205841cf82b7060e09c405797cf03e509c6a71885f048614741a7423b847606cc05d83d7014209c43258f010ca21c8414d80fb053b056c09381a481f703ecb42818e85373c0432586c10ef2194439092ed06560c5411980fb0b0e) (ReplayFast.packedGroup 6 0x2f5c5ee8aff083202ac5f09807066a06dc0108511022a07dc09990a900ea393a055c00117ae2f7420c80430016543426b833d1be202aa051c0010086028c00584d7067a02b4583848515e902b630680ab8002010c00584d7067a4b242cf8335015614542e082f92a0102ae00092c90b3e04c431386870cea17142e095870c9a2df41fb8ba081470004028860d014602ac19e81b7066a02b420c98071616080c2e082f9085237cca9940ad8c1a2ff458385c12fe902ae05181f700ea02ac53a8bfd160e17041f840ab8002010c26b8511004204cc20c81152152393a051c60d17d611441598b00813b561c7f4934a8133000419e83ce8123014472c408fa9ee1292042c085010e48f2042c085011b10cc2168ef8810f490c2178f06810b3bcc130826704d2464c8ac9377239d020e14f91fc80f7094c12880cd27c901767db91ee809b125402e4049a43a488c2178eec808b237c0084033802209547719359053d00ae72882b127ee5212011cedf23f210bc8ff401f883247f2004c36f0afe026a000c033000200240bb86491e02007c3d387bf01ae0be41034009806600041258f010092007c0048683004609b41b98323018a00ac19a82a7010900ce0c480018092007c30780010066011414e81bb00f6013496b800922020af203dc001008a0a740b240458092011403d80330c1e007c3c8809080f701241b980330c92192c03d81eb010e002203dc049008b1b440fe403380020124147803300f606940da837305f2020c324864b008a074417a80878d0602161448658810700cc058821a806700cc042834c8067020c01981e7010b34241a74033810a00240248683051e183c00f803329d20d3c14482a707c100ce1478001053a00ca042c4b3051e007c0478fab0119020e0248083010a1a243258116810b012404186890042183c00f86510e42059420392ed062a0212041c08300920084000801f00560ccc0d283470c9656aa041c08300921a24000808703a20764056864b07ae53a2043c6490092008400f902f2cae032a041c01f0212192404640018c1e007c3268319010619443908327009200840004083810e183c00f864d0f961df418c808301320a64b1380b6813301ec04b8352810f1934307801f010e14549a5409184220f2498680e0810f0124326860f003e1e9c39287e526ae02ec04386510e420c641a48091036a589c046c0ab0519021e341867906f600241a482bd0132424c1a7405b8d321e7c35a404d803e01341da86f88093021c046805b073e0584194801f0092078432481e2809300241e183fd060a56ac3258048811b016c043839f003e090cb2b86490c9619340f0830705820022043c05b0c1e007c0468087013a07f41da86510e42024204ec087011a028c02d801f013a04240f583c32f7a0bf41fe864b008a01240ef409d810e007c02d80a30c1e192432897bd0e2a0a3492c82730d62557a043c01f00b608cc043858707fa08dc1e94087811a016c00f81fd076a0274084827f010d027602d801f011a07f41da81e30145023600480a300b6031c04e864b0c9a17dc2fc815b011a0c9438f877d06ba3e6c024408d801219340ad8233011a08dc146409d818e016c00484530cb6028c307801f0ca21d2406c828d05fa42d49ca82370c1e1944390936b2806027206cc009071a031c004827f280a0aa402d860f003e1e9c3df879f0176056c379837b0586093a063c05b0146007c09380a987860ff40549049205d02a60938d788147028c0548233018e002404681b4818f02a405181fd036902a617f80a300b601ec307801f015207440fe8649042219448178809082e38fc3a48715023e0e1c2c683b88153007c10d860f22c246cc325871906661d0491a80fe8147016c0d282ff0c1e007c8a5821a80b7092c062827d0c1a007c054805b01ae145417e80d901be0c8c25980c701464e9c0cf815d0669028e30680a90145037e306805b0a2a007c0bb8649274e1fdc718825a81b3183402d8515003e0c8c06c8219066903660cf95aa818f07c419a81ab21f20cca056c01f03a63d0c0bb409d837e1eac388902f24e60a8c09482cd01b202741c987370d510296220841e811f19242fc808f026a0422047c64903a5022e09381a08093107c144858704760e4423d403386b6132411b81ba802f3cdc144841f015a16dc2de80c700660f94089819d00ba182400b80bb1e4501061fa936a803f0104045801f0b7e0aec14581df00921ac413a40498b7e0a2c0ef8285043e025c15740418116007c2a595771e6e023c02480a50512107c32c85b70b7a031c01983e500ba127c3348040814b022c0ac835d01be0a74052877f0e42059206fc01f01be53441a9801f01be53440ac84b5016e185c17340df811605641ae801f087616f413980df0e661c7ca6e819309ca01ecb5183fd0b0e08cc04840df887616f41398159003e1e942a684e529ba1cbc96b808b02b20d741ee8090814b069414e882a81234dac14e832a809355dc2e0808b02b2024400f808f06ba152c02494d1087614aa024c657055a13541bb80491e6e0d7420f8271015a3f5c2e485791d5e061a048c27f06a602bc1b6408f86ba00b4c09828301f620142de837704fe0ab420f8107035206ca045c1590b8208441e080e1244205ca012d2c50426009200fd577003e022c1bb8159011e))) (q (ReplayFast.packedGroup 6 0x1c2a013c027004900560128015004f0004007833d014608d40588994802b009401b80a302460004051800f067a009c11992a90452005201bc0010146010c007863f067a170401b909f051212d411485810b0606e41fe823320fd00de000800f067a2652013c001001e010c31f8582804b000400780430c7e0c0c051400f804e003c7898021046a059c01384f70049003e0138133016e00dc00784b3004e04cc05180ab0082404404a841913525b844f44037801e009c0998037144e106480880419f6e404a01bc027026602da007c037001e0ddc032400f806e003c6ac84510082028c5ab82370b8e16942a74041806e009c0518a21023e2b2a01bc001004e003c1bf81330146183c02184d708a200840558e4b00ea28d415986f9137216fc9cf8a18804f00040db8057004e314401b871d0e2e1c7c34c92690efa1e9402240278002015c02081b7001e028c01380ff18ca12cc32484c10d361dfc58d872103fa076a02bc00100ae01040db80a302ce1144013922101fd015e00080410086215400380251c7605d402b404588a2030c00780a30c1e2a146218c57119a234c9b198010b8e3bfc159804f0aa6148c2f28b17187202bc3464037804e010401b8c4301460c9c18a936f1812003c65b86490d36080458b4037ab5a028a013c041001e028c02880270e3e0114986877b0eee1d843cf854d0a420e5420c832b006e10da022c045300e03e46244045801e028cad68c4c804f003c3be87a5261a15342a9852103ca009c01280108083000402281b700820ddc343865f0022237c00780a300d211441ca8a8b04ea456c2e2838b29c62a7a034c001008a01041bb86870cbe06dc00888df001e1afc5429807151d0116000804106ee06dc00780a30d0e049c07f865f0022009c0328097300e01144a783ba80cb000434384510d7e310a020c00100a2003c05186870082049c03283730cbe00440138649052e00043438b5d0d7e2c52020c001036e003c051804100d2295c530980714b501a63078d0905662a3a032c051001e028c84c8065052e2952032c001001e42640db80ff00a2028c14b8b5716c2025c5934037846609641318011000e009401b91c48083003c051839514ba191c54540378002010c2b592b102fe03d425680d10541009616c8252801f00dc02083770bda55dc0078025026200440228064801f0004313837712420e74098800b0d0e003c1d6900300d10196000862700c9011605196e9024e092464e4041800200dc02280a3004a4b242cf81310c4e01046fb809d0b8203145934041800200dc02292c90b3e002c8308041013a031c17c8dde818f000401281310c4e028c59381272f7236ba020c00100164184252803702621704594814120060f54a9b8167161900de00080452592167c326809d0b82010401b80c705d2000400584a5004a189c0518b570282049c36797b9095a03c404a40c78002009431380a316ae03160938065af72404a01bc001008a009400586270d0e0ddc32c957712420dec1ce803700d2003c44e8065088e0b7a032c02502620af421a94f4806f028c0f280370aa60af43cf872d2ff1010600092c90b3e0114012864d013a170431386872fbe01040328377057a55dc01b892100d20b7c1ce889c80cb028c27c8b5c8083000402280252fbe5434964859f0c9a0274005841900820a24aba91fd27c6003c48391c31db61764131825d240a03248a740418002002c08c402580020114964859f0d0e0314326809d0b8200945688a5506ee1afc541402580024b242cf804500ca0314326809d0b8216fc051802514ba2b1415e851700824074b51402580020114032950d001604c40568419004a47f41fe84a5051204e42c3841f1285031600080652a1a0114964859f001604c4051860f152e2a7c05684191be647f42d484a5057a293204ec0010c4e028c307809c80cb000409880a30d0e2a64228896714ae0ddc35f8a84808b0004005806515b20004032800b01462ba413d8419008a453c2c3823724ca296c00883770bd90116000800b00ca215402240658002002c07f80a3024e04c405a97910e3e1df426084b309621b3c1fe86870c4e1acc02780651a75028e00080c5036e0cd419e80a3094a031c06580d7009e2f4420c980723fa54345ea40d78002031c06580c5036e028c2528335067a2f74a03980723fa54345f040cb81462f5c0278bca818f0004062833d036e028c2528df700a2483c6fa866b018e2f2c2df87a70eba1efc21c82632f11031e00080c5067a06dc05184a523ee4c648fe94071bee37d496284190efa55ec5e840c58002010c0fb84d7004204cc062863f018e5804048c0750121031e0008043018a04cc26b802103ee01d40638e4d1d4e408a063c00103ee01d402180c50c7e04cc26b8021018e39642168e4f1f6e394a063c0010c7e04bc753902b085a40e2062c0010266010c26b802103ee02de03a8e4b0157244c80940a38002028c05580b7273e427c19a8289018a2facc048450818b02b48448a7517fa064c13a97e3174102de00080430016135c19e8131066a028c15e80ab016e29d422897df174102de00080430016135c19e8335057a0ddc05685ed02ce2e1a056c5170c421064b0597b281570004051804314da2f5c5ee939f213e0cd426b8289300e0cf48448be102624f6a051c0010146) (q (ReplayFast.packedGroup 6 0x71e00693328383003485041bd801a36320ddc00d129906e60068c6e836f543400041b5801a26720d9c00d2ed906b60068aa283570034b6541a9801a39420d3c00d1659069600681c683430034591419f801a1f620cec00d19c906560069584832700344514191a52200020c7c00d2e010636006922c831346dc0004187a8fa00020bfd09d000105de006938a82eb38a40004173801a476a0b7c00d28e105ae6f6800082cb4aec0004161801a0de20aec4d30001056e31e800082b319fc000414d8d0a00020a5c6370001051631a8000828700346694141801a29f209fc00d155904f60068cee827300345574135801a31f2098c00d156504be0068c16825300344724123801a213a08fc00d118504760068914823300341944117801a333a08ac00d14cd044e0068a4e821300341d24107801a0c42080c00d061d03ee00683a281f300345d940e1801a2eda06fc00d184103660068b0e81af00345bf40d1801a0c2a065c63f000103263228000818f003457c40c5801a2cea05bc00d167102ce0068c1e8153003448f40a5801a33da051c00d19e5027e0068a90813b00346004099801a2e4a04bc00d18f10256006833e81230034a2d40819bb2000203ac00100ea0c4c81c4075800a020403a90070122408c2198e532c5240da048c08100ea401c00693c5084d02062cf80052056082421690372af2408a03ac00500ea408c2198e53206e060c09740759dee176c81d4025801a003c194801f070a08fc568401f801e2a0a00dc00d0036009400f860d0c925b5403a8b7f060a148413a84b30a9a1e843c297b3099e0cb43d78591176501d6b6a801b004a007c1c28b870a4215343d087852f6610645c640258036456c0068a6f060a00944408d9480d30034034406f801a0c12034c33f000901968af826323bd0116006977e80370cd4008c001001a001419f84d300360044022860d0c9201945d9805b2dde2f42032c01100c308fc022405b80021a142888e0f1f4a15c2022c00d16fe22cc5c6401180360dec01a8011001a001419f80010c1a134c5c682b315ea0114a714011870a0042022c55f02950046000800d000a0cfc269865b176600441824035801a5b14b89401f801a0ca41c28b848037003c5364011802210649204011801a552ca25842b24a2493485097d0800b0004006801f00220184002801b01a2030499e8edd006a47f424a849b093a481c90891b705a642848f7805b285601cc0378261238a5304907938506121aa42bf8f891bae027a01ac0050036030499e8edd04660a7c217866a8037001421591fd0036057c2bf829e803700d4905801f085647f40088061003605bc0bc8def02fe011484690131f125f4c88991c501fa00f40de82c500d2019420784110d4901a6905803502de42340bf911302f2404c6f78f89000a012c00f8011042e08f4147824129650196357841500bd016e9058035039206fc846816b2225007e42a8005800a471402283e9003e0042022c00d06160a3c6f780451f11007e002800723890016006800522a2095c131805b00223b7409580b3003d016e8a882eb04ae098c0088edd04565e4a002c001001a482c22880c3241e18d418282ff238a161cbb1949507d20044115932f000a16f40168031014a5872022c00d241600d40b7817902fe1f6445f908d2026444c16d903f296500d690584d7006a006e022815500b6577403f80812026006c05e814d0279016e0aa8472808b01d476e40358266404c022803523890116000800d00164e6c451800702a25bf4908903f13da171c4f440358a960be401a8edd2856016c13180d1008900d66f7847300fe02047c49113003600d405e81b11cfe05340de908c80b73b74a15826904c6483c8a8857f27aa057a02bc00d09ae0554252802700a2015c1948305176e2464669804f0b7e4b141e1877b0eee016a02bc00100a20bfc46b80650c7e385c70a805680cb0bfc46b80511bee37d402bc2ff2e322b22022d31f22a1010e3f082812f9100de00085b72ee64194861814a804f0cd4576800f024e02a44c285c10b7e2dd46a5835d027d0096006830528122e1a007c00d0652003c07180fe801f0004005800f00432f84000800d001600846728c4d0d0a35a46848b61080e0dd414282ec804300040058c4d00420f146b44021801a0ca4393874326e1003e0078b85001a0ca41c2800f047e2f72007c00d0652003c0108385062e070c7e1852507ae009417f8d6716b9009600086850cb20dd40068329070a0bfc11f949f193a171434a8fb480430004006860f0652002c62488b319ca00841598b148043000400581fc802b01442df8ee4801f0004006832905fe310c5eb800f1ab2002c02880ff03e218ec383874516ae1a648888214801f0bfc6b38450801b00540068051004a00040108043001e18fc19e83770266368c81c400d80020084021800f0c7e0cf40068377020204cc048400d80420034051805100ea009c1868b14804f008403a8051001a028c18b95ad03fe1c7c5ab86d72d7d0096000800d001e0cf405189e1136e342451340158132003a006c001002a009c32686490086003c31c833d0c7e26b40dc80250732051400640278bf217dcac980a2804b0004324800f067a1b444d640158002003c19e80430c7e028c0128021024e048c00a802706ee17b47dd89a90b4a) (ReplayFast.packedGroup 6 0xc00e802f005a057401d8032805b01ec002401d800a053c0168003000a5ac4087801c805b00140a8814f019a00b4997803b03a63b8a01dc0050d96000a017c429085600bc06781528073000c0ae800503a607640e681532be210ac0878083003b05143044009824e003a002c003003a002401c8179000a073401d868f04a500ee0018ee3028a5ee201cc005001200740fa85c903090076004801c80631b7c5c64029838603a2011d221007201ba00ec4d7000500260048001003a10ac0e0805c803b000c0ae801d046a3c4c004802300520ec40cd91ec8053000c0ae81330002093476c818f0401008e001815d003a08d47898167283e08ac42a92e300760ae44ca401d8006057409980ab000605740998009201a00040c782011f9a070421590111f4e392c743800501ba10fcbeb855b202e132c037845113c6083420982448013000c0ae81330002002402080010006057400481331f4e02ac725901104f200142ad856b26ba405c7438fcd1ea6132c243843f2fae01bc4f18147041900264d68235070a06d405081ed0231000e00180d10aa2471c0048419025500260ff80038322008c6f7807d003a0534096800903d20f5ca48933d283a02f406084450005008e01480051f6e008c018857f2e8d00c6128885f131900a60b2801c8027150c009401d803a0734002401d8062007442a975e803b0074018822b238e04ac42a82b9008e00a2018c96b2a925d62014d27f2415007600e80292a9647fa014c01d0322064c8e3841903fe07f40c88109037647c200ec01d28b2485a00ec42b091e482a009c48f092a023a006c14d1779002ebdf81a8800715cc001800981da60a408240038016000c0e88429005e4a5c0c5400380060944004974680170dbc0a5800b14120dbc005814d0ae20f5c288809b2586052c304935f0881002e0a685710ae61444005860501924cd404d8009045a0f5c006819703b25532006c00b029a15c42b983d70a22026c92692c3039e5edc925400b829a18142b980c9045a10ac0e881d902fa58ca001c0310852002c00681e100060074945809b00264df40ba40138422041a006c00b02ea000c00e928b013615fc040803100521f84118828705020404aa6400b80060074005961d2516004c024836f0afe00342038054801b0074009803100520034021805581a2560c001801d25165532006c02d003a004c005813700064a2c0e09537001a00141b7857f00e207749ad40498062007401480130fc2000c945865522ae0dbc004815b2e8d00f64598ae900b62a2a009c003003a4a2c01e90b31ea20344009403d80060074005928b0afe00f400380651e0500f62bf810907fa48a4001801d25160674aa6810705ae08c418a81ad25aa00d601a968701c1002e001801d2516026a001c04901e203cc8958219009203c4005821d00ea015401e801d00fe055405f80bd01e64f941a480d5042e000c0d892292eca42ac73c91bb044e05cc8af90e727760faa02ac04901e203947ce400b809202fc018801d0016064402a81df2bfe01fc0b680f5009203c4079912b009203940788f9d000701240788075003a01fc0aa80f30362017c9209765082a018c001405f807a06c40df804901de03c410b80f708a6587485592cb01fa017c36683ff0dea02e48e740f781b642aa07ac049017e02f407d80f12451002e02480f1018200c421280bf04a603042ea80bd01f6002a074c119024e04e202ac0550321029e8e881a50405012607a8587009203d40608031084a026c07b8111033200c400e802900921f84113802d017a4ee47aa822501d2029c1b884ff254e052c4b541998002063a088c04901ea03040188425013600b400e8227302602fc2528199011e044420f80bb0882526a0ccc65703320a2207bc01d005a030405f814d02b212942ea832e81eb02fc07480a70afe086c016801d026e03cc05e962481d3029c02480c10062109407b80e9013615fc06883752821029e01880d32c3a05d406080bf0baa0074016832f009303d40ba80c1017e17541b780f7264600c421280bd005a054c12980490a8e029c104825e834b10bc0fb40f5834a02f40c8802d01e603d410ec02d003a04da0d2c01d005a02f405f80fb01e6054cb3681a4809305340608031084a03cc10e80bd017e03ec0608031084a03dc2518cf52c3a01240ce81a1043e013c17c91d0843f014c0dc8c40843b383cb0e809a834b02548f886db034903d60a9807081e700c4060842501e603d4076836e81e703d4076809b01e602fc2bf82532a99086e1298095070508660609752811b003c5684087811a021a034c0690427001403a817b042508562bf915f04c609648ef8007233d084e03a800500aa0dbc0a597b8801b00349e54079801a01e2019c00d006500ae006802a824b003409240a1801a0d0a005c00d01410006005800084230b740004121801a0482095c00d0255014e0068052841700347fe4209801a5ce203bc0770001081e00682150001081600686f68407082c0004201801a51ea0ffc00d140907e62b4800083ef161400041f5801a3f5a0f9c00d0cc507ae353800083d31ab400041e7801a17a2038c00d00e1078e443800083c300040068f1483bf00346c5800083b700349fa41d9801a4f120ebc00d2719074e006939a83a3003488e41cd801a4d620e4c00d1661)))) (q (q (ReplayFast.packedGroup 6 0x1cf425281cd08ca118c48380028017002c061800900ca018c02e854b000a0bfc2f287c70f4a153428a801302fe06a40eb93e323bd004e005801f000a004c5c8400b8186007c00282ff11ae17943e487c70e921e942a68a790a2a002402e8005010205fc1bd95eb00160344b5e8af4801714540bf83a100120194031854b2a12008c01d84a508e2002a011c081000a235c004805d233e0924531401f800a030c75182ff11ae298a00bc0050b820bdc0158b8c802751ac5d24005800a031c00480d100ba0be40098081040a45ca009c005018e170417c80f900a203844b187c10e02004c102826e8027001406385c1001203e417c80e112c61f04380801304660174068806d0345004e00280c705f20144102826a800b007c002805d000203e40408205233e00ec8b980170cae004c017806e803f038407c81fd01320a4406b401780120194031805d05d6005c00080810cb208148cf84a508e204540fa94911eea43fca0e81b12f72010a00bc01705fe0be40fe80c6802f005c01a82ff00bd005e17f80e08013005c01180570b0608cc32480050012007c058982b047e00fa00fc0090046183c02b8649003e037c85a80471639007e004801700ae00142d285c71dfe22cc3fd86992d7607f406c40098046183c02b80330092002402382b301b100260248033002e00140fe80570b8e00242d286490046183cafe81c5003e2c6cbcd809b015a2c5a024c0330046015c3248c49008e00c658e80310d35011e02380168067005c01180570c9200141c280b1006600fe0fe80c4806704642c18855002e00240118057000a16942e38249235a064c0fe858122ea01241fe8f1d03fd005e00480230c1e015c2c182330c920014086871f0e421c643be86510e8216fc2e08033037a06340d081ad037218ec09390b3012a005c10785808067008c2c18233021a1c5c93480571dfe001408480230b0608cc01986610c3e303c4c780de8067015c32480230c1e1c8432885830b8a175c2ec91cd008a16e2004c02300ae160c119802d000a07ac308803f07ae0024019810d0e2e49a49798eff011d00260048047800a07f201fc009005a053401180570b0608cc002950903d61844301815d021200cc0a6810d0e2e49a49798eff0a2a114403e90970a4a0132019c18d037604340d6871f0efa532c0454009801205840c3858304660024011810d0e321d0496b8721029a0584937860f00ae192400283d70ca238f40e4979b00a64dc2004c0090b0600b498b8033274a00140e08021a85a16e2004c583005a4c5c01993a502ba053446286570b0201fc0108583277e034442a802300ae08cc3248e950012011c02580b1007e00c2025c1133056292a023c2f9041500860028047004100ce02580590065017e03080f88047015c011801a801b0574006405b971a0e1407c4057800a015c02d85810b06016402f93a5161616e42e28be10c1a03845fe85a52bf9017e2c1858101c20bfc5c890b303ce2e94a358bfc80b7015c0028b912b06190c5fe405780ee001402b805b0b4a017a02dc5a51ad1015e02d90b304a2001403b805700ea003c56a4075800a01dc0a4805f88a21e0c910405b80a2034400281f300ee479402bc02d000a016c0ae802700ae014402f80d103e642148f081250d1e4734129833122e9017e88a842900ea017c85986fb04a209240fc8ff9220610640e381f115bd01de03b80050c9e31342c083fd07862a3a03bc077000a313447080790b8216fc5908c4121660d7400b8c13059e2a3a03cc00500f501de002802d02ba01e463485a518ae01dc62085bf00f501e60028c690b4a053403c864b0c9a37ac1eb8c132a12034203dcc4d2e8a1aaa03bc5112152020a010c119003e00846b3808c807f16946f482b280570e143248d67076600fc5ee4023800a1604320976a803335e437c4005803205d4016807b000202840288005094a008c19a81b7010200741fe835f0efe1c8478392432342583c12c91b2804701440ba807500f6016c0aa8213215a3c1c89680fd01ba06dc040808723425a8c28c85170396091c228400580a2028430680190c9605d4016807500f6017c02d800108a606dc01182ff00ee028c46b800502ae021c85691e12d4608440ed85171f3e036c0344005810200640ac800101764f8c0e68005095a00ac8ba80eb2f7e019a051c081036e05d400083350146049c0358ad911be10640fc40a380020cd40db86d92c1e40c2011c023066a04fc3a980b2804701bc05680f90272037c0938022814305d4028801f001e06dc040808d27e609240fc401980320a240ac80a12a12026a050c15900320a2420f86591286160a04dc41f2e9500660ba802d00f6000425281b7003a587400c80bb0b06016411e826524b5001608d8004812b0654094408f8a4a1142042c14d080d020e20c92488007029c001407180e2000a03fc917000501f60d5800280f7060c00140758302000a032c15b0005018e0a5800280bf05ec001405d8196000a02dc171000501560078a54809302cc05b86470145011e17f811880873954804825d1fe90106108819e807708440b740398c920052019c15d01a500be20c919a805b0254001401d8006026c0658084800b124c0c440038076001400e802d005e00cc01c800305de057a001c003003a00cc0a2800502ba4f8c0734033800a) (q (ReplayFast.packedGroup 5 0x640fe81190b8e00242cf82490c4608fc0d68017024e25843d8958f0015006600880090b3e001c00782490c46003408c8003026202a40e389610e3a1c7c3b8879b0efa07f400581350b8a02bc2db8143087616fc02784588023003c04080010012018c02e859f000e00b40aa8249001a0a3c00180110246467c347803b03ea12949f190ff040e0e34b3797b902d2027c07d80eb1fea462c1c484e31ee9003e0068119000e000c00781270032000408f8069094a02bc1c6809c8033000c007800d000e047c08c8127003216fc09781fd015e0272009c04f0785003e0a0800d800a001c00680090b3e018c009800f151e000417f8a89040e17142f287c90f8e1d243d2937104421532007c003000e003400780010006001c006800f0012018c2cf800505fe06bca35837b02d619e42e285150abe57d405a400f801e06ba009c65b1166003e0fe81ac801b00b4001800700260bfc00b87410f7e4dc4b1b863b03f600140f280070012018c02e800f0006049c0fe97b9037a087c937800d1c1e00dc15681b326563db200bc00f024e4092009c0090b3e0044007812700260dec00b8163064d005e00785ff26e2200c3a04013800a0004007812700260c9c49380e32e55004e000800f024e1c643a0959b096618ec6284011801e049c311824912c2040c38e871f06f61e6c3be816b0b8a002eaeb8598800f001c02a80030016044c093800900c6017406c82492b065ee47fa400b80120174068800b0416019cac191728017015400180110026002c46b8b1a8017000c02a800b0027049c090922103fd0046004859f000200440f98ea30241004602a8003024e0024031805d01a25ee4804400b80aa000c093800900c6167c18b8623049225847c0871d0e2e0794381872304de0ce4036813b2f7201c2003c0030012034417c805d0b3e379c049400580ca0022001c007000a000c00482ff00ba006c8ef8bfd008206dc00540078006001417f8007066a235c53a4007800600240008bfd000a0bfc02e805b002e2c1c0fe80068017002402e8f03042a0072003c1b30212472a001c00505fe002402e800b0006001c42f91e68007002402e800505fe000c19a8001002645cc1248b910012017400282ff0016479c00183350002552c8eb8089006e52048e585b5236237942d282b3070e0b2c03982030b920042009c00b0012017400183350002064c8d485b903a60764004805d0e120114077810a8017002402e800505fe000c19a8001029a171401b85b9092a08ac0059763033e041c0b78177003a1fd46c8857a801745cc2ca91d6800700142a580c30012017400585c505fe16e42db822b092a) (ReplayFast.packedGroup 4 0xc000800900ba001c0428005034e04249b88451072a0e9c3a087430e7e488c00b872724d22a2ca9084cb0f690036003808c80170034004859f000e003c005813d05fe00541bd837d02d602d42e280190f7e57940fd8b7106ba351a00cc00700061c6403595ac802b001c001813d26e21d0400b8ae88017003c0068003000e002c00a80190a2a15343d4874926e204644b081388033003c00680090b3e06242e28007000602344b0813905fe075200ac0090b3e000c003871d0e3e1a643d2854d0a2a06242e285e5284e04ac17f8119023a045c1c68139002302bc04b400b86f60024031800d001614540b585c5001e020402e859f000615343cf87a30e321a648d985e504ae098c8cf81691d71003e00380df18c2006446b8a8a801b002402e80070022069c084800f00320032007c0110212002400381a7001e192402e80030c1e0c5c00d813d01fe02d44bf8fc305fe00545b891cb1a8e0734057803c8037001c8ad84508023001c00881fd0255006617f80de8023003c004805d0006001c008868f039a4f8c09290c32396479c32e948323c50046004805d004a477c03481930122049c92892290cba00a4545400f8006001c0528d6918d2009c17f8f8315e100368e581cd2451001600286588017001433c4007800e003c001800d0022))) (q (ReplayFast.packedGroup 2 0x16fc6a78ac5070a005cbcc400d800e0014005800d0012000400181ef1a9e004c5784009800a000c00580010c1e001c634803918790016002800b0002001c00486fb000e02340018649070a00c2004c00b0a220bfc002800f030e0344000800903820d5c0104009801201748e5400f82c2078a002c00b0a22) (q (ReplayFast.packedGroup 1 0xc00380050232047405280df0c92002409c80b1018a02140084009800e001408c8003022e013c2df83c30271001600580010006001c0028009001a) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38770 : (runProg 6 (evenMask 217) (s38770,get4 s38770 0) p38770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38770 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3895,(R Z7118 u28 28),(R u1 Z4 1)⟩,⟨Z794,Z4825,(R Z7751 u28 28),Z794⟩,⟨Z1714,(R Z5418 u91 91),Z1714,Z1714⟩,⟨(R u57 Z2948 57),(R Z6587 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4218 u107 107),(R Z7243 u40 40),(R (R Z192 u84 84) u100 100)⟩,⟨Z1054,(R (R Z4955 u78 78) u91 91),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5522 u100 100) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3293 126),Z6780,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4430 u106 106),Z7420,(R u1 Z398 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5199 u90 90) u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2336,(R Z5656 u100 100),Z2336,Z2336⟩,⟨Z3510,(R Z6870 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z591,Z4667,(R (R Z7593 u28 28) u44 44),Z591⟩,⟨Z1557,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1557,Z1557⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z5821,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3716,Z6985,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3995,Z7143,(R u65 Z25 65)⟩,⟨(R u1 Z825 1),(R (R Z4859 u106 106) u107 107),(R Z7777 u40 40),(R u1 Z825 1)⟩,⟨Z1788,(R (R Z5438 u91 91) u115 115),Z1788,Z1788⟩,⟨(R u57 Z3032 57),Z6703,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z285,(R (R Z4276 u90 90) u106 106),(R Z7273 u40 40),Z285⟩,⟨(R Z1101 u30 30),(R Z4977 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2058,(R Z5550 u106 106),Z2058,Z2058⟩,⟨Z3351,Z6799,Z3351,Z3351⟩⟩,⟨⟨Z453,(R Z4470 u100 100),(R Z7469 u40 40),Z453⟩,⟨(R u121 Z1280 121),(R Z5221 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,(R (R Z5682 u100 100) u115 115),Z2407,Z2407⟩,⟨Z3570,(R Z6891 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z644,(R Z4740 u78 78),(R Z7625 u40 40),Z644⟩,⟨Z1595,(R (R Z5335 u90 90) u115 115),Z1595,Z1595⟩,⟨(R u56 Z2671 56),Z6059,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3760,(R Z7032 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4058 u78 78) u90 90),Z7170,(R u1 Z42 1)⟩,⟨(R u20 Z919 20),Z4887,(R (R Z7823 u40 40) u44 44),(R u20 Z919 20)⟩,⟨(R Z1894 u53 53),(R Z5463 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z3118 u122 122),Z6732,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4319 u91 91),Z7301,(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5000 u78 78) u100 100),Z1129,Z1129⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5590 u100 100),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3395,Z6823,Z3395,Z3395⟩⟩,⟨⟨Z512,Z4527,(R Z7512 u28 28),Z512⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5247 u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2449 u107 107),Z5725,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z6918,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4784 u90 90) u91 91),(R Z7689 u28 28),(R u7 Z714 7)⟩,⟨Z1638,(R (R Z5356 u90 90) u100 100),Z1638,Z1638⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6269,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3828,(R Z7063 u40 40),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4087 u78 78) u107 107),Z7200,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R Z4936 u78 78),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5489 u91 91) u115 115),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z3233 u64 64),Z6751,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4368 u91 91),(R Z7360 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5029 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R Z5617 u107 107),Z2295,Z2295⟩,⟨Z3447,(R Z6845 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4602 u107 107) u115 115),(R Z7559 u40 40),(R (R Z570 u28 28) u44 44)⟩,⟨Z1484,(R Z5276 u106 106),Z1484,Z1484⟩,⟨Z2489,(R (R Z5769 u106 106) u115 115),Z2489,Z2489⟩,⟨Z3656,Z6948,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4803 u91 91) u106 106),(R Z7725 u40 40),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5381 u90 90) u106 106),Z1659,Z1659⟩,⟨(R (R u56 Z2900 56) u64 64),Z6507,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3866,(R Z7085 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3919,(R Z7124 u44 44),(R u1 Z12 1)⟩,⟨Z804,Z4837,(R Z7757 u28 28),Z804⟩,⟨(R u114 Z1744 114),(R (R Z5422 u91 91) u107 107),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z6639 u44 44),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R Z7249 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4959 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),(R (R Z5527 u100 100) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z6784,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4435 u107 107),Z7437,(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R Z5206 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),(R (R (R Z5663 u100 100) u106 106) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,(R Z6877 u40 40),Z3524,Z3524⟩⟩,⟨⟨Z595,(R Z4703 u115 115),Z7598,Z595⟩,⟨Z1565,(R (R Z5319 u90 90) u91 91),Z1565,Z1565⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z5837,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3722,(R (R Z6996 u28 28) u40 40),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4011 u106 106),Z7152,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z4866 u106 106),(R (R Z7787 u40 40) u44 44),(R u65 Z845 65)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z5444 u91 91) u100 100) u106 106),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z6714,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4284 u90 90),(R Z7278 u40 40),(R Z294 u78 78)⟩,⟨Z1107,(R (R Z4982 u78 78) u107 107),Z1107,Z1107⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5558 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3372,Z6805,Z3372,Z3372⟩⟩,⟨⟨Z460,(R Z4484 u100 100),(R Z7474 u40 40),Z460⟩,⟨(R Z1312 u28 28),(R Z5230 u115 115),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2417,(R Z5691 u100 100),Z2417,Z2417⟩,⟨Z3579,Z6895,Z3579,Z3579⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4746 u78 78) u115 115),(R Z7629 u44 44),(R Z650 u78 78)⟩,⟨Z1603,(R Z5341 u90 90),Z1603,Z1603⟩,⟨(R u20 Z2676 20),Z6103,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3764,Z7045,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4063 u78 78) u91 91),Z7181,(R u65 Z63 65)⟩,⟨(R u20 Z926 20),(R (R Z4921 u78 78) u90 90),(R Z7828 u44 44),(R u20 Z926 20)⟩,⟨(R u117 Z1903 117),(R (R (R Z5468 u91 91) u106 106) u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6737,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4330 u91 91) u106 106),Z7318,(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5011 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,(R Z5598 u106 106),Z2204,Z2204⟩,⟨Z3422,Z6830,Z3422,Z3422⟩⟩,⟨⟨Z519,(R Z4559 u106 106),(R Z7518 u44 44),Z519⟩,⟨Z1447,(R Z5251 u100 100),Z1447,Z1447⟩,⟨(R Z2453 u107 107),Z5736,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3619,Z6925,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z722 7),(R Z4788 u90 90),(R Z7695 u28 28),(R u7 Z722 7)⟩,⟨Z1643,(R (R Z5363 u90 90) u106 106),Z1643,Z1643⟩,⟨(R u56 Z2832 56),Z6307,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3832,Z7069,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4103 u78 78) u115 115),(R Z7210 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1955,(R (R Z5502 u91 91) u115 115),Z1955,Z1955⟩,⟨Z3245,Z6757,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z363 71),(R Z4375 u100 100),(R Z7393 u44 44),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5037 u78 78) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u46 46),(R Z5627 u115 115),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,Z6850,Z3454,Z3454⟩⟩,⟨⟨Z578,(R Z4615 u107 107),(R Z7568 u28 28),Z578⟩,⟨(R Z1495 u125 125),Z5285,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2497,(R (R Z5782 u106 106) u115 115),Z2497,Z2497⟩,⟨Z3666,Z6960,Z3666,Z3666⟩⟩,⟨⟨Z768,(R (R Z4808 u91 91) u115 115),Z7730,Z768⟩,⟨(R u1 Z1672 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2935 57),Z6525,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3875,Z7096,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3974 u78 78),(R Z7130 u28 28),(R u1 Z16 1)⟩,⟨(R Z808 u78 78),(R Z4841 u100 100),(R (R Z7762 u28 28) u40 40),(R Z808 u78 78)⟩,⟨Z1767,(R Z5429 u91 91),Z1767,Z1767⟩,⟨Z3018,(R (R Z6675 u40 40) u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4259 u90 90),(R Z7254 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4966 u78 78),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z5534,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,(R Z6788 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R Z4450 u115 115),(R Z7446 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5210 u91 91) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R (R Z5670 u100 100) u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z6883,Z3531,Z3531⟩⟩,⟨⟨Z599,Z4730,Z7604,Z599⟩,⟨Z1578,(R (R Z5326 u90 90) u91 91),Z1578,Z1578⟩,⟨Z2625,Z5963,Z2625,Z2625⟩,⟨Z3738,(R Z7011 u40 40),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4022,Z7156,(R u65 Z33 65)⟩,⟨(R Z859 u113 113),(R (R Z4871 u107 107) u115 115),(R Z7798 u40 40),(R Z859 u113 113)⟩,⟨Z1828,(R (R (R Z5449 u91 91) u100 100) u115 115),Z1828,Z1828⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6718,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4305 u90 90),(R Z7288 u44 44),(R u7 Z305 7)⟩,⟨Z1114,(R Z4989 u78 78),Z1114,Z1114⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨Z3378,Z6810,Z3378,Z3378⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4495 u100 100) u115 115),Z7486,(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,Z5236,Z1358,Z1358⟩,⟨Z2427,(R Z5707 u100 100),Z2427,Z2427⟩,⟨Z3594,Z6899,Z3594,Z3594⟩⟩,⟨⟨Z663,Z4770,(R Z7639 u44 44),Z663⟩,⟨Z1614,(R Z5345 u90 90),Z1614,Z1614⟩,⟨(R u20 Z2686 20),(R Z6149 u40 40),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3786,Z7051,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4074 u78 78) u100 100),Z7191,(R u65 Z67 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z4925 u78 78) u100 100),(R (R Z7845 u40 40) u44 44),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z1919,(R (R Z5474 u91 91) u107 107),Z1919,Z1919⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6742,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4335 u91 91) u107 107),Z7325,(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5016 u78 78) u106 106) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u44 44),Z5606,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,(R Z6834 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4582 u106 106),(R (R Z7526 u28 28) u40 40),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5258 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5752,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3635,Z6933,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),(R Z4792 u90 90),(R Z7708 u44 44),(R u71 Z736 71)⟩,⟨Z1650,(R (R Z5368 u90 90) u115 115),Z1650,Z1650⟩,⟨(R u117 Z2865 117),(R Z6409 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3854,Z7075,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4116 u78 78),(R Z7222 u40 40),(R u20 Z158 20)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4944 u78 78) u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1965,(R Z5511 u106 106),Z1965,Z1965⟩,⟨Z3255,Z6761,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z367 71),(R Z4387 u107 107),(R Z7406 u40 40),(R u71 Z367 71)⟩,⟨(R u56 Z1186 56),(R (R Z5050 u78 78) u115 115),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2322,Z5636,Z2322,Z2322⟩,⟨Z3469,Z6857,Z3469,Z3469⟩⟩,⟨⟨Z582,Z4624,(R Z7583 u40 40),Z582⟩,⟨(R Z1499 u125 125),(R Z5293 u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2501,(R Z5794 u107 107),Z2501,Z2501⟩,⟨Z3675,Z6965,Z3675,Z3675⟩⟩,⟨⟨Z774,(R Z4814 u100 100),(R (R Z7737 u28 28) u44 44),Z774⟩,⟨(R u65 Z1692 65),(R Z5395 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2940 57),(R Z6541 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3879,Z7101,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u90 90),(R Z7135 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4850 u107 107),(R Z7766 u28 28),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5433 u91 91) u106 106),Z1773,Z1773⟩,⟨(R u57 Z3022 57),(R Z6685 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z267,(R (R Z4267 u90 90) u100 100),Z7262,Z267⟩,⟨Z1092,(R (R Z4970 u78 78) u107 107),Z1092,Z1092⟩,⟨(R u71 Z2019 71),(R Z5543 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩,⟨⟨Z446,Z4465,Z7454,Z446⟩,⟨(R u57 Z1242 57),(R Z5214 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2403,(R (R (R Z5675 u100 100) u107 107) u115 115),Z2403,Z2403⟩,⟨Z3564,Z6887,Z3564,Z3564⟩⟩,⟨⟨Z621,(R (R Z4736 u78 78) u91 91),(R Z7613 u40 40),Z621⟩,⟨Z1583,(R (R Z5330 u90 90) u106 106),Z1583,Z1583⟩,⟨Z2635,Z6017,Z2635,Z2635⟩,⟨Z3756,Z7020,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R Z7165 u40 40),(R u1 Z37 1)⟩,⟨(R u114 Z897 114),(R Z4878 u115 115),(R (R Z7808 u40 40) u44 44),(R u114 Z897 114)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5455 u91 91) u107 107),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z3107,(R Z6726 u40 40),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z318 71),(R Z4310 u90 90),(R Z7297 u28 28),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z4993 u78 78) u100 100) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),Z5586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z6814 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4512 u100 100),(R Z7496 u40 40),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1365 u28 28),Z5240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,(R Z5717 u107 107),Z2437,Z2437⟩,⟨Z3610,Z6905,Z3610,Z3610⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4775 u107 107),(R Z7674 u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5352 u90 90) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6215 u40 40),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3823,(R Z7058 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4082 u78 78) u106 106),Z7195,(R u65 Z71 65)⟩,⟨(R u20 Z973 20),(R Z4929 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5481 u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z6746,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4343 u91 91),Z7331,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5022 u78 78) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5610 u106 106),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3441,(R Z6839 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z548,(R Z4587 u106 106),(R Z7541 u40 40),Z548⟩,⟨Z1476,(R Z5269 u106 106),Z1476,Z1476⟩,⟨Z2484,(R (R Z5760 u106 106) u107 107),Z2484,Z2484⟩,⟨Z3647,(R Z6941 u40 40),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R Z4799 u91 91),Z7716,(R u71 Z745 71)⟩,⟨Z1655,(R (R Z5374 u90 90) u106 106),Z1655,Z1655⟩,⟨(R u56 Z2882 56),Z6443,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3861,Z7080,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4195 u91 91),Z7227,(R Z188 u84 84)⟩,⟨(R Z1046 u53 53),(R (R Z4951 u78 78) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1974 u118 118),(R Z5516 u115 115),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3260 u125 125),Z6773,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z386,Z4419,Z7415,Z386⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5195 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2328,Z5652,Z2328,Z2328⟩,⟨Z3500,(R Z6864 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z587,Z4647,(R Z7589 u28 28),Z587⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5306 u115 115),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2505,(R (R Z5809 u107 107) u115 115),Z2505,Z2505⟩,⟨Z3710,Z6969,Z3710,Z3710⟩⟩,⟨⟨Z780,Z4818,(R (R Z7744 u28 28) u44 44),Z780⟩,⟨(R u65 Z1703 65),(R Z5402 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2944 57),(R (R Z6555 u28 28) u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3883,Z7105,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3899 u78 78),Z7120,(R u1 Z5 1)⟩,⟨Z801,(R Z4826 u100 100),(R Z7752 u28 28),Z801⟩,⟨Z1723,(R (R Z5419 u91 91) u100 100),Z1723,Z1723⟩,⟨(R u121 Z2956 121),(R Z6611 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z194,Z4227,(R Z7244 u44 44),Z194⟩,⟨(R u117 Z1056 117),(R (R (R Z4956 u78 78) u91 91) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3294 126),Z6781,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4431 u106 106),Z7421,(R u1 Z402 1)⟩,⟨(R u56 Z1202 56),(R Z5200 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2339,(R (R Z5658 u100 100) u115 115),Z2339,Z2339⟩,⟨Z3512,(R (R Z6874 u40 40) u44 44),Z3512,Z3512⟩⟩,⟨⟨Z592,Z4671,(R Z7594 u28 28),Z592⟩,⟨Z1558,(R (R Z5316 u90 90) u91 91),Z1558,Z1558⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z5822,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3718,Z6989,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3998,(R Z7147 u40 40),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),(R Z4860 u106 106),(R Z7778 u44 44),(R u1 Z827 1)⟩,⟨Z1791,(R Z5441 u91 91),Z1791,Z1791⟩,⟨(R u57 Z3033 57),Z6705,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z286,(R (R Z4278 u90 90) u107 107),(R Z7274 u44 44),Z286⟩,⟨(R Z1102 u30 30),(R Z4978 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,(R Z5552 u107 107),Z2071,Z2071⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩,⟨⟨Z456,(R (R Z4474 u100 100) u106 106),(R Z7470 u44 44),Z456⟩,⟨(R (R Z1282 u90 90) u91 91),Z5222,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2409,(R Z5685 u100 100),Z2409,Z2409⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4741 u78 78) u106 106),(R Z7626 u40 40),(R Z646 u78 78)⟩,⟨(R Z1600 u91 91),(R Z5338 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u56 Z2672 56),Z6075,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3761,Z7040,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4059 u78 78) u90 90),Z7173,(R u1 Z43 1)⟩,⟨(R u20 Z921 20),Z4888,(R Z7825 u40 40),(R u20 Z921 20)⟩,⟨(R Z1897 u53 53),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z3119 u122 122),Z6733,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4320 u91 91),(R Z7302 u40 40),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5001 u78 78) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),(R (R Z5593 u100 100) u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,(R Z6824 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z514,(R Z4535 u115 115),Z7514,Z514⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5248 u100 100) u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2450 u107 107),(R Z5727 u115 115),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3616,Z6919,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z716 7),(R Z4785 u90 90),(R Z7690 u28 28),(R u7 Z716 7)⟩,⟨Z1639,(R (R (R Z5358 u90 90) u100 100) u115 115),Z1639,Z1639⟩,⟨(R u62 Z2792 62),Z6271,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3829,(R Z7064 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4091 u78 78),Z7203,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),(R (R (R Z4937 u78 78) u90 90) u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1951,(R Z5492 u91 91),Z1951,Z1951⟩,⟨(R Z3234 u64 64),Z6753,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z360 u40 40),Z4371,(R Z7372 u40 40),(R Z360 u40 40)⟩,⟨(R u71 Z1171 71),(R (R Z5031 u78 78) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R (R Z5620 u107 107) u115 115),Z2306,Z2306⟩,⟨Z3449,(R Z6846 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4603 u107 107) u115 115),(R Z7561 u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1485,(R Z5277 u107 107),Z1485,Z1485⟩,⟨Z2491,(R Z5772 u106 106),Z2491,Z2491⟩,⟨Z3661,(R Z6949 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z754,(R (R Z4804 u91 91) u107 107),(R Z7727 u44 44),Z754⟩,⟨(R u1 Z1663 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6515 u40 40),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3868,(R Z7090 u40 40),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3923,Z7126,(R u1 Z13 1)⟩,⟨(R Z805 u78 78),(R Z4838 u100 100),(R (R (R Z7759 u28 28) u40 40) u44 44),(R Z805 u78 78)⟩,⟨(R u114 Z1757 114),(R Z5423 u91 91),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6647,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4251,(R Z7250 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z4961 u78 78) u91 91) u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),(R Z5530 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,Z6785,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z422 65),(R Z4436 u107 107),(R Z7440 u44 44),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5207 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R (R Z5664 u100 100) u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3527,(R Z6878 u44 44),Z3527,Z3527⟩⟩,⟨⟨Z596,(R Z4704 u115 115),(R Z7601 u44 44),Z596⟩,⟨Z1566,(R (R Z5320 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2619,(R Z5845 u115 115),Z2619,Z2619⟩,⟨Z3733,(R Z6999 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u106 106),(R Z7153 u40 40),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4867 u106 106),(R Z7791 u44 44),(R u65 Z849 65)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z3071,Z6715,Z3071,Z3071⟩⟩,⟨⟨(R Z295 u78 78),(R Z4288 u90 90),(R (R Z7283 u40 40) u44 44),(R Z295 u78 78)⟩,⟨Z1108,(R Z4983 u78 78),Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z5564,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z461,(R Z4486 u100 100),(R (R Z7479 u40 40) u44 44),Z461⟩,⟨(R (R Z1314 u28 28) u30 30),Z5233,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2423,(R Z5692 u100 100),Z2423,Z2423⟩,⟨Z3589,(R Z6896 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z653,(R Z4749 u78 78),Z7630,Z653⟩,⟨(R Z1604 u91 91),(R (R Z5342 u90 90) u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u56 Z2683 56),Z6119,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3767,Z7046,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4067 u78 78),(R Z7183 u40 40),(R u65 Z64 65)⟩,⟨Z928,(R (R Z4922 u78 78) u91 91),(R (R Z7833 u40 40) u44 44),Z928⟩,⟨(R u117 Z1905 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4331 u91 91) u106 106),Z7321,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5012 u78 78) u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z5599 u107 107),Z2207,Z2207⟩,⟨Z3424,Z6831,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4570 u106 106) u115 115),Z7520,(R Z540 u91 91)⟩,⟨Z1461,(R (R Z5253 u100 100) u115 115),Z1461,Z1461⟩,⟨Z2454,Z5737,Z2454,Z2454⟩,⟨Z3620,(R Z6927 u40 40),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4789 u90 90) u106 106),(R Z7701 u44 44),(R u7 Z723 7)⟩,⟨Z1644,(R (R Z5364 u90 90) u107 107),Z1644,Z1644⟩,⟨(R u56 Z2833 56),(R Z6311 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3833,Z7071,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4113 u78 78),(R Z7217 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4941 u78 78) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1957,(R Z5508 u91 91),Z1957,Z1957⟩,⟨Z3246,Z6758,Z3246,Z3246⟩⟩,⟨⟨(R u71 Z364 71),(R Z4376 u100 100),Z7398,(R u71 Z364 71)⟩,⟨Z1182,(R Z5040 u78 78),Z1182,Z1182⟩,⟨(R Z2319 u46 46),Z5630,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3455,(R Z6851 u40 40),Z3455,Z3455⟩⟩,⟨⟨Z579,(R Z4618 u107 107),(R Z7578 u28 28),Z579⟩,⟨(R Z1496 u125 125),(R Z5287 u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2498,(R Z5788 u106 106),Z2498,Z2498⟩,⟨Z3670,(R Z6961 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z770,(R Z4811 u91 91),Z7732,Z770⟩,⟨(R u1 Z1674 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2936 57),Z6527,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3876,(R Z7097 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3975 u78 78),(R (R Z7132 u28 28) u40 40),(R u1 Z17 1)⟩,⟨Z809,(R (R Z4844 u100 100) u115 115),(R (R Z7763 u28 28) u44 44),Z809⟩,⟨Z1768,(R Z5430 u91 91),Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R Z6677 u40 40),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4262 u90 90),(R Z7255 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z4967 u78 78) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5540,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,(R Z6789 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4451 u115 115),(R (R Z7448 u28 28) u40 40),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5211 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5671 u100 100) u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3533,Z6884,Z3533,Z3533⟩⟩,⟨⟨Z609,Z4731,(R Z7607 u40 40),Z609⟩,⟨Z1579,(R Z5327 u90 90),Z1579,Z1579⟩,⟨Z2629,(R Z6011 u40 40),Z2629,Z2629⟩,⟨Z3739,(R Z7012 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4023,(R Z7158 u40 40),(R u65 Z34 65)⟩,⟨Z864,(R Z4874 u107 107),(R Z7799 u44 44),Z864⟩,⟨Z1834,(R (R Z5452 u91 91) u100 100),Z1834,Z1834⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6719,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),Z7290,(R u7 Z306 7)⟩,⟨Z1116,(R Z4990 u78 78),Z1116,Z1116⟩,⟨(R u57 Z2086 57),Z5571,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,Z6811,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4506 u100 100),Z7490,(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1361,(R Z5237 u106 106),Z1361,Z1361⟩,⟨Z2429,(R Z5709 u106 106),Z2429,Z2429⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4771,(R (R Z7647 u28 28) u40 40),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5347 u90 90) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u115 115) u120 120),Z6175,(R (R (R (R Z2717 u84 84) u100 100) u115 115) u120 120),(R (R (R (R Z2717 u84 84) u100 100) u115 115) u120 120)⟩,⟨Z3787,Z7054,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4075 u78 78) u100 100),(R Z7192 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z4926 u78 78),(R Z7848 u40 40),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1924,(R (R (R Z5476 u91 91) u107 107) u115 115),Z1924,Z1924⟩,⟨(R u126 Z3202 126),(R Z6743 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4336 u91 91) u107 107),(R Z7327 u40 40),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R Z5019 u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2287,Z5607,Z2287,Z2287⟩,⟨Z3430,(R Z6835 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4583 u106 106),(R (R Z7527 u28 28) u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5263 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z5753 u106 106) u107 107),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3642,(R Z6936 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4794 u90 90) u115 115),Z7709,(R u71 Z739 71)⟩,⟨Z1652,(R Z5371 u90 90),Z1652,Z1652⟩,⟨(R u117 Z2866 117),(R Z6411 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3858,(R Z7077 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4118 u78 78),(R Z7223 u44 44),(R u20 Z160 20)⟩,⟨Z1023,(R (R Z4945 u78 78) u90 90),Z1023,Z1023⟩,⟨Z1968,(R Z5512 u107 107),Z1968,Z1968⟩,⟨Z3257,Z6762,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),Z4391,Z7409,(R u71 Z368 71)⟩,⟨(R u20 Z1187 20),(R Z5056 u78 78),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2323,Z5637,Z2323,Z2323⟩,⟨Z3470,(R Z6858 u40 40),Z3470,Z3470⟩⟩,⟨⟨Z584,(R Z4631 u115 115),(R Z7584 u44 44),Z584⟩,⟨(R u126 Z1530 126),Z5296,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2502,(R Z5795 u107 107),Z2502,Z2502⟩,⟨Z3677,(R Z6966 u40 40),Z3677,Z3677⟩⟩,⟨⟨Z777,Z4815,(R Z7738 u28 28),Z777⟩,⟨(R u65 Z1694 65),(R Z5396 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2941 57),(R Z6543 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7102 u40 40),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u91 91),(R Z7136 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z4851,(R Z7768 u28 28),(R u1 Z819 1)⟩,⟨Z1779,(R (R Z5434 u91 91) u107 107),Z1779,Z1779⟩,⟨(R u57 Z3029 57),(R Z6689 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z268,(R Z4271 u90 90),Z7266,Z268⟩,⟨(R Z1097 u30 30),(R Z4971 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5544 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,Z6794,Z3337,Z3337⟩⟩,⟨⟨Z447,Z4466,Z7461,Z447⟩,⟨(R u57 Z1244 57),(R Z5215 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2404,(R (R Z5678 u100 100) u107 107),Z2404,Z2404⟩,⟨Z3566,Z6888,Z3566,Z3566⟩⟩,⟨⟨Z625,(R Z4737 u78 78),(R Z7614 u44 44),Z625⟩,⟨Z1588,(R (R Z5331 u90 90) u107 107),Z1588,Z1588⟩,⟨Z2637,Z6049,Z2637,Z2637⟩,⟨Z3757,(R Z7023 u44 44),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R Z7166 u40 40),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),Z4881,(R Z7809 u40 40),(R u114 Z909 114)⟩,⟨Z1871,(R Z5456 u91 91),Z1871,Z1871⟩,⟨Z3114,(R Z6727 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z319 71),(R Z4311 u90 90),Z7298,(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R (R Z4994 u78 78) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5587 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z6815,Z3386,Z3386⟩⟩,⟨⟨Z493,(R Z4515 u106 106),(R Z7497 u44 44),Z493⟩,⟨Z1367,(R Z5242 u115 115),Z1367,Z1367⟩,⟨Z2441,(R Z5718 u107 107),Z2441,Z2441⟩,⟨Z3611,Z6906,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),Z4776,(R (R Z7678 u40 40) u44 44),(R u7 Z707 7)⟩,⟨Z1633,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1633,Z1633⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6219 u44 44),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3824,Z7060,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4083 u78 78) u106 106),(R Z7197 u40 40),Z88⟩,⟨(R u20 Z974 20),(R Z4930 u78 78),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5483 u91 91) u115 115),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4350 u91 91) u115 115),Z7346,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5024 u78 78) u107 107) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R Z5612 u106 106) u115 115),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3443,(R Z6841 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z551,(R Z4591 u107 107),(R Z7547 u40 40),Z551⟩,⟨Z1478,(R Z5270 u106 106),Z1478,Z1478⟩,⟨Z2485,(R (R Z5763 u106 106) u115 115),Z2485,Z2485⟩,⟨Z3651,(R Z6942 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z4800 u91 91),(R Z7719 u44 44),(R u71 Z746 71)⟩,⟨Z1656,(R (R Z5375 u90 90) u106 106),Z1656,Z1656⟩,⟨(R u56 Z2885 56),(R Z6475 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3862,Z7082,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4199,(R Z7234 u44 44),(R Z189 u100 100)⟩,⟨(R Z1049 u53 53),(R (R Z4952 u78 78) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1975 u118 118),Z5519,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3261 u125 125),(R Z6774 u40 40),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z387,(R Z4422 u100 100),Z7416,Z387⟩,⟨Z1196,(R (R Z5196 u90 90) u100 100),Z1196,Z1196⟩,⟨Z2330,(R (R Z5653 u100 100) u106 106),Z2330,Z2330⟩,⟨Z3501,(R Z6865 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z588,(R Z4654 u115 115),(R Z7590 u28 28),Z588⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2506,(R (R Z5810 u107 107) u115 115),Z2506,Z2506⟩,⟨Z3712,(R Z6972 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z783,Z4819,(R Z7747 u28 28),Z783⟩,⟨(R Z1706 u113 113),(R (R Z5410 u90 90) u115 115),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 Z2945 57),(R Z6559 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,Z7107,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3911 u90 90),Z7121,(R u1 Z6 1)⟩,⟨Z802,(R Z4828 u106 106),(R Z7753 u28 28),Z802⟩,⟨Z1734,(R Z5420 u91 91),Z1734,Z1734⟩,⟨(R u121 Z2957 121),(R Z6633 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4235 u115 115),Z7246,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R (R (R Z4957 u78 78) u91 91) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),(R Z5524 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),Z6782,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4432 u106 106),Z7427,(R u65 Z415 65)⟩,⟨Z1210,(R Z5201 u90 90),Z1210,Z1210⟩,⟨(R Z2342 u125 125),(R Z5661 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,(R Z6875 u40 40),Z3519,Z3519⟩⟩,⟨⟨Z593,Z4672,(R Z7595 u28 28),Z593⟩,⟨Z1560,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1560,Z1560⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z5830 u115 115),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3719,Z6990,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4002 u100 100),(R Z7148 u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z4861 u106 106),Z7780,(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5442 u91 91),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3034 57),Z6711,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z289,(R (R Z4279 u90 90) u107 107),Z7275,Z289⟩,⟨Z1103,(R (R Z4979 u78 78) u100 100),Z1103,Z1103⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5554 u107 107) u115 115),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3353,(R Z6802 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z458,(R (R Z4478 u100 100) u107 107),Z7471,Z458⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5223 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2413,(R Z5686 u100 100),Z2413,Z2413⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4742 u78 78) u107 107),(R Z7627 u44 44),(R Z647 u78 78)⟩,⟨(R Z1601 u91 91),(R Z5339 u90 90),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6081 u40 40),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3762,Z7042,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u78 78) u90 90),Z7179,(R u1 Z44 1)⟩,⟨(R u20 Z922 20),(R Z4897 u115 115),(R Z7826 u40 40),(R u20 Z922 20)⟩,⟨(R u117 Z1900 117),(R (R Z5465 u91 91) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z3120 u122 122),Z6734,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4322 u91 91) u100 100),(R Z7303 u44 44),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5007 u78 78) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5596 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3413,(R Z6825 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z515,(R (R Z4554 u106 106) u107 107),Z7515,Z515⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5249 u100 100) u107 107),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2451,Z5730,Z2451,Z2451⟩,⟨Z3617,(R Z6922 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z719 7),(R Z4786 u90 90),(R (R Z7692 u28 28) u40 40),(R u7 Z719 7)⟩,⟨Z1640,(R (R Z5361 u90 90) u100 100),Z1640,Z1640⟩,⟨Z2825,(R Z6273 u40 40),Z2825,Z2825⟩,⟨Z3830,Z7066,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4095 u78 78),Z7204,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z4938 u78 78) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1952,(R Z5493 u91 91),Z1952,Z1952⟩,⟨(R Z3235 u64 64),(R Z6754 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4372,(R Z7378 u40 40),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5034 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5624 u107 107),Z2310,Z2310⟩,⟨Z3451,Z6848,Z3451,Z3451⟩⟩,⟨⟨Z575,(R (R Z4604 u107 107) u115 115),(R Z7563 u44 44),Z575⟩,⟨Z1487,(R (R Z5280 u107 107) u115 115),Z1487,Z1487⟩,⟨Z2493,(R Z5773 u106 106),Z2493,Z2493⟩,⟨Z3663,(R Z6954 u40 40),Z3663,Z3663⟩⟩,⟨⟨Z758,(R Z4805 u91 91),(R Z7728 u44 44),Z758⟩,⟨(R u1 Z1666 1),(R (R Z5383 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6517 u44 44),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,⟨Z3873,(R Z7091 u44 44),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3939 u107 107),(R Z7128 u28 28),(R u1 Z14 1)⟩,⟨(R Z806 u78 78),(R (R Z4839 u100 100) u106 106),(R (R Z7760 u28 28) u40 40),(R Z806 u78 78)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5424 u91 91),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6653 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4254 u90 90) u91 91),(R (R Z7252 u28 28) u40 40),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z4964 u78 78) u91 91),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z5531 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6786,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4439,Z7442,(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5208 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),(R (R Z5665 u100 100) u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,(R Z6879 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z597,(R Z4706 u115 115),Z7602,Z597⟩,⟨Z1569,(R (R (R Z5322 u90 90) u91 91) u115 115),Z1569,Z1569⟩,⟨Z2620,(R Z5846 u115 115),Z2620,Z2620⟩,⟨Z3735,Z7002,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u107 107),(R Z7154 u44 44),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4868 u107 107),(R Z7792 u44 44),(R u65 Z851 65)⟩,⟨Z1821,(R (R Z5446 u91 91) u100 100),Z1821,Z1821⟩,⟨(R (R Z3092 u44 44) u64 64),Z6716,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4294 u90 90) u115 115),(R Z7285 u40 40),(R Z297 u78 78)⟩,⟨Z1110,(R Z4984 u78 78),Z1110,Z1110⟩,⟨(R (R Z2081 u100 100) u120 120),Z5565,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z462,(R Z4487 u100 100),(R Z7481 u40 40),Z462⟩,⟨Z1353,Z5234,Z1353,Z1353⟩,⟨Z2425,(R (R Z5700 u100 100) u115 115),Z2425,Z2425⟩,⟨Z3591,(R Z6897 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z654,(R Z4750 u78 78),Z7632,Z654⟩,⟨(R Z1605 u91 91),(R (R Z5343 u90 90) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6127,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3773,(R Z7048 u40 40),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4071 u78 78),Z7185,(R u65 Z65 65)⟩,⟨Z943,(R Z4923 u78 78),(R (R Z7843 u40 40) u44 44),Z943⟩,⟨(R u117 Z1911 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6740,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4333 u91 91) u107 107),(R Z7322 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5013 u78 78) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u44 44),Z5600,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,Z6832,Z3425,Z3425⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4571 u106 106) u115 115),Z7521,(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5256 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5745 u115 115),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3632,(R Z6928 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4790 u90 90) u107 107),Z7703,(R u7 Z725 7)⟩,⟨Z1646,(R Z5365 u90 90),Z1646,Z1646⟩,⟨(R u56 Z2834 56),(R Z6329 u40 40),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3835,(R Z7072 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R Z4114 u78 78),Z7219,Z141⟩,⟨(R (R u20 Z994 20) u28 28),(R (R (R Z4942 u78 78) u90 90) u106 106),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1961,(R Z5509 u100 100),Z1961,Z1961⟩,⟨Z3247,(R Z6759 u40 40),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z365 71),Z4379,Z7400,(R u71 Z365 71)⟩,⟨(R u20 Z1183 20),(R Z5041 u78 78),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2320 u46 46),Z5631,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3456,(R Z6852 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z580,(R Z4619 u107 107),Z7581,Z580⟩,⟨(R Z1497 u125 125),Z5290,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2499,(R Z5789 u107 107),Z2499,Z2499⟩,⟨Z3672,Z6963,Z3672,Z3672⟩⟩,⟨⟨Z771,(R Z4812 u91 91),(R Z7734 u28 28),Z771⟩,⟨(R u1 Z1675 1),(R Z5390 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2937 57),(R Z6537 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3877,Z7099,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u78 78),(R (R Z7133 u28 28) u44 44),(R u1 Z18 1)⟩,⟨(R Z810 u78 78),(R Z4847 u100 100),(R (R Z7764 u28 28) u44 44),(R Z810 u78 78)⟩,⟨Z1770,(R (R Z5431 u91 91) u100 100),Z1770,Z1770⟩,⟨(R u57 Z3020 57),(R Z6681 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,(R Z4263 u90 90),Z7258,Z247⟩,⟨Z1082,(R Z4968 u78 78),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5541,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z6790,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4452 u115 115),(R (R Z7449 u28 28) u44 44),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5212 u91 91) u106 106),Z1235,Z1235⟩,⟨Z2401,(R (R Z5672 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3534,Z6885,Z3534,Z3534⟩⟩,⟨⟨Z615,(R Z4734 u78 78),(R Z7608 u44 44),Z615⟩,⟨Z1581,(R (R Z5328 u90 90) u100 100),Z1581,Z1581⟩,⟨Z2632,(R Z6013 u44 44),Z2632,Z2632⟩,⟨Z3741,(R Z7017 u40 40),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u115 115),Z7161,Z35⟩,⟨Z869,(R Z4875 u107 107),(R Z7803 u40 40),Z869⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5453 u91 91) u100 100),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z3105,Z6720,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z316 7),(R Z4307 u90 90),Z7293,(R u7 Z316 7)⟩,⟨Z1119,(R (R Z4991 u78 78) u100 100),Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z5579 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4508 u100 100),(R Z7491 u28 28),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1363 u28 28),(R Z5238 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2430,(R (R Z5712 u106 106) u115 115),Z2430,Z2430⟩,⟨Z3596,Z6903,Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4772 u100 100),(R Z7650 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u117 Z2761 117),(R Z6195 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3789,Z7055,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4078 u78 78),Z7193,(R u65 Z69 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z4927 u78 78) u106 106),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1931,(R (R Z5479 u91 91) u107 107),Z1931,Z1931⟩,⟨(R u126 Z3203 126),(R Z6744 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z4339 u91 91),(R Z7328 u44 44),Z334⟩,⟨(R u7 Z1149 7),(R (R Z5020 u78 78) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5608 u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3433,Z6837,Z3433,Z3433⟩⟩,⟨⟨Z546,(R Z4584 u106 106),(R Z7528 u28 28),Z546⟩,⟨Z1473,Z5266,Z1473,Z1473⟩,⟨Z2481,(R (R (R Z5756 u106 106) u107 107) u115 115),Z2481,Z2481⟩,⟨Z3644,Z6938,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z740 71),(R Z4797 u90 90),(R Z7713 u40 40),(R u71 Z740 71)⟩,⟨Z1653,(R Z5372 u90 90),Z1653,Z1653⟩,⟨(R (R Z2876 u115 115) u120 120),(R Z6431 u40 40),(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩,⟨Z3859,(R Z7078 u44 44),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4119 u78 78),Z7224,(R u20 Z161 20)⟩,⟨Z1024,(R (R (R Z4947 u78 78) u90 90) u115 115),Z1024,Z1024⟩,⟨(R Z1971 u118 118),Z5513,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3258 u125 125),Z6764,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4403 u115 115),Z7412,(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5193 u90 90) u91 91),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2325,(R Z5645 u115 115),Z2325,Z2325⟩,⟨Z3471,(R Z6859 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z585,Z4643,Z7586,Z585⟩,⟨(R u126 Z1535 126),Z5297,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2503,(R (R Z5797 u107 107) u115 115),Z2503,Z2503⟩,⟨Z3707,(R Z6967 u44 44),Z3707,Z3707⟩⟩,⟨⟨Z778,(R Z4816 u106 106),(R Z7739 u28 28),Z778⟩,⟨(R u65 Z1698 65),(R (R Z5398 u90 90) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2942 57),(R (R Z6549 u28 28) u40 40),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3881,(R Z7103 u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,Z7138,(R u65 Z22 65)⟩,⟨(R u1 Z821 1),(R Z4854 u115 115),(R Z7772 u44 44),(R u1 Z821 1)⟩,⟨Z1782,(R Z5435 u91 91),Z1782,Z1782⟩,⟨(R u57 Z3030 57),(R Z6691 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z269,(R (R Z4274 u90 90) u106 106),(R Z7267 u40 40),Z269⟩,⟨(R Z1098 u30 30),(R Z4972 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R (R Z5546 u106 106) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,Z6795,Z3339,Z3339⟩⟩,⟨⟨Z450,Z4467,(R Z7463 u40 40),Z450⟩,⟨(R u57 Z1248 57),(R (R Z5217 u91 91) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2405,(R (R Z5679 u100 100) u107 107),Z2405,Z2405⟩,⟨Z3568,Z6889,Z3568,Z3568⟩⟩,⟨⟨Z638,(R Z4738 u78 78),Z7616,Z638⟩,⟨Z1589,(R Z5332 u90 90),Z1589,Z1589⟩,⟨Z2638,Z6051,Z2638,Z2638⟩,⟨Z3758,(R (R Z7027 u40 40) u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4046,(R Z7167 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4882,(R Z7810 u40 40),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5459 u91 91) u115 115),Z1876,Z1876⟩,⟨Z3115,Z6728,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),(R Z4315 u91 91),Z7299,(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R (R Z4995 u78 78) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5588 u100 100) u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3388,Z6816,Z3388,Z3388⟩⟩,⟨⟨Z503,(R Z4519 u107 107),Z7499,Z503⟩,⟨Z1439,Z5245,Z1439,Z1439⟩,⟨Z2443,(R (R Z5720 u107 107) u115 115),Z2443,Z2443⟩,⟨Z3613,Z6909,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R Z4779 u115 115),(R Z7683 u44 44),(R u7 Z710 7)⟩,⟨Z1635,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1635,Z1635⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6247,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3826,Z7061,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4084 u78 78) u106 106),(R Z7198 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z4932 u78 78) u115 115),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5486 u91 91),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3231,Z6749,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z339 7),(R Z4362 u91 91),Z7351,(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5027 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5615 u106 106),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3445,(R (R Z6843 u28 28) u40 40),Z3445,Z3445⟩⟩,⟨⟨Z557,(R Z4594 u107 107),(R Z7548 u44 44),Z557⟩,⟨Z1479,(R (R Z5272 u106 106) u115 115),Z1479,Z1479⟩,⟨Z2487,(R Z5766 u106 106),Z2487,Z2487⟩,⟨Z3653,Z6943,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4801 u91 91) u100 100),Z7721,(R u71 Z748 71)⟩,⟨Z1657,(R (R (R Z5377 u90 90) u106 106) u115 115),Z1657,Z1657⟩,⟨(R u56 Z2891 56),(R Z6493 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3863,Z7083,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4203,(R Z7238 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1051,(R (R Z4953 u78 78) u91 91),Z1051,Z1051⟩,⟨(R Z1976 u118 118),Z5520,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3263 u125 125),(R Z6775 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4424 u100 100),(R Z7418 u40 40),(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),(R Z5197 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2332,(R (R Z5654 u100 100) u107 107),Z2332,Z2332⟩,⟨Z3503,Z6867,Z3503,Z3503⟩⟩,⟨⟨Z589,(R Z4655 u115 115),(R Z7591 u28 28),Z589⟩,⟨Z1554,(R (R Z5313 u90 90) u91 91),Z1554,Z1554⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z5816 u107 107),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3713,(R Z6982 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z790,(R Z4821 u115 115),(R (R Z7749 u28 28) u40 40),Z790⟩,⟨Z1712,(R (R Z5411 u90 90) u115 115),Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z6563 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3885,(R Z7114 u44 44),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3915 u91 91),(R Z7123 u40 40),(R u1 Z7 1)⟩,⟨Z803,Z4836,(R (R Z7754 u28 28) u40 40),Z803⟩,⟨(R Z1735 u50 50),(R (R Z5421 u91 91) u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2963 121),(R Z6635 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4246,(R Z7248 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R (R Z4958 u78 78) u91 91),Z1060,Z1060⟩,⟨(R u7 Z1995 7),(R Z5525 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z6783 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4434 u107 107),Z7436,(R u65 Z418 65)⟩,⟨Z1222,(R (R Z5203 u90 90) u115 115),Z1222,Z1222⟩,⟨(R Z2344 u125 125),(R Z5662 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,(R Z6876 u40 40),Z3521,Z3521⟩⟩,⟨⟨Z594,(R Z4702 u115 115),(R Z7596 u28 28),Z594⟩,⟨Z1563,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1563,Z1563⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z5831 u115 115),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3721,(R Z6994 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4010 u106 106),Z7149,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4863 u106 106) u115 115),Z7781,(R u65 Z843 65)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5443 u91 91) u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z3045 121),Z6713,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z292,(R Z4283 u90 90),Z7276,Z292⟩,⟨Z1105,(R (R Z4981 u78 78) u106 106),Z1105,Z1105⟩,⟨(R Z2078 u100 100),(R Z5557 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3355,Z6804,Z3355,Z3355⟩⟩,⟨⟨Z459,(R (R Z4480 u100 100) u107 107),Z7472,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5225 u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2415,(R (R Z5688 u100 100) u115 115),Z2415,Z2415⟩,⟨Z3575,Z6894,Z3575,Z3575⟩⟩,⟨⟨(R Z649 u78 78),(R Z4743 u78 78),(R Z7628 u44 44),(R Z649 u78 78)⟩,⟨(R Z1602 u91 91),(R (R Z5340 u90 90) u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u20 Z2675 20),(R Z6083 u40 40),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3763,(R Z7043 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4062 u78 78) u91 91),Z7180,(R u65 Z62 65)⟩,⟨(R u20 Z924 20),Z4903,(R Z7827 u44 44),(R u20 Z924 20)⟩,⟨Z1902,(R (R Z5466 u91 91) u106 106),Z1902,Z1902⟩,⟨(R Z3123 u122 122),Z6735,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4324 u91 91) u100 100),Z7313,(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5010 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,(R Z5597 u100 100),Z2200,Z2200⟩,⟨Z3415,(R Z6829 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z518,(R (R Z4555 u106 106) u107 107),(R Z7517 u40 40),Z518⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5250 u100 100),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2452 u107 107),(R Z5733 u115 115),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3618,Z6924,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4787 u90 90) u100 100),(R (R Z7693 u28 28) u44 44),(R u7 Z720 7)⟩,⟨Z1642,(R (R Z5362 u90 90) u100 100),Z1642,Z1642⟩,⟨(R u56 Z2830 56),(R Z6275 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3831,Z7068,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4102 u78 78) u115 115),(R Z7205 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z4939 u78 78) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1954,(R (R Z5501 u91 91) u115 115),Z1954,Z1954⟩,⟨Z3242,Z6756,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z362 71),(R Z4374 u100 100),(R (R Z7388 u40 40) u44 44),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5035 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u46 46),Z5625,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,Z6849,Z3452,Z3452⟩⟩,⟨⟨Z576,(R Z4614 u107 107),Z7566,Z576⟩,⟨Z1490,(R Z5283 u107 107),Z1490,Z1490⟩,⟨Z2495,(R (R Z5781 u106 106) u115 115),Z2495,Z2495⟩,⟨Z3665,Z6957,Z3665,Z3665⟩⟩,⟨⟨Z762,(R Z4806 u91 91),(R Z7729 u44 44),Z762⟩,⟨(R u1 Z1669 1),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6519 u44 44),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3874,Z7092,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R Z7129 u28 28),(R u1 Z15 1)⟩,⟨(R Z807 u78 78),(R (R Z4840 u100 100) u107 107),(R (R Z7761 u28 28) u40 40),(R Z807 u78 78)⟩,⟨Z1766,(R (R Z5426 u91 91) u115 115),Z1766,Z1766⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6655 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4255 u90 90) u91 91),(R (R Z7253 u28 28) u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z4965 u78 78) u91 91),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5532 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,Z6787,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z4443,(R Z7445 u28 28),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z5209 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2382 126),(R (R (R Z5667 u100 100) u106 106) u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3530,(R Z6880 u44 44),Z3530,Z3530⟩⟩,⟨⟨Z598,(R Z4707 u115 115),Z7603,Z598⟩,⟨Z1574,(R (R Z5325 u90 90) u91 91),Z1574,Z1574⟩,⟨Z2623,(R Z5868 u115 115),Z2623,Z2623⟩,⟨Z3737,Z7006,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4019,Z7155,(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4869 u107 107),Z7796,(R u65 Z854 65)⟩,⟨Z1822,(R (R Z5447 u91 91) u100 100),Z1822,Z1822⟩,⟨(R (R Z3093 u28 28) u64 64),Z6717,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4295 u90 90) u115 115),(R Z7287 u44 44),(R Z298 u78 78)⟩,⟨Z1113,(R (R Z4986 u78 78) u115 115),Z1113,Z1113⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5567 u115 115),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4494 u100 100) u115 115),(R Z7483 u44 44),(R (R Z487 u78 78) u90 90)⟩,⟨Z1355,(R Z5235 u100 100),Z1355,Z1355⟩,⟨Z2426,(R (R Z5701 u100 100) u115 115),Z2426,Z2426⟩,⟨Z3593,Z6898,Z3593,Z3593⟩⟩,⟨⟨Z657,(R Z4768 u90 90),(R Z7633 u28 28),Z657⟩,⟨Z1606,(R Z5344 u90 90),Z1606,Z1606⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6131 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3784,(R Z7049 u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4072 u78 78),Z7189,(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4924 u78 78),(R (R Z7844 u40 40) u44 44),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5473 u91 91) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z3181 62),Z6741,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4334 u91 91) u107 107),Z7324,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5014 u78 78) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),(R Z5603 u115 115),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4572 u106 106) u115 115),(R Z7524 u28 28),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5257 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5746 u115 115),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3633,Z6932,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z733 71),(R Z4791 u90 90),(R Z7707 u40 40),(R u71 Z733 71)⟩,⟨Z1649,(R Z5366 u90 90),Z1649,Z1649⟩,⟨(R Z2851 u53 53),(R Z6331 u40 40),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3837,Z7074,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4115 u78 78),Z7220,(R u20 Z157 20)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R (R Z4943 u78 78) u90 90) u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1963,Z5510,Z1963,Z1963⟩,⟨Z3254,(R Z6760 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z366 71),(R Z4383 u106 106),Z7404,(R u71 Z366 71)⟩,⟨Z1184,(R (R Z5049 u78 78) u115 115),Z1184,Z1184⟩,⟨Z2321,(R Z5633 u115 115),Z2321,Z2321⟩,⟨Z3458,Z6853,Z3458,Z3458⟩⟩,⟨⟨Z581,Z4623,Z7582,Z581⟩,⟨(R Z1498 u125 125),Z5291,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2500,(R (R Z5791 u107 107) u115 115),Z2500,Z2500⟩,⟨Z3674,Z6964,Z3674,Z3674⟩⟩,⟨⟨Z773,Z4813,(R (R Z7736 u28 28) u40 40),Z773⟩,⟨(R u65 Z1689 65),(R (R Z5392 u90 90) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2938 57),(R Z6539 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,Z7100,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u90 90),(R Z7134 u28 28),(R u65 Z19 65)⟩,⟨Z811,(R Z4848 u100 100),(R (R Z7765 u28 28) u44 44),Z811⟩,⟨Z1771,(R Z5432 u91 91),Z1771,Z1771⟩,⟨(R u57 Z3021 57),(R Z6683 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z262,(R (R Z4266 u90 90) u100 100),(R Z7261 u44 44),Z262⟩,⟨Z1088,(R (R Z4969 u78 78) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R Z5542 u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z6791,Z3333,Z3333⟩⟩,⟨⟨Z440,Z4462,(R Z7451 u28 28),Z440⟩,⟨(R u57 Z1239 57),(R (R Z5213 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R (R Z5673 u100 100) u107 107),Z2402,Z2402⟩,⟨Z3563,Z6886,Z3563,Z3563⟩⟩,⟨⟨Z620,(R (R Z4735 u78 78) u90 90),Z7609,Z620⟩,⟨Z1582,(R Z5329 u90 90),Z1582,Z1582⟩,⟨Z2634,(R Z6015 u44 44),Z2634,Z2634⟩,⟨Z3754,(R Z7018 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4031 u115 115),(R (R Z7163 u40 40) u44 44),(R u1 Z36 1)⟩,⟨(R u20 Z875 20),Z4876,(R Z7804 u44 44),(R u20 Z875 20)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5454 u91 91) u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3106,Z6725,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z317 7),(R Z4308 u90 90),Z7294,(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z4992 u78 78) u100 100) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),(R Z5580 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z6813 u40 40),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4510 u100 100),Z7494,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1364 u28 28),Z5239,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,(R Z5715 u106 106),Z2435,Z2435⟩,⟨Z3606,Z6904,Z3606,Z3606⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4774 u106 106),(R Z7668 u40 40),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5351 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6213 u40 40),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3822,Z7057,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4079 u78 78),Z7194,(R u65 Z70 65)⟩,⟨(R u20 Z971 20),(R (R Z4928 u78 78) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1934,(R (R Z5480 u91 91) u107 107),Z1934,Z1934⟩,⟨(R u126 Z3209 126),Z6745,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4342 u91 91),Z7330,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z5021 u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5609 u106 106),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3437,Z6838,Z3437,Z3437⟩⟩,⟨⟨Z547,(R Z4586 u106 106),(R Z7529 u28 28),Z547⟩,⟨Z1475,(R (R Z5268 u106 106) u107 107),Z1475,Z1475⟩,⟨Z2482,(R (R Z5759 u106 106) u107 107),Z2482,Z2482⟩,⟨Z3645,Z6939,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R Z4798 u90 90),(R Z7714 u44 44),(R u71 Z742 71)⟩,⟨Z1654,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1654,Z1654⟩,⟨(R u56 Z2879 56),(R Z6435 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3860,Z7079,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z163,(R Z4191 u90 90),Z7225,Z163⟩,⟨Z1044,(R (R Z4950 u78 78) u90 90),Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z5514,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3259 u125 125),Z6766,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4415,(R Z7413 u28 28),(R u71 Z370 71)⟩,⟨(R u20 Z1193 20),(R Z5194 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2326,(R Z5646 u115 115),Z2326,Z2326⟩,⟨Z3472,Z6860,Z3472,Z3472⟩⟩,⟨⟨Z586,Z4644,(R Z7588 u28 28),Z586⟩,⟨(R u126 Z1541 126),(R Z5305 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2504,(R Z5800 u107 107),Z2504,Z2504⟩,⟨Z3708,Z6968,Z3708,Z3708⟩⟩,⟨⟨Z779,(R Z4817 u107 107),(R (R Z7743 u28 28) u40 40),Z779⟩,⟨(R u65 Z1700 65),(R Z5401 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2943 57),(R (R Z6551 u28 28) u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3882,Z7104,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R Z7141 u44 44),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),Z4857,Z7773,(R u1 Z823 1)⟩,⟨Z1787,(R Z5436 u91 91),Z1787,Z1787⟩,⟨(R u57 Z3031 57),(R Z6695 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,(R (R Z4275 u90 90) u106 106),(R Z7268 u44 44),Z270⟩,⟨(R Z1100 u30 30),(R (R Z4974 u78 78) u115 115),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5549 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z6796 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z452,Z4468,Z7465,Z452⟩,⟨(R u121 Z1279 121),(R Z5220 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2406,(R Z5680 u100 100),Z2406,Z2406⟩,⟨Z3569,Z6890,Z3569,Z3569⟩⟩,⟨⟨Z641,(R (R Z4739 u78 78) u100 100),(R (R Z7623 u40 40) u44 44),Z641⟩,⟨Z1594,(R Z5333 u90 90),Z1594,Z1594⟩,⟨Z2666,Z6057,Z2666,Z2666⟩,⟨Z3759,(R Z7029 u40 40),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4055 u78 78),(R Z7168 u44 44),(R u1 Z41 1)⟩,⟨(R u20 Z918 20),(R Z4884 u115 115),(R Z7813 u44 44),(R u20 Z918 20)⟩,⟨Z1893,(R Z5462 u91 91),Z1893,Z1893⟩,⟨Z3117,Z6731,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),(R Z4318 u91 91),Z7300,(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z4997 u78 78) u100 100) u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5589 u100 100) u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3390,Z6818,Z3390,Z3390⟩⟩,⟨⟨Z509,Z4523,(R Z7502 u28 28),Z509⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5246,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R Z2448 u107 107),(R Z5723 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3614,(R Z6912 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R Z7688 u28 28),(R u7 Z713 7)⟩,⟨Z1637,(R (R Z5355 u90 90) u100 100),Z1637,Z1637⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6255 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,Z7062,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4086 u78 78) u107 107),Z7199,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),(R Z4935 u78 78),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1949 u46 46),(R Z5487 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3232 u64 64),Z6750,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4366 u91 91),(R (R Z7357 u28 28) u40 40),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5028 u78 78) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5616 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3446,(R (R Z6844 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4595 u107 107),(R (R Z7557 u40 40) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1481,(R Z5275 u106 106),Z1481,Z1481⟩,⟨Z2488,(R Z5767 u106 106),Z2488,Z2488⟩,⟨Z3654,Z6946,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z749 71),(R Z4802 u91 91),(R (R Z7723 u40 40) u44 44),(R u71 Z749 71)⟩,⟨Z1658,(R (R Z5380 u90 90) u106 106),Z1658,Z1658⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6495 u28 28),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3864,Z7084,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4215 u106 106),Z7240,(R (R Z191 u84 84) u100 100)⟩,⟨(R u117 Z1053 117),(R (R (R Z4954 u78 78) u91 91) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z5521 u100 100),Z1977,Z1977⟩,⟨(R u126 Z3291 126),Z6779,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4427,(R Z7419 u44 44),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5198 u90 90) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2334,(R Z5655 u100 100),Z2334,Z2334⟩,⟨Z3505,(R Z6869 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z590,(R Z4656 u115 115),(R (R Z7592 u28 28) u40 40),Z590⟩,⟨Z1555,(R (R Z5314 u90 90) u91 91),Z1555,Z1555⟩,⟨(R u114 Z2602 114),(R Z5818 u115 115),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3715,Z6984,Z3715,Z3715⟩⟩,⟨⟨Z791,Z4824,(R (R Z7750 u28 28) u44 44),Z791⟩,⟨Z1713,(R Z5417 u90 90),Z1713,Z1713⟩,⟨(R u57 Z2947 57),(R Z6581 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3886,Z7115,Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38770 ok38770)
