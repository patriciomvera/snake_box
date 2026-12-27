import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33614 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85770967367708) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1035953265466703912) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 101165002031112) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 7969930269934786052116) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 102260353220619) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 9150449851752004452406) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 101166210138120) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 1044949472826228758) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1035953265466703883) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 1026926274868330560) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 5903624713299868942348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3506477) (lf 8191327236412815376420) (lf 3506477) (lf 3506477))) (node (node (lf 51129237020685) (lf 9150611967044938924060) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 108859503460360) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 8191029990041315360788) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342687) (lf 7674737355146901635140) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138823) (lf 105562176487464) (lf 1138823) (lf 1138823)) (node (lf 15302172834) (lf 102260353220660) (lf 15302172834) (lf 15302172834)) (node (lf 1663051) (lf 101165136265224) (lf 1663051) (lf 1663051)) (node (lf 958517) (lf 7674566193072293806102) (lf 958517) (lf 958517))) (node (node (lf 1187979) (lf 1116998268757737483) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1116992771199778870) (lf 12819226791) (lf 12819226791)) (node (lf 44535523156041) (lf 882802288551657480) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326221) (lf 1044925284241145888) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 981870486713860124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 1117004865827602504) (lf 16644513974) (lf 16644513974)) (node (lf 12913148743045081579550) (lf 5903633720499123699724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 7305793449980110340134) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 864791188308672552) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 855760903269236748) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288199) (lf 828750302298767380) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441009) (lf 1071984267951456326) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1409392645) (lf 102258474123275) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 125351037042740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 855768595756695560) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 7231871356900223533078) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 136347495497739) (lf 1140957193) (lf 1140957193)) (node (lf 105564995960976) (lf 1026922976333332538) (lf 105564995960976) (lf 105564995960976)) (node (lf 14564352197) (lf 909831583300042760) (lf 14564352197) (lf 14564352197)) (node (lf 3244315) (lf 7969876233336327274528) (lf 3244315) (lf 3244315))) (node (node (lf 1261056276323024916) (lf 7527091322972686172188) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 855787295844155546) (lf 1026932871938097228) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140752388292816) (lf 7305631306099873546252) (lf 140752388292816) (lf 140752388292816)) (node (lf 3227975) (lf 7674728336952530599984) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 1116994970222805032) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 101166210834470) (lf 13624713411) (lf 13624713411)) (node (lf 16040960171) (lf 7305658332095684329492) (lf 16040960171) (lf 16040960171)) (lf 3219847))) (node (node (node (lf 1237127) (lf 9060728884) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 1117012562409111604) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886871693) (lf 936836688792256520) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007675) (lf 972878684648833046) (lf 1007675) (lf 1007675))) (node (node (lf 936845490254913676) (lf 119855827861590) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1387172460461703188) (lf 9150611983537613340730) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151174) (lf 1071965570347876360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 7969759141945038684196) (lf 3211559) (lf 3211559))) (node (node (lf 120409073885339) (lf 85767678918684) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1117018059967332438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859779) (lf 7969885229540465754124) (lf 1859779) (lf 1859779)) (node (lf 3539277) (lf 936857586492899398) (lf 3539277) (lf 3539277))) (node (node (lf 106113677910173) (lf 8456306728) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369609413) (lf 765688905285599240) (lf 15369609413) (lf 15369609413)) (node (lf 7449927727) (lf 7305766418486741418004) (lf 7449927727) (lf 7449927727)) (lf 105562176487435)))) (node (node (node (node (lf 155659) (lf 1026906483658555399) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 126452293746728) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 909808493555515400) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 1044953870738587668) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 1116994971229945914) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 981884780365283382) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 972868784883023880) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 7010483408616565243930) (lf 3449251) (lf 3449251))) (node (node (lf 3556941843) (lf 1117019159478976523) (lf 3556941843) (lf 3556941843)) (node (lf 135802505322663) (lf 8412697187890150195264) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 6493920523659648335884) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424565) (lf 7305703377987562766374) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 100059182432296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222913568) (lf 15570214920) (lf 175926222913568) (lf 175926222913568)) (node (lf 56631493189671) (lf 6125012668180596998164) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 7969930296323065118788) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 112159514787880) (lf 1204363) (lf 1204363)) (node (lf 15302172804) (lf 102263037575220) (lf 15302172804) (lf 15302172804)) (node (lf 12175256455500821782538) (lf 909809593067159560) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121147479) (lf 8781370837496880168982) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 9060401224) (lf 1695889) (lf 1695889)) (node (lf 3288719401) (lf 981884782781349942) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 999895880608120840) (lf 5436448785) (lf 5436448785)) (node (lf 3260687) (lf 7231916398394055458848) (lf 3260687) (lf 3260687))) (node (node (lf 100066162565254) (lf 85770363011100) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638576050203) (lf 126450683002952) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 828744804203675660) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 981884780365135912) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7121298999747529801888) (lf 936825696562053132) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 7674566191972782178324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359091) (lf 1044957173300052048) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630683653) (lf 4832264203) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 981896874993221684) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 936833390257324040) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307144792) (lf 7305676347593705472022) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214731785) (lf 8456306699) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 8043699252721969889338) (lf 3691421747) (lf 3691421747)) (node (lf 14497235140) (lf 127556100014088) (lf 14497235140) (lf 14497235140)) (node (lf 3375389) (lf 7969885240535582031904) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 9150404801462079504412) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 8412697194487219961932) (lf 12685107357) (lf 12685107357)) (node (lf 140751985574048) (lf 7969732107153134878732) (lf 140751985574048) (lf 140751985574048)) (node (lf 3424585) (lf 8191246178216592326704) (lf 3424585) (lf 3424585))) (node (node (lf 10671579287) (lf 105558888153128) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 891809491094913072) (lf 14161600707) (lf 14161600707)) (node (lf 16040681643) (lf 7453250299084138692628) (lf 16040681643) (lf 16040681643)) (lf 3441021))) (node (node (node (lf 2751602697) (lf 100064886849590) (lf 2751602697) (lf 2751602697)) (node (lf 837765199679471754) (lf 125352782102580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 1071944679626637320) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 7305766419586253045782) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 126450683002891) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 918839882200711232) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 127556905418760) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 7453277329477995986980) (lf 3326247) (lf 3326247))) (node (node (lf 8043618172539944263818) (lf 1116978477548503068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 136347898544214) (lf 106115691405487) (lf 106115691405487)) (node (lf 1603345245797105732) (lf 5903633724897170210836) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342673) (lf 936859785516154954) (lf 3342673) (lf 3342673))) (node (node (lf 10805813393) (lf 1035940071326973992) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878448541828) (lf 891789696731021320) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911055) (lf 1044939577087213588) (lf 16040911055) (lf 16040911055)) (lf 9060728843)))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 548883) (lf 548883)) (node (lf 3557072931) (lf 100061329932340) (lf 3557072931) (lf 3557072931)) (node (lf 44535120453641) (lf 127553281097736) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 7305604289999667413014) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 918839886160166976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 100064014434358) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 101166478606344) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 972878684917268506) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 136348771008632) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 9150611986836148224064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 7305577262904345001996) (lf 6241869901) (lf 6241869901)) (node (lf 3359031) (lf 882806693175001126) (lf 3359031) (lf 3359031))) (node (node (lf 103914654638235) (lf 112155286732840) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 675616918174089228) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 7010456383720266088468) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424615) (lf 1044953873959813188) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597587) (lf 125351036780555) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 981890277923356724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 127553415331848) (lf 13758980291) (lf 13758980291)) (node (lf 8523800631) (lf 828752501456273430) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 125351037042695) (lf 1302663) (lf 1302663)) (node (lf 401449) (lf 9150620988537844842550) (lf 401449) (lf 401449)) (node (lf 114912791199888) (lf 108863999754248) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211543) (lf 882806692772347936) (lf 3211543) (lf 3211543))) (node (node (lf 5972877333) (lf 85766739230748) (lf 5972877333) (lf 5972877333)) (node (lf 11585104749883086422042) (lf 1035947767908483144) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967054497) (lf 7969669056758351577100) (lf 14967054497) (lf 14967054497)) (node (lf 3473729) (lf 855785096081817648) (lf 3473729) (lf 3473729))) (node (node (lf 4228128799) (lf 100064014286888) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 675621316220600340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 6125057704176870785044) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 9060401204) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508196) (lf 112158642372660) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12248998395249496195084) (lf 738678302235164680) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835801273) (lf 7305703369191469744150) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5436088337) (lf 981896874993221643) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 1026922976333447226) (lf 3959873587) (lf 3959873587)) (node (lf 14497120404) (lf 972885277557686280) (lf 14497120404) (lf 14497120404)) (node (lf 3522845) (lf 1044949473497317408) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 8412553052910864777244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 9150621000632472748108) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 7969786150348663422988) (lf 6913024067) (lf 6913024067)) (node (lf 3195211) (lf 936853188446388286) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 1116998268757737512) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1071953476190060592) (lf 1613893) (lf 1613893)) (node (lf 130857723052202) (lf 7674638249566820237332) (lf 130857723052202) (lf 130857723052202)) (lf 3359103))) (node (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 3288637453) (lf 837769592020877366) (lf 3288637453) (lf 3288637453)) (node (lf 1062962225558880396) (lf 882795691481792520) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 14093884496544902529118) (lf 7969876227838769135638) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3422773267) (lf 9060728918) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 1035933474257174592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040025) (lf 1071971067906097160) (lf 2040025) (lf 2040025)) (node (lf 3457321) (lf 972878685588357156) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 981870486714236956) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 1035947769519194202) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474425541) (lf 6493929535256949604372) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 999913478834339920) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 125351037157416) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 127552744161288) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696963152) (lf 7453376399873705295892) (lf 24696963152) (lf 24696963152)) (lf 819740897712504843)))) (node (node (node (node (lf 1138821) (lf 100059182333963) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1116992771199516724) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 738672804676943880) (lf 48933166948361) (lf 48933166948361)) (node (lf 1728691) (lf 6493974572352735019030) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 105562445103168) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 918834387998048310) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 972870983906312200) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 1044953871141240858) (lf 3178765) (lf 3178765))) (node (node (lf 5838659603) (lf 864776894657396764) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184567) (lf 1116998269160849472) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 972878685722574886) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 126450682724392) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 792710508083281932) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643239) (lf 8191048004439824875540) (lf 128108608643239) (lf 128108608643239)) (node (lf 3309935) (lf 1044949476047454278) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 9060728872) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 105561572507700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 747682203089190920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 8191093041535610290198) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 126452897726536) (lf 1695903) (lf 1695903)) (node (lf 4362477585) (lf 8043645209526441345082) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 122058139484168) (lf 1728707) (lf 1728707)) (node (lf 3326231) (lf 127555698163744) (lf 3326231) (lf 3326231))) (node (node (lf 2214764553) (lf 1035913683047710748) (lf 2214764553) (lf 2214764553)) (node (lf 105015911211163) (lf 125352782102600) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248755921) (lf 7453178237092054122508) (lf 17248755921) (lf 17248755921)) (node (lf 3227973) (lf 127555698294832) (lf 3227973) (lf 3227973))) (node (node (lf 6375596059) (lf 102260353220648) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 765696607303057434) (lf 5033746499) (lf 5033746499)) (node (lf 15638249700) (lf 7674584206371291693076) (lf 15638249700) (lf 15638249700)) (lf 3473785))) (node (node (node (lf 73735) (lf 126450682724363) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 136347495612468) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 855771894291628040) (lf 114912724082885) (lf 114912724082885)) (node (lf 1121531562716496056) (lf 855785094336987158) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14026940557) (lf 1117004865827602443) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8412697184591615311930) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 936857579513495560) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277089) (lf 828753601907441700) (lf 3277089) (lf 3277089))) (node (node (lf 102815008792731) (lf 864776896133988380) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 1035947767908483158) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 936849886958714892) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 909834889216999492) (lf 3391821) (lf 3391821))) (node (node (lf 2214846493) (lf 119852807815208) (lf 2214846493) (lf 2214846493)) (node (lf 11953940561512599404548) (lf 693631310173929480) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941709) (lf 936849887495585812) (lf 1941709) (lf 1941709)) (lf 3473791))) (node (node (node (lf 614411) (lf 102263641669690) (lf 614411) (lf 614411)) (node (lf 164929563033612) (lf 864791188845625398) (lf 164929563033612) (lf 164929563033612)) (node (lf 5436465223) (lf 999889283538255880) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 7969885235038023893014) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161191059) (lf 1117012562409111559) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8043699256020504772672) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 127558247759880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375405) (lf 7969876235535350530084) (lf 3375405) (lf 3375405))) (node (node (lf 51129237069837) (lf 8412697168098940895260) (lf 51129237069837) (lf 51129237069837)) (node (lf 864796144299327646) (lf 1117019159881777254) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474179749) (lf 7305586274501646270484) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539291) (lf 127558248497246) (lf 3539291) (lf 3539291))) (node (node (lf 6644097059) (lf 1026940568519524392) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 738671705165299720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958547) (lf 1044943975133790228) (lf 958547) (lf 958547)) (lf 864776894657298443))))) (node (node (node (node (node (lf 286725) (lf 85767678558219) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 855765297221763080) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007715) (lf 8191291198819703324692) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 102263910219834) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 864791192469504054) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 882796790993436680) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 1044953870872805398) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1035933474257289280) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 6051198665889813790732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 1044957170347261988) (lf 3522861) (lf 3522861))) (node (node (lf 10477894764999764770828) (lf 1026906485403975708) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356162593) (lf 108859906113544) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070777794724) (lf 1044917586854330388) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3514795) (lf 7969885260326791331908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 105557411561483) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 981886979388424244) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 855766396733407240) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 100064014549046) (lf 16040452263) (lf 16040452263)) (node (lf 5436465229) (lf 891809487940616200) (lf 5436465229) (lf 5436465229)) (node (lf 3162383) (lf 828753601639006240) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 1026906483658653724) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 112158642372680) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 6051207673089068548108) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211583) (lf 7674728331454972461094) (lf 3211583) (lf 3211583))) (node (node (lf 846764701413228692) (lf 100060390408232) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197695665) (lf 891789700288266252) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457393) (lf 1044953874362466378) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 102263909990452) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 126450682888244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 882790193923571720) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693419988264583256) (lf 7305658333195195957270) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 136348770959432) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 1035930175722291258) (lf 105564995960976) (lf 105564995960976)) (node (lf 14564352149) (lf 936853181466918920) (lf 14564352149) (lf 14564352149)) (node (lf 3277083) (lf 8191237162221244547104) (lf 3277083) (lf 3277083))) (node (node (lf 1261056275651919880) (lf 819740899860201500) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 846779546229620890) (lf 1035940071327055948) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122060287901856) (lf 7969714092754625363980) (lf 122060287901856) (lf 122060287901856)) (node (lf 3260743) (lf 7969876242132420296752) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 102263037575208) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 909820591472197674) (lf 14161584323) (lf 14161584323)) (node (lf 15906660523) (lf 7674593213570546450452) (lf 15906660523) (lf 15906660523)) (lf 3375485))) (node (node (node (lf 1368199) (lf 8456142859) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 119855223881780) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 972865486348091400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007709) (lf 999900282413105174) (lf 1007709) (lf 1007709))) (node (node (lf 1204243) (lf 119856096297046) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1026922978078392378) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511432038939215151126) (lf 936859778536783880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 828759099465662500) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 981870486714122268) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 125352782102614) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859747) (lf 7969930265536739541004) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 972886383511928902) (lf 3178833) (lf 3178833))) (node (node (lf 10805829789) (lf 112155958018088) (lf 10805829789) (lf 10805829789)) (node (lf 13758931077) (lf 792710503452475400) (lf 13758931077) (lf 13758931077)) (node (lf 8523735119) (lf 7453340371076686266388) (lf 8523735119) (lf 8523735119)) (lf 112159246352395)))) (node (node (node (node (lf 286731) (lf 1026906483658555403) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 136347898544168) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 936830091722391560) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 1044957169273520148) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 1116994970222805003) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1026920777310076982) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 999890383049900040) (lf 14027448523) (lf 14027448523)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023))) (node (node (lf 3557007381) (lf 1117019160754192486) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322647) (lf 8486484164185122619456) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 828743704692031500) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473717) (lf 7969786164642314584102) (lf 3473717) (lf 3473717))) (node (node (lf 10478164982626875768844) (lf 102258474123304) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421881) (lf 15570264072) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 6272586620770541846548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 8191291225207982391364) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 9060401192) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 105557948629044) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 936831191234035720) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 6125057705276382412822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 5771952139) (lf 1302667) (lf 1302667)) (node (lf 401455) (lf 8486529194683838267446) (lf 401455) (lf 401455)) (node (lf 12396576851988690042896) (lf 127555160375304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293455) (lf 7305703374689027883040) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 819740897712701468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909034) (lf 136347495612488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610177917086) (lf 7231799293808627335180) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375425) (lf 7969930279830390702118) (lf 3375425) (lf 3375425))) (node (node (lf 1302559) (lf 1026920777309929512) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 972854493581082636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8781695141208057757862) (lf 7969714097152671875092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391859) (lf 1044957173836922968) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 9328721972) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 1026932871938015284) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140365) (lf 972862187813158920) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905775456441) (lf 7969759134248457289750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473609) (lf 9329164360) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 8412634134196832010298) (lf 3959857203) (lf 3959857203)) (node (lf 14497235092) (lf 891820483057057800) (lf 14497235092) (lf 14497235092)) (node (lf 3391773) (lf 8191246169420499304480) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 837755297430192156) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 9150566957436944203852) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 1044925282898968588) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 1044943977012838448) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 981890277923356712) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 891809491497566256) (lf 15235342531) (lf 15235342531)) (node (lf 15235375275) (lf 7674611227969055965204) (lf 15235375275) (lf 15235375275)) (lf 3473789))) (node (node (node (lf 4899086345) (lf 918834388602028086) (lf 4899086345) (lf 4899086345)) (node (lf 3288686629) (lf 1117019159478976564) (lf 3288686629) (lf 3288686629)) (node (lf 1062963875027697860) (lf 765702099425329160) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941693) (lf 7969849206241004863510) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 126453166162006) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 105558888218688) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 972891874627551240) (lf 5973401673) (lf 5973401673)) (node (lf 3375401) (lf 7674638258362913259556) (lf 3375401) (lf 3375401))) (node (node (lf 8043618171440365453450) (lf 85770363273244) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 9150612001129799385178) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603345245797105700) (lf 6051207677487115059220) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359063) (lf 972888582535184458) (lf 3359063) (lf 3359063))) (node (node (lf 12953329821) (lf 1117004865827602472) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 909804095508938760) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023)) (lf 85771235426332)))) (node (node (node (node (lf 548899) (lf 85770362912779) (lf 548899) (lf 548899)) (node (lf 6778298403) (lf 981884780365135924) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964745) (lf 1071938082556772360) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 7969687076654419230742) (lf 2023603) (lf 2023603))) (node (node (lf 918813498284261508) (lf 918839882200645643) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 8043699250522946633782) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 882798990016725000) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 127555698114586) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 85765396955164) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 1026926276613275712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 7453151215494289850380) (lf 6241869853) (lf 6241869853)) (node (lf 3408183) (lf 891813892429758502) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 5771788328) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 693631316280950796) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012120989734) (lf 7305604288900155785236) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457383) (lf 1044946177512521798) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597603) (lf 126450682626059) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1026926274868150324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 1071939182068416520) (lf 14698520779) (lf 14698520779)) (node (lf 7986798679) (lf 7305649325995941199894) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 125353386082376) (lf 1433735) (lf 1433735)) (node (lf 532529) (lf 1116992771602710582) (lf 532529) (lf 532529)) (node (lf 1728595) (lf 111063023042568) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 891813892027105312) (lf 3227927) (lf 3227927))) (node (node (lf 2214780937) (lf 918820090991247388) (lf 2214780937) (lf 2214780937)) (node (lf 105016045559979) (lf 1117012562409111624) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248805073) (lf 6272586616372495335436) (lf 17248805073) (lf 17248805073)) (node (lf 3522881) (lf 882806693846089776) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 864793387331960872) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 693635714730115092) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 6493992585651732906004) (lf 136904835916005) (lf 136904835916005)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 9328836660) (lf 13221666949) (lf 13221666949)) (node (lf 1333088032240467976) (lf 119852807929908) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12249052440094493458444) (lf 747685501624123400) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1153058410315186392) (lf 7674638250666331865110) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5436219409) (lf 1026932871938015243) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 1035930175722405946) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 999906875724562440) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 1044953871543894048) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 9150422815860589019164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 1035940072937799756) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 882806691430170636) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 972881985465417790) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 105561572507688) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 122058139672670) (lf 55530505183301) (lf 55530505183301)) (node (lf 129757540335786) (lf 7969786154746709934100) (lf 129757540335786) (lf 129757540335786)) (lf 3383707))) (node (node (node (lf 106507) (lf 1035927976698888203) (lf 106507) (lf 106507)) (node (lf 164929965735972) (lf 8043618185729653817398) (lf 164929965735972) (lf 164929965735972)) (node (lf 1062963875027648652) (lf 891802890870751240) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 14093884496544902529086) (lf 8191237156723686408214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10134659219) (lf 8456421387) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1116998268757803072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 999917870841004040) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 127555698196516) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236557) (lf 1026906483659030556) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 1117012562812010586) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909316706469) (lf 828744804740546580) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 127557308973136) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 126450683002920) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 675621309442588680) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696963120) (lf 7674737328758622568468) (lf 24696963120) (lf 24696963120)) (lf 819740903416971292)))) (node (node (node (node (lf 1204357) (lf 100064886702120) (lf 1204357) (lf 1204357)) (node (lf 3557072901) (lf 100064014286900) (lf 3557072901) (lf 3557072901)) (node (lf 48933703852041) (lf 747680004065902600) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255098540210) (lf 828750302432985110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647185) (lf 981890277923356683) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 981884780365398070) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 999892582073188360) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 828752502127362080) (lf 3195149) (lf 3195149))) (node (node (lf 3691241495) (lf 85766739132444) (lf 3691241495) (lf 3691241495)) (node (lf 12886417590) (lf 112155958018120) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451415) (lf 1044916486805815308) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638229) (lf 136347495333928) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 792710508485935116) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726957799) (lf 1044919785877618708) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342703) (lf 8191327255104513048646) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 9329164328) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427555) (lf 112155286896692) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 765696601867108360) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 1044925283570057238) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 126450682888203) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 9150449853951027707962) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 15570763784) (lf 1728659) (lf 1728659)) (node (lf 3408153) (lf 1044939577892519968) (lf 3408153) (lf 3408153))) (node (node (lf 5972959253) (lf 1116978477548339228) (lf 5972959253) (lf 5972959253)) (node (lf 102816351084699) (lf 1117019159478976584) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564335777) (lf 6051252709085342334988) (lf 14564335777) (lf 14564335777)) (node (lf 3342661) (lf 1071957878195994672) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 981886979388424232) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 909811795379175450) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 7969732111551181389844) (lf 136355080093924) (lf 136355080093924)) (lf 3506553))) (node (node (node (lf 188423) (lf 136348502523956) (lf 188423) (lf 188423)) (node (lf 3154468899) (lf 8456421428) (lf 3154468899) (lf 3154468899)) (node (lf 114912724082829) (lf 882793492458504200) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058409375531192) (lf 882806692101259286) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 9150566947541339553850) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 972886377069330440) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293473) (lf 7305658340891777351716) (lf 3293473) (lf 3293473))) (node (node (lf 120407194837147) (lf 8043645193033766928412) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 1117012562409111638) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 972878683977744396) (lf 1892579) (lf 1892579)) (node (lf 3440973) (lf 936856486981271620) (lf 3440973) (lf 3440973))) (node (node (lf 4362346525) (lf 125351037042728) (lf 4362346525) (lf 4362346525)) (node (lf 13758931139) (lf 720652908340805640) (lf 13758931139) (lf 13758931139)) (node (lf 15906676941) (lf 972878684514615316) (lf 15906676941) (lf 15906676941)) (lf 3506559))) (node (node (node (lf 1155211) (lf 102259413696523) (lf 1155211) (lf 1155211)) (node (lf 164929965686796) (lf 7527136373262611120182) (lf 164929965686796) (lf 164929965686796)) (node (lf 6376005711) (lf 127554354970632) (lf 6376005711) (lf 6376005711)) (node (lf 2105537) (lf 8191246163922941165590) (lf 2105537) (lf 2105537))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8412634137495366893632) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 130857453862920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391789) (lf 7674737337554715590692) (lf 3391789) (lf 3391789))) (node (node (lf 18143888187405) (lf 8486484144393913319452) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 81371712356360) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307497435301) (lf 7453160227091591118868) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 7674737351848366751806) (lf 3162463) (lf 3162463))) (node (node (lf 11208532131) (lf 1035947767908483112) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 747678904554258440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958515) (lf 7674755343157132083220) (lf 958515) (lf 958515)) (lf 85766739034119))))) (node (node (node (node (node (lf 548869) (lf 85771235803164) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 125352782102568) (lf 12013854883) (lf 12013854883)) (node (lf 126457663250566) (lf 882786895388639240) (lf 126457663250566) (lf 126457663250566)) (node (lf 1007667) (lf 1044949472692011028) (lf 1007667) (lf 1007667))) (node (node (lf 5167521805) (lf 1026922976333217803) (lf 5167521805) (lf 5167521805)) (node (lf 7449485359) (lf 918834384642572342) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 891803990382395400) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 8781623039076013375510) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 1117018059967332363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1116998268757917760) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 6124985642184786214924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 828755801064947750) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875818004) (lf 9150620974244193681436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028272) (lf 118755108257800) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 8781325800401094754324) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 8191246189211708604484) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 9060286504) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1035930175722176564) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 882787994900283400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 8191075027137100775446) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 105561572507659) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8412697182392592056374) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 936845484885409800) (lf 5436465225) (lf 5436465225)) (node (lf 3211535) (lf 7969741125347505913888) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 1035913683047612444) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 119852807929928) (lf 16644571321) (lf 16644571321)) (node (lf 12913288357382309134366) (lf 6272568601973985820684) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277119) (lf 7969876236634862157862) (lf 3277119) (lf 3277119))) (node (node (lf 846764701413228684) (lf 918834384642424872) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695649) (lf 909804098797781004) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726941383) (lf 7231844334202947633172) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 8191327260602071187536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 105557411659787) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 136347495497780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688525) (lf 891797393312530440) (lf 51132458688525) (lf 51132458688525)) (node (lf 206716307161204) (lf 7969741119849947774998) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473613) (lf 8456306695) (lf 3288473613) (lf 3288473613)) (node (lf 12886352016) (lf 1116994970222919738) (lf 12886352016) (lf 12886352016)) (node (lf 14161584277) (lf 972881979022753800) (lf 14161584277) (lf 14161584277)) (node (lf 3293467) (lf 1044942876427452448) (lf 3293467) (lf 3293467))) (node (node (lf 1261056276323024904) (lf 8043600157037493141532) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 855786745484361882) (lf 1117004865827684428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752388292768) (lf 6493992581253686394892) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 105557948629032) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 101166881873968) (lf 15235326147) (lf 15235326147)) (node (lf 15906463915) (lf 7969741118750436147220) (lf 15906463915) (lf 15906463915)) (lf 3391869))) (node (node (node (lf 1630343) (lf 837769595577647158) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 1035953265466703924) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 999887084514967560) (lf 114912724033677) (lf 114912724033677)) (node (lf 208915397509212) (lf 127555698081814) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1543675923) (lf 125353386082390) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 9150620990736868098106) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038939215052822) (lf 972888576092618760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260711) (lf 7231916400593078714404) (lf 3260711) (lf 3260711))) (node (node (lf 6862900449933387776138) (lf 1026906483658915868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 1117019159478976598) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 8191327223218675843084) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 999907981276201030) (lf 3211601) (lf 3211601))) (node (node (lf 12953329823) (lf 981896874993221672) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 101164465094664) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523735087) (lf 7969849205141493235732) (lf 8523735087) (lf 8523735087)) (lf 9060401163)))) (node (node (node (node (lf 548875) (lf 1035913683047514123) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 100060390408244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 972858889278226440) (lf 40136939708425) (lf 40136939708425)) (node (lf 111830139851395718072385586) (lf 828747003898052630) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112710479093893) (lf 102263037575179) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1035927976699035702) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 127554489204744) (lf 14027448519) (lf 14027448519)) (node (lf 3514795) (lf 891813891624452122) (lf 3514795) (lf 3514795))) (node (node (lf 10182836931262867980292) (lf 126452293746699) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 9150566950839874437184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 7010429357724455305228) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506485) (lf 1044931881713664038) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397525) (lf 105557411659816) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 666609718516678668) (lf 106115691421873) (lf 106115691421873)) (node (lf 65427854647335) (lf 6493947549655459119124) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539301) (lf 1044949475913236548) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 119852807553035) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 918839882200645684) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 972859988789870600) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800679) (lf 6272631657866327261206) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 119855827861576) (lf 1433739) (lf 1433739)) (node (lf 3288719401) (lf 9150611981338590085174) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 104465953177608) (lf 14027448525) (lf 14027448525)) (node (lf 3326223) (lf 7969786161343779700768) (lf 3326223) (lf 3326223))) (node (node (lf 2214780949) (lf 837755296490618908) (lf 2214780949) (lf 2214780949)) (node (lf 11585104751532957909018) (lf 8456421448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967054545) (lf 7305586270103599759372) (lf 14967054545) (lf 14967054545)) (node (lf 3408193) (lf 1044953871946547238) (lf 3408193) (lf 3408193))) (node (node (lf 2214846491) (lf 1035927976698888232) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 999876090942701580) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 8191075026037589147668) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473779))) (node (node (node (lf 11074117765) (lf 112159246352436) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1035940071326974004) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458639373) (lf 999883785980035080) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303956185273) (lf 828759098526138390) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5435957257) (lf 112159246434380) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 9150503897146556252218) (lf 3557187619) (lf 3557187619)) (node (lf 118761350267028) (lf 909834881834975240) (lf 118761350267028) (lf 118761350267028)) (node (lf 3440925) (lf 1044943975939096608) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565801365660) (lf 9150611993433217990732) (lf 105565801365660) (lf 105565801365660)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 7969930285327948841008) (lf 3490121) (lf 3490121))) (node (node (lf 14966579355) (lf 1026926274868150312) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 972874284387729456) (lf 14161633475) (lf 14161633475)) (node (lf 130857723248842) (lf 7969759133148945661972) (lf 130857723248842) (lf 130857723248842)) (lf 3506557))) (node (node (node (lf 4899282953) (lf 100064618528822) (lf 4899282953) (lf 4899282953)) (node (lf 3288686605) (lf 136347898544180) (lf 3288686605) (lf 3288686605)) (node (lf 936861435992506508) (lf 792723697592205320) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17181802684) (lf 7305793441184017317910) (lf 17181802684) (lf 17181802684))) (node (node (lf 3422740499) (lf 136348502523990) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 981890277923422272) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 999913472794427400) (lf 8120901719) (lf 8120901719)) (node (lf 3408169) (lf 7969786163542802956324) (lf 3408169) (lf 3408169))) (node (node (lf 8043618172539877081226) (lf 8412634117704157593628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 1026940570264436826) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604253569890156580) (lf 6124994653782087483412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 127556906319946) (lf 3424599) (lf 3424599))) (node (node (lf 12953329809) (lf 112158642372648) (lf 12953329809) (lf 12953329809)) (node (lf 47833655337027) (lf 936825693675814920) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407076245678) (lf 7453367392674450538516) (lf 131407076245678) (lf 131407076245678)) (lf 85765396856843)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3489988619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557105701) (lf 1026920777309929524) (lf 3557105701) (lf 3557105701)) (node (lf 48933703852101) (lf 693636807732150280) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859795) (lf 6051252714582900473878) (lf 1859795) (lf 1859795))) (node (node (lf 918820095555379338) (lf 105562176667712) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702695) (lf 8412634131997808754742) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 891806189405683720) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 7969885237237047148570) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 819740897712603164) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9150620994035402981440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 7674512144379207122956) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 909828290939273254) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186389) (lf 119852807651368) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744825) (lf 693631316683603980) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777123) (lf 7674539170375017906196) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260783) (lf 7969930297422576746566) (lf 3260783) (lf 3260783)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1035933474257109044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 720660604922314760) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 7674584207470803320854) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 125351037042699) (lf 1695879) (lf 1695879)) (node (lf 401425) (lf 864793387868880954) (lf 401425) (lf 401425)) (node (lf 6107619411) (lf 114361557975048) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 936849888300892192) (lf 3277079) (lf 3277079))) (node (node (lf 5972959255) (lf 981870486713958428) (lf 5972959255) (lf 5972959255)) (node (lf 103916399583387) (lf 119855223881800) (lf 103916399583387) (lf 103916399583387)) (node (lf 14966988961) (lf 828747003226963980) (lf 14966988961) (lf 14966988961)) (node (lf 3547567) (lf 891813893100847152) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 102259413696552) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 936830094205911060) (lf 4765294659) (lf 4765294659)) (node (lf 136355080093924) (lf 828752501322055700) (lf 136355080093924) (lf 136355080093924)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 119856096297012) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732508168) (lf 125351037157428) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12249052438445024641036) (lf 792721498568917000) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1153058410315186360) (lf 7969786155846221561878) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805715085) (lf 1035940071326973963) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1116994970223034426) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 127556502716424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 8781623044573571514400) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 864776895194464284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1117004866230616140) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876195) (lf 891813890684928012) (lf 1876195) (lf 1876195)) (node (lf 3260747) (lf 1071961177267748926) (lf 3260747) (lf 3260747))) (node (node (lf 8191210140627843104918) (lf 112155286896680) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953832472922519257092) (lf 666609712007053320) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130857051963562) (lf 882806691967041556) (lf 130857051963562) (lf 130857051963562)) (lf 3408255))) (node (node (node (lf 221195) (lf 1116992772206690358) (lf 221195) (lf 221195)) (node (lf 1351106279309082636) (lf 8412553067204515938358) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 1695823) (lf 936838887815544840) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902398014) (lf 1044942875756363798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094675) (lf 1026940568519524363) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 105561572573248) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 127557845057544) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195179) (lf 1071957877390688292) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521691) (lf 1035913683047989276) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084410014100092207262) (lf 9150621013826612281444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307766132933) (lf 7010438369321756573716) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440987) (lf 999917876880851032) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 136347495612456) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 693635708220506120) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317522141232) (lf 7969885233938512265236) (lf 202317522141232) (lf 202317522141232)) (lf 837755296490422283)))) (node (node (node (node (lf 1335429) (lf 102258474024971) (lf 1335429) (lf 1335429)) (node (lf 6778429477) (lf 864793387331960884) (lf 6778429477) (lf 6778429477)) (node (lf 12101460473106039095364) (lf 765694402843820040) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 991349) (lf 7231844335302459260950) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 1026926274868150283) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 127554757672968) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 7969732118148251156512) (lf 3244301) (lf 3244301))) (node (node (lf 5838725143) (lf 918820090991149084) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261814) (lf 1026932871938015304) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451359) (lf 8781316788803793485836) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 127555698212902) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638221) (lf 8456142888) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 101164465954828) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 6051252713483388846100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375473) (lf 1044953874094030918) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483101701) (lf 100064886702132) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 5771952180) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 792718200033984520) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 6494001593950499291158) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574581133446) (lf 126453166161992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12886352046) (lf 918836583665827898) (lf 12886352046) (lf 12886352046)) (node (lf 14698569923) (lf 130854232637448) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 7305793446681575456800) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 85770363109404) (lf 5972860937) (lf 5972860937)) (node (lf 855787295844221098) (lf 126452293746760) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248755873) (lf 828750301761896460) (lf 17248755873) (lf 17248755873)) (node (lf 3162439) (lf 7305766433879904206896) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 1026922976333217832) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 792723702625468452) (lf 6644359235) (lf 6644359235)) (node (lf 16644907238) (lf 6494001592850987663380) (lf 16644907238) (lf 16644907238)) (lf 3539321))) (node (node (node (lf 319495) (lf 136347495333899) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1026940568519524404) (lf 3959808043) (lf 3959808043)) (node (lf 130305886871749) (lf 891800691847462920) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040507) (lf 891813891356016662) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 112159246762060) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 981886981804605498) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641372183) (lf 999907975236206600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326241) (lf 7969741127546529169444) (lf 3326241) (lf 3326241))) (node (node (lf 102814874558611) (lf 8412580074508629049372) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705583) (lf 119855223881814) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007363) (lf 1071957875780075532) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 972885284000301124) (lf 3457357) (lf 3457357))) (node (node (lf 4362346513) (lf 126450682888232) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311491) (lf 738667307118723080) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 1269899) (lf 918836587625283642) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 864791189785149494) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 765703198936973320) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 1044943975268007958) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 9150503900445091135552) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357895706) (lf 5534689831825006821388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440941) (lf 7969885242734605287460) (lf 3440941) (lf 3440941))) (node (node (lf 51129505521685) (lf 9150566931048665137180) (lf 51129505521685) (lf 51129505521685)) (node (lf 864796144030826654) (lf 81372115009544) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040516) (lf 7674521155976508391444) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277151) (lf 7969885257028256448574) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 1117012562409111592) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 765693303332175880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007735) (lf 8191264177221939052564) (lf 1007735) (lf 1007735)) (lf 85770967253020))))) (node (node (node (node (node (lf 548871) (lf 981870486713761803) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 1117019159478976552) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 891794094777597960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 8191327227616722354196) (lf 811091) (lf 811091))) (node (node (lf 5167620109) (lf 1035930175722176523) (lf 5167620109) (lf 5167620109)) (node (lf 3154468903) (lf 100061330079798) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 936839987327189000) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 828750302701420570) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 125352782102539) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 105561572687936) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 828759099599880230) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875817996) (lf 1116978477951549468) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 118755510910984) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808365607) (lf 6051225691885624573972) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391845) (lf 1044943978355015748) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 9328721960) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 1116994970222805044) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 891795194289242120) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 1044923084546768918) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 5771952135) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9150566945342316298294) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 972874282441244680) (lf 5436448841) (lf 5436448841)) (node (lf 3244303) (lf 7305676353091263610912) (lf 3244303) (lf 3244303))) (node (node (lf 100065692762246) (lf 1116978477548240924) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 125351037157448) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 6493929530858903093260) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 7674737338654227218470) (lf 3309887) (lf 3309887))) (node (node (lf 846763051944411276) (lf 100061329932328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197630113) (lf 936825696159399948) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 7305631310497920057364) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539313) (lf 1044953874765119568) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483200005) (lf 9060286516) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8456306740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 909811792090447880) (lf 51132727140421) (lf 51132727140421)) (node (lf 1693419988264583256) (lf 6494019608349008805910) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957261) (lf 9060728904) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 102263037689914) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 999903577189629960) (lf 14564237461) (lf 14564237461)) (node (lf 3326235) (lf 7674737335355692335136) (lf 3326235) (lf 3326235))) (node (node (lf 1261056276323008520) (lf 8412535038512355262492) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12953559227) (lf 112158642454604) (lf 12953559227) (lf 12953559227)) (node (lf 140752388227232) (lf 828752500785184780) (lf 140752388227232) (lf 140752388227232)) (node (lf 3342663) (lf 7969885249331675054128) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 918839882200645672) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 101166881923120) (lf 13624729795) (lf 13624729795)) (node (lf 16040878251) (lf 6494019607249497178132) (lf 16040878251) (lf 16040878251)) (lf 3416479))) (node (node (node (lf 4899020805) (lf 100064618414134) (lf 4899020805) (lf 4899020805)) (node (lf 12550758563) (lf 1117018059967332404) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 127554086502408) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 1071957876451164182) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 125351037157387) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1116994970625966138) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 999910174259494920) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7305703376888051138596) (lf 3309863) (lf 3309863))) (node (node (lf 8043492070650799079562) (lf 1035913683047874588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 126452293746774) (lf 106115691405495) (lf 106115691405495)) (node (lf 55531981545509) (lf 5682272796012252938260) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 127556637884486) (lf 3244369) (lf 3244369))) (node (node (lf 106113677893777) (lf 1026932871938015272) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369543813) (lf 882782497342062600) (lf 15369543813) (lf 15369543813)) (node (lf 13503584176538181550126) (lf 8191210134026410508308) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 136348502523915)))) (node (node (node (node (lf 286739) (lf 1116978477548142599) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 918834384642424884) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 999880487445102600) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 7231817313704694988822) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 105562176553024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 1116992771199664182) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 792726996127137800) (lf 14966989007) (lf 14966989007)) (node (lf 3547567) (lf 936849887898239002) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 136347898544139) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 981890280339488832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 7231790286609372577804) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522869) (lf 855785095410728998) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397517) (lf 4832264232) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 666609718919331852) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208400242012121219142) (lf 828747003763834900) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359079) (lf 8191327254005001420868) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 119856096297000) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 105558888153140) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893214411) (lf 999881586956746760) (lf 13893214411) (lf 13893214411)) (node (lf 8523800663) (lf 6493992586751244533782) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 119852807815179) (lf 1695883) (lf 1695883)) (node (lf 4362477609) (lf 1026920779055136822) (lf 4362477609) (lf 4362477609)) (node (lf 14027432081) (lf 107764488110088) (lf 14027432081) (lf 14027432081)) (node (lf 3227925) (lf 855785095008075808) (lf 3227925) (lf 3227925))) (node (node (lf 1543675913) (lf 864776894657495068) (lf 1543675913) (lf 1543675913)) (node (lf 11585104751532957843482) (lf 1026940568519524424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248805081) (lf 7674521151578461880332) (lf 17248805081) (lf 17248805081)) (node (lf 3440961) (lf 7969786166841337839658) (lf 3440961) (lf 3440961))) (node (node (lf 2214846487) (lf 1116992771199516712) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 1071933685383413772) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266164902) (lf 1044923084412551188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 112155286732811) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1117004865827602484) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249052440094493458500) (lf 127553683800072) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 141303956054201) (lf 7231916392896497319958) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288604689) (lf 112155958018059) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 981886979388653626) (lf 3557187603) (lf 3557187603)) (node (lf 14094467220) (lf 936856480001851400) (lf 14094467220) (lf 14094467220)) (node (lf 3490077) (lf 7969930276531855818784) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1026932873683042380) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 7969759128750899150860) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 8191327243009885143088) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 1035933474257109032) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 127555160940592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130857723248810) (lf 7305703368091958116372) (lf 130857723248810) (lf 130857723248810)) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 981884783653765174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2885984269) (lf 837769591081353270) (lf 2885984269) (lf 2885984269)) (node (lf 1062963875027697804) (lf 101166075904008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438225983) (lf 7674728322658879438870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 136347495612427) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 1026926274868215872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 127557308121096) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 1044931881579446308) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 9150621008329054142554) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603345245796859940) (lf 6272568606372032331796) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490135) (lf 972891881070067792) (lf 3490135) (lf 3490135))) (node (node (lf 864779649745649808) (lf 119852807929896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56629748359235) (lf 972854491231649800) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449747505) (lf 7674728321559367811092) (lf 7449747505) (lf 7449747505)) (lf 85771235524636)))) (node (node (node (node (lf 1106053) (lf 9328558120) (lf 1106053) (lf 1106053)) (node (lf 6778331173) (lf 1035927976698888244) (lf 6778331173) (lf 6778331173)) (node (lf 44535120437257) (lf 720658405899026440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 6125039690877872898070) (lf 1859763) (lf 1859763))) (node (node (lf 918820095354028164) (lf 105558888153099) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 909820588183601160) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 1044943975536443418) (lf 3227913) (lf 3227913))) (node (node (lf 3691175955) (lf 837755296490520604) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1035933475868033088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 936849888703545382) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186381) (lf 125351036878888) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691323553) (lf 738667312957390860) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 7969687075554907602964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3285391) (lf 8191291226307494019142) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 136347495235595) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 1116998268757737524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 738675003700232200) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 7969732112650693017622) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 125353654517832) (lf 1433759) (lf 1433759)) (node (lf 4362477609) (lf 864793388808405050) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 118759604551688) (lf 1794259) (lf 1794259)) (node (lf 3293463) (lf 972878685319921696) (lf 3293463) (lf 3293463))) (node (node (lf 5972877321) (lf 1026906483658752028) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 1117018059967332424) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248805025) (lf 7010456379322219577356) (lf 17248805025) (lf 17248805025)) (node (lf 3195205) (lf 972878686393663536) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 918836583665713192) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 936830094608564244) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093924) (lf 7305649324896429572116) (lf 136355080093924) (lf 136355080093924)) (lf 3449251))) (node (node (node (lf 1105927) (lf 125351036878859) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 126450683002932) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12249052440094493409292) (lf 101165807435784) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153058410315055288) (lf 8191147084731138834454) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11879456909) (lf 1117004866834595916) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 102263037804602) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 909835981346619400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 1044957170078826528) (lf 3244321) (lf 3244321))) (node (node (lf 87421711769747) (lf 7527136358968959959068) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956079) (lf 1026940568519524438) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 909828289194442764) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 5771952168) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 675616911396012040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941733) (lf 891813891221798932) (lf 1941733) (lf 1941733)) (lf 3441023))) (node (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 164929965735948) (lf 9150422830154240180278) (lf 164929965735948) (lf 164929965735948)) (node (lf 5436465227) (lf 972867685371379720) (lf 5436465227) (lf 5436465227)) (node (lf 2105593) (lf 7674737329858134196246) (lf 2105593) (lf 2105593))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 918839882871832640) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 1071975465952673800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7305793448880598712356) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 1116978477548617756) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 1117018060370149476) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 130307766132901) (lf 7231799298206673846292) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490139) (lf 127557845844056) (lf 3490139) (lf 3490139))) (node (node (lf 3422871587) (lf 8456421416) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 720657306387382280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 24696717360) (lf 8191246162823429537812) (lf 24696717360) (lf 24696717360)) (lf 837755301926486044)))) (node (node (node (node (lf 1597573) (lf 102263909990440) (lf 1597573) (lf 1597573)) (node (lf 11074289796) (lf 102259413696564) (lf 11074289796) (lf 11074289796)) (node (lf 12101460473106039078920) (lf 792716001010696200) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 958565) (lf 7305631311597431685142) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1035927976699150390) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 101166881308680) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 8191093047033168429088) (lf 3260685) (lf 3260685))) (node (node (lf 5838921751) (lf 85767678656540) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 1035940071326974024) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 5682272791614206427148) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473723) (lf 1071957877524906022) (lf 3473723) (lf 3473723))) (node (node (lf 103914386137229) (lf 837769590141796392) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 855760902866583564) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408241) (lf 1044957172628963398) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 102263641554996) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 119852807815220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140427) (lf 101165404733448) (lf 51132727140427) (lf 51132727140427)) (node (lf 136356019617974) (lf 828753600967917590) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1187857) (lf 136348502523976) (lf 1187857) (lf 1187857)) (node (lf 11879694480) (lf 102260353335354) (lf 11879694480) (lf 11879694480)) (node (lf 14698569875) (lf 891817184522125320) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 7674728328156437577760) (lf 3195163) (lf 3195163))) (node (node (lf 5972959241) (lf 819740898920677404) (lf 5972959241) (lf 5972959241)) (node (lf 855787295844221082) (lf 136347898544200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17248690337) (lf 7010483400919983849484) (lf 17248690337) (lf 17248690337)) (node (lf 3211591) (lf 7305793455477668479024) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 1035930175722176552) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 101166210785318) (lf 13356277955) (lf 13356277955)) (node (lf 16644907236) (lf 828753600833699860) (lf 16644907236) (lf 16644907236)) (lf 3187075))) (node (node (node (lf 581639) (lf 136348770959412) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 1035947767908483124) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112713566560397) (lf 909815090625380360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007707) (lf 936849887629803542) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 112158642372619) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 8486529196882861523002) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 65426780905495) (lf 127556636950536) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 1044926384021225508) (lf 3162407) (lf 3162407))) (node (node (lf 120407060603027) (lf 9150449837458353291292) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 1035953265466703958) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 7305793435686459179020) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 127556503666756) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976808796176) (lf 136347495497768) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369543875) (lf 747674506507681800) (lf 15369543875) (lf 15369543875)) (node (lf 8523735143) (lf 127555698065428) (lf 8523735143) (lf 8523735143)) (lf 9060024331))) (node (node (node (lf 1400971) (lf 918836587893719098) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 792724797103849480) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7969930271034297679894) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 119855223881739) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 981890277923536960) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 5682263784414951669772) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457325) (lf 7969930278730879074340) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521677) (lf 981870489130188828) (lf 51129505521677) (lf 51129505521677)) (node (lf 860289795624386718) (lf 12349038600) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1062977070778040484) (lf 7969669061156398088212) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3318163) (lf 7969930293024530235454) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 119855223881768) (lf 12013838499) (lf 12013838499)) (node (lf 113263053914246) (lf 792714901499052040) (lf 113263053914246) (lf 113263053914246)) (node (lf 974947) (lf 1044946174157078548) (lf 974947) (lf 974947)) (lf 85771235688476))))))
set_option maxRecDepth 524288 in
private def p33614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f40b2416b80fa05aa201c0650805101603284049fdb0f1c7f64fb180c63ec288ec5db0cd9048e0308122a23701d40738171029d44662b08034a22f1c2c37fc7a50dfd4456233853ea227070c09450cd8af20fa228cc51b0a3243341b2440780ca101a888c1c70a551c9e06e84b0875f1dfc39343a9875e19a41d447578e521d5a373c49108dd1a0e00a86830dcd443e07a8034a21b070c05e510b814a02a429546a9893216c204fc6a9013d442606f9107891e02f2882c2990585440e03b906aa2031cf434950ff80b201e434290dca1fb1e9c39a8733071143ee35f873ea1f3018c2d184048d4b027c3a886a4a1ef0ee42154237846e027a828c28720a143d639f87518f821d42879c07f052602f2878c063052a02f2877c417095543960db807521c943b605490eb81760afa874c48f0a55439e24e852aa1cb03ac871c2eb20d5438605482c2a1bb11dc02c83b921b9437e02c90dd88220fe2353c09f0d4e1a5c03746ad8d5a027a86dc66f06c9436605280b7057d435e1ee85808d471a8c04f50d58cde0e0c27b8b0ea1a708a411950cda19a027a868c651063d1eae3e387ab0c19433e1a9899ea0d301440894237a0d208da866c6a90e4b1e5c392505d802a027c82e867e8def1dfc37b50cb87220c92864c0f3218d049e0308126a18f01840e88124a183018407990c08e731ebc39c50c581e6414a861c0612183070c09247478e521d1a85fc391058542f602690bb83fa087a85cc6a5013d417e194809f20be053a7f0c09f09563f8435150b7a14e0e22840c05121011b9605b86e4a16b426412886f10f71426630e9098a1670abc1c450b186a60e1238dc7c70e3542be3288324a15b1da439486a087ff019424683bf07fd42ae06b82baa1530a5416150a78f6a1cba341c77f0d05429614a823ea1471914850c6650f661f1c3e2509f87c2160284ec70b0de31e94378504fa09e077a84dc06101e6049a84cc6250c89425e3ea87738f8e1dca84ac5b30afd424e2ee85a8a1230adc1c247b58f6e1ed2355c6ab013d423e3b787830fb54236310812d05c140c631082cb05c11c668188718a11707ac1d6508985960b7a843c1cb06fd4216168835b0659413606a904c8fa31f4c3e8903ca1071874165832d0e321f4c3d88644a10307ec10f507b8c4241ea829c061039e414a83dc2cb20f541fe0fa858b04711b8e3d786e2a0fb073c17d81288d2f1ebc34b412980c204a2835c05b013e41ac090507b85be081c19650798fa61c6283bc62105be40ec322469b8f821a6a33ad0430ce91a4634887d1205541d67dd87848deb1f0437a5069a0d21b8a838c1eb0761419e02e90708dbf06b40b98687813e022435187bf0d311a163a3809f0d0e1ab233ec6df0dce19f434286930e8a419a839c6a7013d419e833806e8e831ebc3a0507183ea08ca837c3b909ba0ff2836c081091602f2359c7af0d6541ae35990698f5e1a9a833c00507f1413603d819920991b0e3cb86c2a0af415c36f50658f7e1b7a35fc7c10d7d418e24a852a8e7b1efc39e5061813e417e35f905d8f821a9282dc39706f51d5636187970ea9413e04f904f0da505a603e8168a0b30dfc14b83b08dcb029415d412381e6048a35ac6b50f2e1b9282bc7bf0d25415634286e6a0a70bec09142298dce027c34286aa8443088400e8228a0a307d4118504f8f7e1a8a826c04b011d1e8e2f9868b8d161e8a825c6250ce63ef67de8642a09301941df8402a08f007c019821ea08b19cc821c7d10d221f0e3e1866482db01f40b65027893214aa7dfc6251f7d0de624c854086ef0de405b83768e2f02e41bd468f8d1e1c5a103d0270e31081610282070c35406e1a5901aa083047c616503f811611ca81ec625205540ee3d987078f8e1c1a344c7b50d121cbc1c250398c660fcc2705037896e132a81ac63b0cf20c6432b5033840200d2818c6910e5540be3188674a05b1cac388c7d30e2140ae32e86748e131c241c386890e5d40a63e890278fa61c12812c2e11fdf19947f787088d7b047c178468d8d1a1af2811c06d09d630b23b8c7d30ee140860f58548a03f1a2438a82f08ed71f4c3b5501d8f6e1c2280dc1e70116069280cc11f09c5405e14e8268a02b0ae40ee8388a027176c1f0846aa02313c433b8652a01f1764219846aa01b197433885f10fa21f4c3ce500b8c620d54177500983fe07f41a1500783fa09a2802c0f70225400e0798112a00319dc32d4fff822600bc1124ffd881e337a7fdc06507fd3fe63a18ff78f2e1ad2200c4010b2f165c2d0861a9feb02bc05a80349fe7187c2b78ff18cca1e247f7c7b70f9108060ff82010c353fb6032849307fd3fae24e80bc8cb318e432c477b8f7e1dea7f4c5bf0b7218e430d4fe781b60b027f2c0db1fc70e841614fe18f7e1d8a7efc2990bd914fe29f866c9fbb14cc3364fdb8cf619b27eac08107823f527ecc48d1faf01941df84009fab116424584389fa712341ff4fd18cca0e143e287c70e593f3e1a5866c9f9b13e433287710fa61f0a7e5c20304d13f2630e86450ad63f1e3d987878f8e1e1a7e2c2731f87199437f87a50f953f0607c810303453efe32286731f7b1ec47ddc7d30fa1191e30e862909da191a7dcc10302cd3ede30e862b0c8d3ed625c84bb00693ece15985f69f63080c14d82469f5f0acc13946438c3a190a7d6c3f30839) (ReplayFast.packedGroup 6 0x5840d351ff896e47c61f084cea3cf19ec2a051cf921a18948f3864523f6203428a88d5240a23dc25b810700ea01cc03b87b30f621b2c37d8fbb030617648f8866d04ee10cc90288f7121a1894284850f0a2e14a407a902b02ca0e0c8e751f180e6041c03a86cb030619ec0ed889ea3cf481447b84b7020e2434312885923fe221c1a481610a16145c47486470f661ec43838fbb23ce47c48155205820e243403a807910b248043d987070ee60b8430592038a02146c47452018c8e23a28ffd1cb23fb1c7480e9030a3f724348fcc6250c3a197485151f78f6a19128fac5550b99472e03a8077239547ce0f583aaa3cf0b1c8f351f1869e0cfa8f7c4330a1147b636787c8a3d701d403c84b3096e13fc47b51e98c4a190a8f0d1e105c1479e1708858a3cb0f442b451e38ab2155c01a51e18c02190a8efc4b70a1147760b091db896e142a8ecd0a7070d475e0f481e3017947561598276a3a71d843818278a3a30d1c33651cf868e227a8e6c349110d472e42c91c985960cc28e3d0a10c85421e14e8339210d471602e87450e824154839800b0465470e03d80d50179470600d821e8c1b16443c9860ca37f0ca41b251bd80a20892880c3f9220201ba883c1c701ba441a7fcc05b09ba1f147fc8120a377156c2e6436185060e0c35583af06c146e68db8f4708323cfa8dbc40d08263d0a8dac1c901f605928d9c5051f7146c614b82bea35f03d40e0818d02c945862eb9160a35b05940b481030a1146ae15f91a9817612c28d3c53d0cd9469605282bea347073c09251a181be0afa88cc5632231467e279852aa33b12dc28743cb87960f2430d505f80ee0a2482f5057a0ae08ca8cdc04f09a10e9e1d3839f0cd9466682b8230a32f037c161519588f61a8a8c9c061039e02f28c8c79b231f00bc089518d873619b28c5c2e7025146262ec85d2a05b40b41c251878bb23f3a8c2c5550af945e61bd837d069245e28c1c299057d4436030910ca30302dc0f7517f81be12c28bec397052e3f9a8bdc329036e053a8bcc2d3068545de1c89175852e0b0a8b9c36b017945c614b81d322113fae0e98feaa2df17b48b6c55b0ba545ae1da83f6a2d304948b3c0311ff544f624e913ca2cb12642034feb854a3faa8b1c499080945862aa85d2a2bf0efc8aec4991ff5456e165832aa2b31124044515785ce0dd28aac3e9006608928a9c2df0e0e1cb41c251518af2453e32885bea29b143c295514b814e02941bd51498b0a16f21cac3950cd9451e1df8ffaa28b00cc1f451438d461ab4349874700de450600283f6a27f13740905009a012087a89ec2a50bd944ee36981dea273009410f43c58a2a0f1289bc32706e944d633685db044144ce052837ea2630804113512f8d2e01ba896c49b1fad44ae1da83f8a2530e4c18d512788ce024a892c7330cc9448e0e281eea243013487fc0d5033a023a87bc5d90cd943be7f8856ca1cb073c09450df877e0fa2869c0d908ca024a1e2c6650e660e1a1e1c3c50786186a842c04d210711a4049507f83721a8a83dc2a506f941be3888704a0971d7c3e4502f81e6049218ac6510b790c36186861306293ff602e90d2846f017411b46758cba19d27dfc62b21051b7e06186de8803019420047d388fe43fa33ec05f0cf91f3e06690ee8f9b01e487b47cb851a43923e3c05f20fd1f16240906e8f8319747df47bf80a23ffa3dbc47921bd1ebe330907a8f4b1984842479b80a2087a3ccc65d20951e5e32e902e8f23106c7fe406f80b201ba280c65f0a0113f632f84fc89f3197c27c456d8c3e15b20a7c075029d08c602e823082a301d40a8415580ea05521fcc05f07f1109e03c842687ef017c1fb43fd80be0ff21fdc05f07f5054e03a8152846b017411a423980ba08e2119c05d0465048602d8120884b01e4212442980f210a2044c07301110b8e31082e285c3188417042e58c420b9216fc62105bd097e03b825e885701e421546458c3a1912338c65d0ce10cae330832a89ff197c27f44fb8cbe13ea198c66106610cbe330832e865b198419646498c3a1922339c65d0ce515be30f856e8ad3187c2b4456b8c3e15aa3c4c7b70f211db63db876c8e931edc3a447158f6e1c52377c7b70ddd1e0e3db87888eb31f1c3e2474f8f8e1d6237dc7c70df51b2e3e386ca802b1ebc00a46af8f5e1aba351c7bf0d451cd63df874e8e671cd439947218e6a1c82387c7350e1d1c0e39a87028de71cd437946d18e6a1b423bbc7830eed1dbe3c1876e8ebf1e0c3af474d8f061d32367c7830d9d1e4e3d287928ebb1e943ae474b8f4a1d2a3c5c7a50f151a063e986808f1f1f4c3c747298e521e6a3c0c7290f011da639487688e771ca439d477f8efe1e623bec7970ef91b663cb86d88cff1f0433f47378f821cda332c7cf0cc91f263e686648f8b1f1433247ad8f9619923d4c7c90cc918363d6860c8d031ea430640158d02005233fc67f0029447e19481b705120d82828c05d20a1446e0d6911aa1f3123487c50a580c64292844c6212111405e03f9016a00b0144802500780fe401a7e9c0651fa510e60408438812f01ec04b409380f6024a11fc063047d091e03182468487018c121424180c60902122c063048909a603f82689f9701fc7e5412b80c204aa048c07b0121023e03d808e812b01ec04a412580c204927dcc07d1f71059e03e816682cb)) (q (ReplayFast.packedGroup 6 0x4b74600806125bf04b461052dd80c2315c96dd2db026604e46b952db9b4204bc70d52d984721ad409052d7985604b460552d5825e397a969c12f026636b2731c061185e31940968c0e998f018461782eb198d377665c8e63025e3772968c5df0ce14b3e1aa8797259b0e14965c7330fb94b261248caaa58f05840d152c5826604e46be52c38166028c16152c1868e0eb295fc06500c2397465881331d654af6126824b1dc54aee4128867045a22e295cc0651962093479a4225802e009411252b785023ff233ec67d04654ad60e48124a25f0a3c1194767895644bc3b344cd803e009c01680331f6a1332959c49b080d4ac62d19252a55f17a42ad85a6a55b0a6c15f52ab88be4aa61e08438a54f039c0bb81508a0b14140b652a5869219b2951c4f702a9436e0df829121b54a860da80eb02414a7e02d81bd0d554a761438238a53703fc09552998376048294bc3e700a2160294ac1950c0d4a4e8eb8546a39f0d1c8e7529180c6090401580bca51f1ecc3c38568a51b18ec2dc8652a5170f4c2b452898c021912943c4b70a6a14ec28591af206d422e335866721154a163359283834a068c0258092a50310cc238527f810e1eb43ae8456a4fb043c0d4527b86aa0e1a93cc04f012d45b6040807f22d91ffe31087fea4ef3204788840d1e2549d63c187a0a4e319e432a5057a0ae01ba936ce4d1e0e0bac798516f89e2195a851c2170add238e25385f09107020403e850c90df0a1c35148659f7619ca429c5dd0ba9210e170883d8e1e1ef4321481f8f161c2a40dc2c902160b8240bc2c905c1201630e835b0f811ffe7f790888fef45bc2e847f38f661c1c8444185830a0c823f7c61d214506160c287eb869607ac9384185a4da06143f587ef021620f23f7d2730216210c40b885502961fbc08f88528fdf01f460a806d10951fae3f987eb09e2201408f90230ffd06160148019022649b403f807d030a1fcc3fb87ef05a20b843828711100a0b4493b4185830a00a400c8113015a00ac11f926d00f601f440d881f1106047c6b68bf324ea09341d08d7090370614014801902262164471418580520064089926d00f601fc03e8865107a206c93c82cb05c21c3434686cf030a144c42c886e830b061493d813309e2303293dc14700da21a20c2c4e7026a40dc0c2814b10dd49e693c9275072635d293bc637023e49e417852759ace33f40b98d6891c749b4056802b047e0b4403f807d24ee0b84382927524f2047c17588e30296362293ccd6f0652359a93bc07d10aa214c0a5811f1acd49d6168871120f20cb40a588e30d7b18dc35e5273810201f48ce527180f601f40d2526f803200ac10f526d815600a4095526b8b2a186a92dc7ad203f1a2c2f847a38f461eb26d1c7ad0f1615a269fc7ad0d1617d269bcd3724b6368c0bb8d3e9d13407c3eb4d379a6e3a22933d26705e149a6387925ca4cf1a3c3de526585964092931c0ad01420afa930c68b0f59497e30e86430f661e1c3ac86030ad549763de86449a6f36440bd8d36a4b705c40b98d0c8d0b1a141fb52598536080c1205257809e024a104c2090416186a92ac07704fe1aaa929c1fb048143d623f83b907fa43d4215525189060ee42c583fca49f01e424086a2a49b0a340df9072a49703140678bda858b012c162524983960ce40b252478c5a19ca922c0db038a02f2921c45d0cd949062858fd4a47f0e8415e523d81b6071c05e523b8936101291cc293057d48de24684b0a46b0a4c8034f3d87420e4c79e523381d606d402d90b920e641ac33f86e307ea08e23e8c7d10f613f1e2b78fc70c8948c6220843d1a1d48be1598fd0a45b17cc915c68b0f7148a668b813719f9425e84b84faa44f17542ec8438a44b0c6c32b522381ba035468a522189ee109290fc41b082e39c290ec07f053a02f290dc5d90b9d4866150823ea42f19fc34a521580aa484e2bc8224a423015401a520f8aba483631e861aa417072407d812a9067124c419520383960ce414e8374a4030d3c8ffc25906790b1606b8092857b0b1405382bca3d7407439751cf86ce0b4c19e490d852e0dfa484c3b122e21522480c54d0ad523de3c7878491d319e4336460781ea059212ac60704a9235630a857c8c0f181c2788908917719dc336489f853a0df2443c4b709912166278903690670f1c203425584aa041c039807710662164439870b0dfe085413c4873842a0b92406c6210f59095612a88ba8fb71eb434585f68ee70364049476d85921c3c16f474f83ae151212ad03711ee243426584b3110e23a43ba87770c5e146c377876d0fb613ac271902b0c22181c48486770cae045430c86110c0e24241a7811f10e60c6418b889f106608ac03682b704a9181e30387b32401181e8e7860711aa1dcc3a7807900e6221c26783d108a2129c45d4607901a24043b98787239e243403a80790bb2221c26783d10ad223a42a586070a0223dc21991cb8ba61734284829f0a4e17b2443c90d00ea01e425984b7240623da280c51b0a0120368e792010f661bec38d8773110e235440691eb23e120362eb920b0cda472c406851323fe23da8e6c4b7099d472e8e591cca41719ec8fd889e865f0d4c19751fb80e601dc8ea4887a4021ecc2eb871b239e47ec288851511ee203425b91cb0996221c1a481610cda14f40d152098c3a481e32e87a8a40b) (ReplayFast.packedGroup 6 0x465a43ac249256d21b605a80b110d7132425b852a909b0044021858708c63f74011801710d60044021858708b2118c426486181660094134886117ba09ac5f0486b8692044a426c84d1fb92186136827118d5216e1598894909b02c494a80b5098a45322c3c0b300ca33cc65c8cdd198e103c67685870cf6465c44a82b31951161e0328cdd19e6102c669840f19da331c0318c8b016a02c4051854509de23b443681ef033603be33680ed88c612c2021c01116f6010c2968539197233e405a80a30046005c85784b10bb24d2a021cb7b002203b40218ced0812131c669404380222dec076852f01de10242c38043098e32ba2c3c063098e320a021c5870086131c011801719aa19b4328933e8087028c00b84c719aa19442df85db0aee024c638804317cd161e2c384c719aa20fe32887ab8bae16fa2c3c7ab0cda19442c380b30046005c0128113098e0d241348c928f57131c66a45878f564d042c347ab88f2034c0fa828700ee018401180170226131c3368c25032a4c7462182e72465161e2638ca081df14bc0088b7b0046005c65a8cef0ca24d1c5bd8cb519de19447018b7b002232d467784c7199e194429880ef0cd601846158023002e044c2c387ab0a0e064c671844317d91eae05192848b0f235c46688dd109a047c84c886b0f661ec43838fbb206240f443e834f02330584169833e81db2dec0328cd901da2dec0328cdd01df02d4058852a81db2dec0328cb119be194466e853118ba03440308c27035e018c6428b831702015c75f811911da23c431290990f661ec47dd902b0ce20a34175847d20d641cc00780ed01de1b8c3d58587047104665bd806500c2309c0088cb119ba14c462e80d119be1944279852f0232047c41f8875064a01940308c27035e018c6428023002e0e0441a885b022605bc1a581df0cda1b549a086bf1946422c0a88249069e0d9c3d78888907f2dec03284e7196233742988c5d19be194431486430f661ec43838fbb0ed6182c0328063190a32c441f828d050232fc8658ca2907f01940308c27107e40ac8468860907f01940308c27023e046466e8ebf01a206bc0088057107e129404f872506ca40c4430483f80ca337475f80d10ce211f441f4ebf80ca01e403a8cd70a0e311241fc06500c2309c0d780570d46027c36986c309e601940308c27035e008c00b811302de05440ef8c4506a60584170883e96f701940308b7b082e103475f8f971cee14c40998ec69d7f0194030852d0a7639ce73d81331d952dee5bd8010907b20f48184e078962380e2ed85be96f7131c032806116f610447c28e6d0a624caa5bdcb7b1f1639bc29881331d7d2dee296853b1ce604cc761490383321e161388d608b1b180417045898f661c1c40b44db80ca018c79492f91e4d0ef677e841b1df507e67cc841b1f3900460088065180e07e46f9841b1bea37dc0308d790a620eee0998da683f301940088c071bee01846bc852d026e37d2008c0110826104403081f90776380429892c51b510eee05a80b10a5a0bb681b852a83f301847038e031b0214ec9694011981e018c5fd806117e6300405a805726a22fdc0d78135181a14b46059305182211e420480d10ca200441f984db09be07e41dd82ed00e601e403a8bd518122fd428392aa8777018c5fd80b301460a341408c03217e2ffa176c1af0d56415417641f9981a30043288b7d00c62fec5bd81f303f207dc5fc87850f6215e42b6864312050bb608f823883ef07e40fb868080232df40318bfb00c22fcc5bd80570fca23b417482ed051a0bac839906b0e82004407680ef07fa16342c4935285db2dec9a642e98b160a3c839874107fa00441de83bb20d60bb417493538c861a043d853518a6214d49a7cc0d081e302a9a6c7c111e14d2e33693498696044a9a3d33f0cd94b269648c8ca68b107c3a6c74d0f754d0e2df85bd0aa616029a0c0b301460afa08bc28100ae1aac82a811704614cfe089933d86960c9299dc54d0ad14ce60998e7ea66f15e48de45af8e0e0b922d5c5af0c1e16aa99ace61266704cc75b53319ec24cbe2068f5a833f067c047532d8af20892305c60b0c021382995c1331d794ca62ba866ca64f01940308e1f025e369a992c6250ce14c8e21985cc8d4b1a94212532186a640f298fc0b301620e2c1be531d86960c7a98dc7b326331c1c16f53178432422298ac21d0add4c4e2ba83e88fc701cc03c87e317ca117c6595311a60632c2987c70920614c36009800322014c2e0308c30a61301941f98cdea58f0d249635307882e39b2982c065260a104420b8deaa60b019496ecc070812301282ec06125b9045e08d811720b94c0e20884171ead49c631d831924e14c062088cf8a5db092c12692ed07423bb297fc1331d914bf670b8c1b026a314a70bc06300c204dc09f8e16a2a70b248a952fb8e0e1cb48594e2b89ae38aa784c06500c6321476dcedb049e3c2297cc06500c6103c20d8c84a5ef09241258ca6a5eb2404979c81f05bd4bc61da83d4a5df0d3c18b52ed80c23a7671b8c7702663a72975c24d027a36ca974cc1f02622ffa752c06300c2322472281331d494b9e031806125ce306c09e8d6ca5cf018c09b813117f54b968cb8f4ea5c7465c7a44cc780ca01846798c2f09ae3372436c061185e0c644368135198e0e4c63252e1996e04d461052dda5b6))) (q (q (ReplayFast.packedGroup 6 0x18460383bb1af12376058802302da235e1a481668e9b1d3420e486d8e1e0b9226dc50d09ee23821f7c3ef0452131c26d853b1b41136e0308d73026630021f7c22900ca131c6008dd7082237621dec3bd196210647ab43bd8826102c65742298022145c0318061004a08a443688dd19160ef426d84850a660fbc6538ceb185a322406982810812137466887e5266e4a7c63b905503e6092411882e705d633145c3854087df136c299851709a60fba26dc0650a2e018466d8c2719be13541f7c5410c9a13bc47643bd80ca01841f784db077a106c73b8f4509aa2dea1dec06503f2145c0128f951e8e105c7c19337077a02c405180650a82150c33d890303dd0fbe0318061004a1214077840d082610447c48f2b1cfe3d3499b81bd09ba032c1268eff0fca019c0f992b707de045a436c229016a028c030802510da3afc206841311ae35fc72a8e711d064cdc71b84b108ca222246bc01110da3afc20684130a2e235c7c88e0901da3b0429f81331da5235e0088ebf09ba08a443688d7081a104c6e28ec316f6374a761c4dd0a2e3b047618b7b236d371628b806300c237147228f251e5a3b0426e8ec29d7f0044436851700ca018475f8e791af210647608e6d01da14fc09f8e1e9d7f00444368517016a028c0328137026637d47648ec1104214fa73dc64520760b825c3c0b3016219ec1be48d790da0194114801100c6018446b8f631cc23c6479b84dd16f7093441548d780ca004403180610826397478992b909aa20aa436c06500c23afc4368cb1184232dc2058caf01da235c011801716f614fa436cebf0452004428b80b5014601940308ec110da329c66d8c2d090a06f426e8e7b096217643f28b8500c632245c38061185a019466d80570cda359429f864d112a318c47688f105720e0c17487989cf733d4436c0110a2e3afc1148ec7195621b40768ecb09a639ea765c06519bd3b1e28b8ec1016a028c032806109623b2c6518c2709aa3b1a765c0a3016a12c428b8ec109a6102c7618ca11d8f43dc33d885a9d87127c076866d0c9a19ec476889511e23ecc91590989d8319a45c185449d7f08a4008851700ca01845ff8c0718022fcc60684dd081630140768e7b90b6359633d866d073a1512645c065191635946fa841b1be5359620984111c01322e032934f180d08a60088229191623741cd92c29ac713744154c8b8cd219ac28b80b30a8a0e9c8cb422980ca018411488dd191632c46108cb7081632bc076853f11ad322e032806119163d8c09b8e5c99172374030840d08263d74076853f2669237603288dd1916104c663c4111edd322e7b1878588363d82299c0ef19ea103c6774229802208a41d192c28453145c021854481df104c2088fa6808702cc0518fe280234d040088043045203bc2998413081a01845c187851d8204cc7384b8183ea3ff23c2c011008608a407784130a662e0c03087851da604cc74147858022010c11480ef082614cc03080250f0a395499b8e37033e22261388d308f0b0044021822901de104c5c1878502663ab23c2c011008608a4077841317063a94114824d0f0a0042426c21d05ca1fa640f856e8f0b22243f445338a661e1441cc0b5014619b4410c5d909611e16209840d0822009c00b80251f4e3e247a6866d266e15d477f83e908d209c46b140ef8022010c114853300ca01840778785083604dc73b478580ca07e40598027002e00947b18f95082e3e0c99b85491dfa2e0c33685751fca0fa47a384690f09161e143906681df08a4021806100ca161c73c801101de14d497f45878452004402180ef0a6a019403085871d9a04cc73e40ed816a028c076458784521064008804301de14d403285871d7a1f860328061026639b22c3c0a3016a12c40088043045214cc012933708c619b42c388890fc21fa615988208fcf008c00b81128fc30a9c1268f088b0f19b401180172692019403092c3026e3942077c533016a028c0328f9b0832106c7c28f970a8a2e0c07745338166019433d85870fc21f9c29992e28fcf01949618f4508363d1a3f0c67b0166104420987e10a664b0c7a647e1a5ca3e922c3c0b5014600942c38411081a104c3f08f8f1f4a3eac99b84b11e0211941388d648fc3018429b853326723b3a2c3c7e100ca04dc09985868fc301940308e791cf6106c2998e768b0f3e6c29b8ec88453010c008806500c200942c3884d11ba1f8466d84db19b2309c66f841519964cdc63981f30fce19ec33b85372586317465180d104921fa425282288fd301949618ca3170220e441a85ef0f811f9e0328025266e31cc0598027002e15245c1866d0aea3f941f48ca308d209c45f447e191ba161c0598027002e00946458ceb19ea102423c8cd1266e31dc3f08549170619b42ba8fe507d2329c234827117dd1f860318c8903e6018461680b30162015c33d86770a6e4b0c6318ca7035e03441408249045233141be82e704621b8c83987e70fd217bc3cc4229850206bc02b82eb070608c43f082289917161c030840f081630ac6778ccf191614dc09a8c6099271f4484c4c8b804e005c2a48b830cda15d42ec83e89707008c00b8b7b8336044a46ec065196232dc2078cb491af04d462b484d816a028c42684b090db019466f840b19a9213600880430b0e2134436419f8146005c0cf48898046005c9a4487d8736) (ReplayFast.packedGroup 6 0x19466f81dd99aa1024677419f97da10245f34011877608bc1148011016601943f081dd1072067c62e8c070a7621f466c904d17d23f9465185ef04da33842e08c94833f067c6028c5b10fa13c43d58cd4833f145c41f853b18ce19440cf8c5525861b7c1d1419f907e14ec5fb8c670ca214e4448866d1042067c48148918a2e1b7a41fc3b50812121405a80b300ae30f444a8c61037a13748268bed1fca329441f874707fa16142c585ed19e120fe0398281018a1ab241cc1dd077608bc1148065196232bc62b87e7881214ec65a41dd8fc20eec1178229002201940d981dd180232c4657848508120ed465a87e710722f940cf883e90731a8405a80a300ae008c03980c3008a1ab41468287096232b4648843b011205bc0b99249187d1f9e0328cb100c2308426e8485016a02cc3a383fd0b0a162c2f68cbc83bb0eec1178229002202cc032802503ba301c66f8b8317d220e43f393410692328c134826d192920e65c181d70a2e224429c8838912301945f48ccb0a8e3364333867b089211cc96188910566328a5c1c65103ae145c0cf883f0a8e199c4109342907f14e45db866c83bb0eec00881dd0a2e075c3338547176e06cc030883f18622fc40618b82976f02d40518467096120fe11484f10022145c0eb86df03bb0044114822f077620fc3368539112a13740ee489580c23094327c4091855077611783bb045200443f0883f0cda14e461e867b0c9e12140d984e711e223b444a865d0c4a190c3dc868b176e07742394c3da60a302a0eec61d0cba22543f284e70166028c02b81db03ba200417481930f320b0442d87cb18792ede30e87e5002212140d9822909ce015c46684a70be2077417446df8cce1b7c2a34b8380e608a411783bb0022137427884850fc2139c02b8b891716335420488ed05d2192491585f087df01846128409185630c429c865107dd20fe030883f17e630c43f38651267920fe41f88e5802e44e241fc4dd0cd620fc3358c7b0b06214410e88e4920721841a487e717f209c45ea47e1877608bc114806500c6008c00b8c8519022fec6418409190e323429c865107de2084089819f26820d244308c7e87df1b7c33643bb877608a43f083ef0a7614e44818b8300c201940998e5c970714e40328023002e2e0c6fc866d022613c499e4b838a7201940308b83176b04cc6bc4b838ca2008c00b9346920702cc0328023002e00946d3866d0226067c9a083491a823aac134826d1d4d0fbe3f083ef082e0eec117822900ca3d846f98f99104220fa43ecb83234d20fe3289342904300943cd47e18fc20fbc20b822f016a028c032882126611f861f78417077608a403280610fc239f47cc853b02663b323f0c83f04511b7e05a80a31c0d0fbe1dd822f0452004403280611eae37ac73681bd07de3e04066847b1f0e19443f08ebd10fa01940318f2126823cfc12682810dbe4524119487d80ca018c790802503e61e6c77b46df80ca018c790828100ae1b8c8398073209a357a1f7c22f077601940308e6d045214ec99543bb845e08a40328061081a10441f793310776396a1f7c06d08221034008822f00c20fbc6b18e6e87df1034117822900c214ec1f78d77026636921f7c2290a7214ec1f78067081a08bc0088023002e1b7c26e813310fa19b408993410696216c754487d84521034117853b02663b143288e0307dd1b7e21d848500c239d470e86511c0601840318e4100ae008c00b866d0226067c9a081951a56393c707807305021b7a1f7c22f081a104405a80a300c20fbc2588e6e87df01b46b18010877704cc29d8eb0845f08a403083bb098e08bc1f784111206360a1f7c4c7182108be11483ef0ca208bc26380110776121427380b50146018c030805710fa10442588d7d1b862edc5da81bd09ba1f94476864900d61ee4174901e90fb08a411784c7077600440308bf309ba233405a80a30962129c605422f8452131c117478180c206cc0de8c16845f0fbc114878110fa08bc60889039c0a14ec0998dae845f00441dd822907de1e0443e84dd07a2139c328822f083e1d2c3dc84658c9223b2117c22907de00441dd878110fa13740de848500c64d044818da108ca117c6e18dd11bf601e41dc822e9b4334546cfc53b1b3b04cc680490390fa19449a089030a7616fc2bc8d9f026609c46ce4d9f8266367a481c9031ba121f605980611afa03b4232853919fa19b46d0887d1ae136860308d83002e009413892131ad508be140824d0196015c83980670e82045c1fe800f045e41aa645d2c307470e8c8c64903802e009413892131b711e061f083bb08220fbc608914f04510eee1f78229002201944818c8b1be601946038df91b8a19440308d79037a11ec06680631b82015c1dd8da120e61b8c2df85791b6e092c0f981330462369c17382eb063e0e4c6f043bb80ca301c0308d79077613cc0328c071b8a01846bc81bd08f6033428b80b10146015c6e790730d5a1b8c3c08521098214f4284850b1d7e490c760c39d032207ba75fc065180e37e40308d7900c637040138017219a01b408f8db71ba707cc1184dcf8146019400b807300f201d46888df11b26063c22f80909b8b018c0328dc105020a346e78de107224b0a6d0c0b500ca01cc03c8d11255637c2645c4c704512e1e2ef858e96f7177c1aa9246920708a426380650a76)) (q (ReplayFast.packedGroup 6 0x10e467184f7088631240cf818f02cd08a61148e030a7a19b4239839d17cd107e0ee80b5004e127c29d85390a5a31949a084dd18aa238442888910cda237461a84f718be10e422d885b17b50776328880103b9045e008812d05da012400884a5022e2184008812f00921f9c176853b0ca2045c1e884e7094a107c3a587b90a6233b426e846490c30394083812f18c203b45db934117b6315442dd24b00c6314c14080730d0e14b473181bd090a137483582e705d64c7c62c47e7822e0bb400887e7025e214667788018a76319a3f3c12d00211a767de8670822f00440968116832307cc43a41178322129420882ed00921f9c29e81170d3a2fc45c1846903d62f9a34ec651265a1a743f2c5750b7d1a7632880b1014619b434e839d03de2f9c1a4886117c5045e17685310a7a1294208801109e22fb45f8932d022e011c5ee411785da009c00b84c107d2012425284790822018c99685750fca19b4284869d073a23745f38bd917d62f7c5ee8be300ea06d41dc81f30492034c08b47e78822028c00b8bdb012610445ed845f18ce194424f885083231294208849f05da01240c884f10fce319c4008851a02616fa400c027002e0fa42ba857918a209c46458c548fcf13c401380170a7a14c43f383e9100215d443e4801882233a4980844109ba23323f3c083093e176423742e9804e005c22e82258bae0fa20c8c011094a012417680c7008201cc23c841109ce039405a806300ae009c278822518ce32345c48b8b0a624c040de84dd11da0ba467d8191087213cc2e48521193a1df4143809e844b0bb400884a5009213c426080c7008210440728225265a14f429887e508ba064434e84dd195209c463c47e5804e02d405880a3002e0fa421c85750a163b04336422585da129402484f1004e104400b822507d215d42bc8c51094a1044024869d04e23152112c41109e211741f0869d18aa08941388c508d3b0e8c1924191887602c4051853d0a62490c1ce81ef02de0644044831f0d3a0b9c35992a1024206f462647e38a0e059a343c5390cd914ce173920285db004409780110262004417684db820e13421d2c6110c320c5a176c4a50022041c024812d18c6136c05a80b10a660e9417685408a6712940088107009204b463184db19d611e42998063191202cc05880a300ae009c00b81ef02de1f8c3f28fe50aea329c1f4828101a610ec234885b17de047403980410d0d1f962528ceb08f214cc5c280631912004407280490cda322c3268537194e33cc14080d3037a13743f288ed11e217bc83582eb0f811f8e0b7847900c6322407280b30162015c012819d03220d245f78c4b04d201cc02080c7036a326414381f520be48cc8ab8cc489b702c40518c0501da339429a853f19e6359426e81ef0322136c6254049802201243f1812f026232da3f1c049094a018461084131cc10126008810720ba129403080491842104429d92d480930044083905d094a04bc3f1804909ba14c465c47e38022041c82e84a50fce32ba024c049002204bc083905d094a02c4051853b196a11e465d8c9518de20040f7853d0a6232e40de885108761f8c437866d0aea13c42df486f82de018c64080b300ae00940ce834917ca09a4063808910de3242428c5310a7a02d40598027002e00941f484c10aea2334336819d03220d245f2850b04d2110421c826f192d2006008810720ba07ac400810b10a13256008812f265a32ea024c011025e041c82e80a3008201240238be5195e31bc8909085234d2fb6051801701251f8622c84b0894b1f84008806100ca12940978e5c894b129400887e1025e2fb2602d0371fa92fb60328061027a39e25dbc01721a512965f680110fc22edc021806500c23014996812f00d639447198c951cd209c46968b83094a063c0738e10894b018403280631c860a0429d8e7700ae2e0c0c78ce11c221b0c03a81b7094a027a670c06100ca02cc012816f031e38440db917b029e392465ec32704d132560308065265a38cc0138017072609c46968be70aea11a41f44c05825e01940308e7c97db1f840088bb717da04bc6024c3d85660e22602c06500c24c1c73b4bed820e14ec2684be99f0e105c7cc4be78162028c0f7853d033a19b25dbc0110fc22edc0839326976f004409c87e0907f028c00b8197011d20861258ee68fc3019400880611962309c3f0883f1041240e0bd89029707028c00b808e9207030c044483f80ca20fc66d8061184e13c4072890303d60c92481c06300ca32140308c270162028c29881ef19ba0e841c9853b037a328c65f8cd90502034c175847b0fca41aa41fc06500c204c461347e1802201940308c270fc2336c26a8cdd020e02d405882ec8fc301943f08cd90022018461380e51962047c096811d18ba14f42988cdd09e220fc336847b00c6019464280b301462e0c4818281051a328c79e82c092072edc0318065190a02cc02b8025013e41cc36187250dc6240c64a8269064e17142e08cd719c24a8c86d8c45067232fa5dbc06500ee01e464a85c519ad2e0e05980a300ca034c7f18ca2920707d414382390b0a16f4984486f90de1a6243ec66d107f0e7419248398c22132a3f0c01100ca018461387e1104304b462e47e180ca018461385350a76337426a8cda8f5715f436fc615099d0eee032822f98b631842048c5c8453) (q (ReplayFast.packedGroup 6 0x38d631c85b09c6740c417082c914e938560a589649c1f348432144f98a3613e2703c62f0a3619d2701c0810992132c1e0910e9bd703d40894de18c3a187c5334dd18022231a45fc011117d223e008888e9b9f4d0c2c14dc5a16e190a6e1c63106aa19ca6e0c6610c4249926dcd031207642626dbc20b03fa15fa6d0cd39192b32543eb4d63a05219ca384c709102d310e32e8c428b1b1d643d487b3203a16343224d338b66154c6994d5fa3da062a6a0c65118ad34e631692d09a6718e42d34d2fa03a0b92696ca2b06aa2832695c11f204534862d787b299f70d3c6494cf1a3d60e22672c1c10759081e8e4820721111f463e8864299c3190c3148a5a999b02cc01a4ca987e637d22c4c5891f6d3276312862f14b132563da9098991740741704c5f8bbe491a62cc3e508e5310e3ac87b3213130d61a987ae908f004442347fd80221ff2602c5df10092fc632e8625238d2fb6850864897d718943158a1a8ecf03343b34be98a2a49fa5f3c05521992f7e0db905e97b719847df4b878c5a2e1a5ecc05d24992f0e0de8ff897770a248df47d3819a1f4a0fcc49f03f12ee60dc92a2976f031c8ac47cd852e4912280c4b50a011f1e23f87cc85170a2c3e347c580be1f123e0c61d0f811e0602a878088b711dc22d47e3839a1f8a481c04112052e9614c8fe4971703ec95a4b8986aa1e5a483c1d320f523b606c912691cf175c8fa4505839a1412074c59901d122960e691b2913b0a6c7e5488d8b1619f23b0c1610a191d6e0b0850b0c320d0a27ec07500ee4722229c49d053e02f2176c8e710921d6c32f82ed1092239c3ad88a50cc2197427e88ed087619ac333807900e601dc283888d17862e9422980950ec2035406b833907590bb62eb807300ee23d410e91d305d91d6e42486212096114e42488e705db01e403988ed08a6127c22a83d10cce01d403b875b0a92134426481c7209a12dc1768d390b8a34ca27ec621113a13f4332870323f523fe0ed818689fb23b427e85d700ea01e4039865d114a07348d98bb708aa0f4448387010d9e204c0c48107099d13f644e91fb0a2e188403a80790df21c0c37f87710cca2e2c27e865d114a23fc446c1611119229603a807900ee2eec2e28bb8913b18842eb889d0dfe229432e87ac91cf2e2442447618ec21d7438188e6971323b4333807900e62e245ec489d80e601dc460889c976f1d843ae8703176d2f66229849f0eb615025c4c75d0ec21c0c5c44bb78c421eb4483c65d120d2e2e31086610f59239e31087ad0cc2175c4734b898c421eb432e85d7120f01cc03b88c1120d239e0398077110a230610e82788eb7139c476807900e613c42eb88e71182129c1e984530eb61e0c98a48c1918222ac314821d24bd239e03c8073116a241447384a70c52114c32187b50eb52e160f58546970707ec11f48ed8bae23b2478cfc304ed23b647685d911a523b603b8073043a09e437e901d0e06188416f86050cc92386169830e91bb08642b548cd8992184432b484990920ac440a484f8c5e19c2424c8150bae17644668857109e1bf410b87830ade0f4c42448cd80e601dc2eb8857042e09d244ac2171201224614a824490fb085c12989010f0e1bb243ac1fb048521be2aa85d70afd218691385ce90b717dc915864890a3032c33e483f8c320c4a41ac0d9012919f6986867c905707d494e48218c6618a43178b788f23037c06d854283f310445f440ef81de33bc3c88cf481df03bc0fc4801a4ea17ca282c1030a091f9e0f9828d04611e062bc875583fa088a3a5c1cd0c0d1a7630d83c3094b157c01a44658c4a1a7222dc3b7087a109220fc37f06fa0d1c1a143ef8b3a4aca1ddc05504450bb60c68fb884673b6c1268820845317642b084310b99067e0cf8215042e24da0cfc923043a244a08bc0f305ee04aa076c5df0ce61f5c38a878905de18242c840e98c1e185410280e5852a0902024c04f011d011e313854d251e1912013c58b225d004601380e5094a0044023841300c2104473f840d1ce23a0c9a08e55176e34c499682711c6d011e0308063185a306c207840b185630946189341183e011c61784d3265a3064124882a808f01846168535008704ec60b402781ca129400880270086103429d8061027238747138bb72682348470c932d04e23852021c0270a5a14ec03080e5009212940088c17185e1e04021868701d2011c5eb40e9890a018400b8bb70ee620fc612843b08b630541da8c2901ce05c427b84250eaa0542023c0e5008d015e27b8c28808f01849a08c1f04e2239460c40438cd603b41f7402781ca009c030930b094a045c021932d1831010e03080e5004e30ac02484a5261619440089341183e034c23c80631836139c02b804703e6092441a87df10560a041f983ed0c524adc11986430dc21ec43dd867f0ed61a3407481450366138a013c4a501ca045c03080490022041c2088e81004e4b14710402780c2009c00b932d0a7a38d40218e53045215d41f48469033d08a6030866d073a2f9c0cfc2711a5d045e0308895081a104473740e5802204bc08b82ed0022039402484a5020e04b40cf41dd881233b20cfc1dd099e12dc20f83bb0a6211942048cd309ba08a44708409016a028c0138017119a10e4666844109ee067c621818f0121119629880b50162009c0118ced199e13744708229119a) (ReplayFast.packedGroup 6 0x4e769ce8b18a76b00d40ae92449ac70d4c6b190888e9f1d3c1c352df8a2e40aa96dd2db18ae4b7c60053ab85964eaa9d9c3e108e54ec61928f669e8b08547a253af87be12e426753ad84d6456a9d0c07d00fe0d0a797c35321213b8604093a09aa3074c19f4d4f9a9e3cbc6a8826f1dd9353e770826b04e2353a770cd4904da3b829d5c353065942360af908ca7530a4c14c85cea74f0a4c13453918aaa15fc9c893a580aa15f25dbc045176d4c1630b81ff2609470601791c0a7430f0401a4daba74236ac60693a3826635fa9d0d35b185a04e4711535b825a04bc63143cd879a10e28d1c31323460c3a410c82126b54e7e150824082af055c0d181c302094e76573835115654e6e1a983869e8b42448f590889e8332947a0840d1e89056e0ad850aa6eb004495e8824a4cf189493391e89bcb4dd46f253998c7a4e1e9c2861a94ef29dc9c35371a6e226329cbc35314dd4dce4d889c306a2274a867d38f219e268295ed37318de4af476c4251842a09429cac21521114e4e189930181fe186a7d4cf9f26023ea29c8c5550ba642ec2bf538585aa4e429b0c06301664d82869c04f21a54dce9c29372a7230b5c01a538f86aa0d6c4d9538d802220929c5c2a304814e2625b850f032640da9c3cabb06b62a029c2c24f049232029c1ccbb1e724e061268f1ca6ff3ae465d81331cc94df67da8035021e132a9bdc51719294de630c830e94e30d4c1aa8a70a6eb4dd47354fad894e3eb29bbc35306554dd60978cc4a6e73c1c95e8c9e85bb0b741e14a7786aa0d4c53b5371a11226ca9b7c0f701f2186a32ac31b0ca94db62d986390b594dae16b830ea6d31fcc84c5029a052370a9b3c35318bd4d9625387daa6c71444703536180c202c41bd830ca2e70adc412508d897e142a2d7c5af0f3d39be32290992119325664a932486d30da48b947e98fd20b7a736ce6f184a1044736535f82c2143a9aec4b907b613229adc62d16c94d6605380a506f94d5e10e8a6aa5df18bc97750198a3640629aac3550709406625a9018a6a7127c2fb4e698a2e39a2969d2d30f854d463a88764a69f087452350978c5e146c25a90970ce1410e1aa904318bd4d361e990a2a40312bc25680bc8d23145c3484f8ba4020e122aecf8b0ad512962ae84a4a5df1dac7dd84b50a36138c815811525dd4d2e1ed84ce8fa318943e853498c3e08743d493278f06407417282df020e182499384cea68f1bec396533f8562095a856d0ad09554cf639a8698a6730e1c85386468b4f0fac2d3486590ca1e7299ac06d04ad4cce31784b50a36425c815408d811a06a2998c11f09d60fcc73c532d8292068a995c7590e5a30f2993c3d10ad94c7e5c49029a0523afa697c21d1a5e09e287ed0fd0bed4c761598fb326374bfc1c25319a4ea17da985d1eb05c11aee38386baa61308b42c8519d82c24672983cebf042a276a982c57d00aa087a97fc68b0e614be607f8126a5e7177c93252e58c3a2fc2971c2b30562272a96ac2b10be5216e158885a8f470acc3d14d3f856634fa969c77109f54b4602781a6a5730be419e489f8686227c19f52b78c5a2ca295ac2b30be51e3e3c7879ca56706cc81152ab8eb21f5433852a3854608fa94ec2c920494a560d181a701aa024a906c55324194a3e30282dea50b0acc344527f842a277a62cc5db011a3162932c2b123a54936158827281db18c407642ef859218ac177402180fa0084922524ba44e0cf2924ce61266632da923c1c503452fb630e8beca48b0cfc1a0807f244d48ce03e807f0681489e16c82db006940963109024a4270cf42e3861aa407079c1d651ff8bbe40328fad2cd0ce547b610a82de909f146c42751d3a45a42628e3c5df0be146fe16991fea36f16b42d491b389363fea8d3c5db25494636100821e89f312d427c4d2f9a5e1bf28bdcfaf0dfe1cc41c25159842a3afa727c62b1c9d2e5e0438b96a2af08747f9515382160b928a4c27105c944e61f98b86a25f0874312912e9917322c2fe8605108544be84c8f979f921ecc30493189f1718049794ced9f163e5c2068ceca24f041c2738d219a421922887c6210d9a1b4480e86650c0a0b82384c10b03b61c2286dcaa7161a0d545b950cd8c7a157c30d50cb896a2d92842c6150c22421285fc08d216f0f8c2394c8b8c3a322a850c6250c522d72846c6270c522d9a842c23d0b6141ee30e91c6a0cf12dc264903720bf0f04825c05307d1322e72787a90c02322a2d5cfed0b5540f616983710679404e8098816a047033c0c85013820e40da7fcca4b0a2a24da7f8c4b71fc701547e5c051099d1db6310876c9f7f0d547e84fbd85a618ec30d46898d1219127d2c2d306893e761aa91529eaf08648a94f2d8e1e3cb279ec7830e5d3cb630082de9e5303540474f258592067c16f4f098c760c641874ef787e613a477b86429e031e3c3d84ef78f721e4c2c74edb8a9a189c7e44ed384f605fc1c44ecf903e0b92765c2d31d8f18f41894e419c823eda762d1eb05c93b0e1a7833c9d83087475fc2c905bd1d6e1a4875a90db21b43324ebd868e23a222ac08708a91db63b686649d570d1c1698367067d3aa67e182789d4f021c3e4875f08a93a0e00888669ce3122c2a0470986aa1c22734c49f0a81396e1a783849ca712fc0b1850a9c9f18848e34e49838207141a04e439fe215aa720c2c92635))))) (q (q (q (ReplayFast.packedGroup 6 0x9c46b5452183962e2c02c80c300e604cc6c08d8316a613cc284852109161df41c6809f1ae209fc1428d6f0b9236125a9c16902ce474400d803108c64c4a392c2e1157a075c112816f02e605ec33d8bf5168e13c4a12838b0e4a1a1a55ec22502de05cc17081d70cf6131c2a2848f071a2d4c1a383b1157a03d4029811296a719ec352816f02e608940eb84c70a8a1d2c6c5838b22be2d4c61f4d958412405a5a9c17316a6104c7464d8b8cf6075c263854502de1d2c1708173044a123c1c683b1157b431455e4d878c8216fa1c6c38d1b1d089635282e103ae19ec11283ab068e361c263854502de131c02983ff022605bc3a58173010603cc6ca816f03ae04d4a004d87844a05ec0b99424968f151445284ca844b05bc17081d70cf62d1c2a284f10982131c6c38d8b07460e6c05c848b0a1208940b34d8b8cf6075c5a3854505c213c42638d87171605bc0bd83ad068e362c6088e138266360a6c5c4c109e2362c8a74d8d85ea0c042cc861a9b170f842b88bf1235a0594245802f020212c430d80a704d24fa42cd85bc9b0f05cc0bd8d9b1b12363413891511b0d36263f283a298970a0c14682891b1a36246c580df25592d1e35282e102f605cc0b7852d168e132c1ff88a51b262fd42098d96968f19ec0eb82e102de123c1cd83ad068e1d2c0b781730d4a0b842968c4b00a6384c09a813f168d384e8af8e949897014c1f5811301e6312a708c3e90062044a625cd95026604d46254d95982a384c2098e1087370e6c6c7c66d08c645fa5d9c545091e45fa5a3d00318291a9635284c700a605bc6f58b4696fb0a343514b4780a605cc0b7811301e62af65a38abc96a705bc7cb4b47827e04d460a4abd989604cc70946a582f605fc0b9867b168e132c27384f10d4a474455e83e116a6291459b8b7d26912d4e6458b530c5228f25a9cb7d20f52af60bd8d8f16a6021c55e883d14751a961708b470996139c352846302fe4b945d94d8f810e2c6a5f8c0a5017212c25a3c1d702f605cc0b7867b098215144528bf5027e365a352c17b02e605bc0eb867b0d4a13c481a85450996507445294188d4b0b842318b5285c3075c33d854909e2131c17086a5168e021c2ec8b2096a7021c5904b4783ae19ec2a4854722be131c27882e10d4a05cc0bd9427171634dc392c7e518211a960bd81d70cf6151c8af817302de030c03991d10cda1c94a1381cd171605a4279850703b2509469b839b0716301c6058c0917fe300c02f84790772110414186a4953310446bc472582f605cc5228ac5284a40c41cd870520f24724136941e85c3075c33d8549098e1304278854722be2fc417091d10cda1c940bd816f010607345c5816902ca141c00d8031020211bc1f48bb31b1e301c6058bf318122a64220920d168e0fcc5a94d8f82f634de962841117692ece0438b228e4b05ec0b980c3010601cc0eb83811b2636546c7805f08f20e6c1c58d8d1a6e0a0c0d8809f0e4a4f7c1b142e197e2075c33d8549098e05ec0bf817316fa19ec2a484c707a22ecc2ff86010c522cb452d89f705c201b43858c110f1615d42b48b62976719ec2a484e720f52ec600d941296fb2df45d9813317162ec2112c0310036176411254279b2636542088bf4865b0b441965425a82e2e2c6c74bf183ae19ec2a484e70c3a05fc5f8542384d22ff2a10c1cd02c9507e6c68b8b27d550760e88128a7d74fac9de8bfea837021c4f454199ace04cc5fa541783ae4b6aa0acd091b97340c1358d069533021c54c811f168d37266e584411b91504e01883e885bb00cc01882dca82304b4685473b8e761a82a07c6770a9142562a99094a81b080c14d823ea81700340098ffca813112c13d52cd98be0adc96653e98bae4fa2a03c4890bcd5016219850ea8070a8c1224e718a4e39c428454019ab63adc7cbc17b02e6376c3a58e908abb3e5c2ff855c9f2f3e5c32253ff8c3e497c2ff85fd1c854ff62ec88e8a7f7129c1e992758be249d42b453f99f6a13229fbc51f013d1d363a68642a7eb10dc284421b843642229f9c5130eb1310e30e851518854fc602a8ee090a30a044284e898c623a243cb53ef8bb24a9282dc1c520b51a9e02c86a6a7db168c7eb47e381ce06b40a8420b84d2082c2e6439981f61f8a1c7c399071e19b289fc1bd227d4fae09c81331ae14fa62aa85ce9cc704cc71b4e25819601ba41ec629107936b60308e631c4a36b40998d809c4b04bc09c8e24a7cf05849f2c349067d4f8e00888a8a7c30b2c19653df85ce0c829eec0b100464744336834b02c94f6e38d832aa7b348ac32253d7825e04b463353d580c6018430b860f0625485e90b806ea7a7185c18b536d8aa60194031936c8d0707cc34187e6977706dc5dd4b858cf62e1284fc5db213d4a062ec92809bc318846f0436183620d82975c24b25d533c66789030a2931d643d4872d203a45241c453d18c3e1d6293ec5110f51022e0b6808b24f947668ec8644a79f0b2c9e6c10b108548f614c923ca6174c2c9cd53cb9bb632dc0978e60a793173c44e85b0a78f4ea415f51f586a647d29e2c07b010211c29e1c2fd0c354f063088613020900861a4807d00fe02ac056917900414efe2ab83df0af933360568ccca77b04e40968c1e9043189441053bb869607ac0d445ad8c7a16b29c3c63d1f6a4e1a9dcc4b7097605b29dbc2d702d9) (ReplayFast.packedGroup 6 0x106075813b0186089404193bb00820e0409682ad05c201cc02b852d22be04345c5941d218e3aac017825b035a077c36a86db0da61afc34d83af0fc60224279843b06da097465a84411965097628882e700e60bec17f836319c6330c211825c86c701cc2208cd7198211e412ed11f04ba1a8c1b192e5101d097613e828d04d231f212dcc45187e312402f847905f60bfc6208c3903620a34827410d8186020c0eb867b070230ac61392db08f204340d881ad184630541c5839100fa03849de825b1852110448186a10ed212ac00885ef1fd630ca12dd243092a141c954410d8082030c0ef86d50d7e1a6c044843b088230a424a92a909e6141c9538c1480af130407580c3044a020c9dd8041070204b415681d700e619ec2a383ff021a30bc61392db0366017c24281df0daa1b4c35f869b0d46022421d8057182a096c12e8c1d06ba308c148828318664fac248839a86bb072c19c91ac84bb0a241368c2307224faa12dc48b07360e349de828304da308c60e908705fa365202bcc2f02921f8c9208056821b19ec0eb854707fe130407580c3044a01041c082ad00e62e2c920810d035a077c36a86d30d7e1a6c3f1911b011209741ae805f0d46096c65984f719710d7666e84f719ad09762118ce7090a335a12dc32704fa097412d8c9b09ee325a12dc269005e08241818126821b030c5c580eb055a010404193bb044a01cc33d8381189a311461f8c470366017c1dc81df0dae1b4c357924f04fa0d7400a810d03e2096c1088c3b186e09a41dd857b23a10d765c580e30212049c8298eab188224b41ae893c871b122c8e8917f0b8a307c1368c1c85c3075c33d84f1206a1514a0e813b18590ab609c80ea829f13a43148643207647b2075c1d70186089433d838101d6151c2a484f122be0ab41708039071a077c36a869b011219ec0eb854722be020c9dd838d00da053c2508df307e2247a1c6c1ad035e509c5c58a991af9053e21d80590cf6075c2a3915f018601cc1c081df0daa1b4c35f86a304fa34dc5c5941d218e509c755802f01c6053c134815104ba3724279836c85c308940eb80eb0cf6152427882ad0a8e0e341708bf2871b302c8af8c0708f2017c061807307022e2ca0e90c7284e3aac01780e3035a077c36a86d30d7e1a8c0a7827d04ba508a170c1d701d619ec2a481151822505c8a785750af20e8c5fc827117fd0ab633d81d70a8e15248af84e70a2e020c9dd80c300e60e043fd896112d20b846058c0708f20e345f99417035e077c36986a312360ab49f58d8918210e368af8c0708f2030c5c590c717ea038c0d681df0daa1b7435f876902a212ac279843b088230241b6c49525510b863fd80c300e604cc17081df0da625ac31487d108ca47a414887b10d461dac24384e485c306c43e8896a81d7020c9dd82250cf603ac170836d071a06b40d98d6f171636621c6c67b0186089404193bb03ae03ac170803906da1514278896909ce0e0424f81df0dae1a5c42d806e86db04cc2968725027e35fa170c1d712fe151460784c107fe258460384dd17e62e2c5fa91db24822f9c4b140eb893e075c06180832776089433d838107a203ac5c58b4709ce13c4260852d06da35bc0ef82e10da62fcc607877b090a137429289770c4a4d1432142e186da017c5c580c300e60e040ef86d305c204cc6c084850a42111435142e180be2e2c1ff80c300e60fc41c686a3088a13745a982e11bcd11166ba82e11b050db65c583ff176a301a075c3ff03ae030c04193bb044a19ec1c0836d035a077c36a86d30d361dec0758c0700720224352854523b637dc27384f11faa37c424084448d4b14b409f8df481d70e04061822506da06b40ef86d50ea203ac352897f8a5a1c9462546a5a3b6303c7ea848518120c1e1dc84f7085503ae0758381018608940eb836d035a077c369877b0daa1a6c35f8083277619ec01c841301121a942a291db09e23f54099897f060e073c55e812501c605424bfc1ad1b0235ec24284448d4b104c2968725274503ae1c080c3044a0db40d681df0daa1afc4bf80eb0d4a14b462584132745312e6068c13826a2fca075cd8301d605442798fd5157a14b460884131c1125fe02f8381018608941b681ad03be1b5435f86d301064eec039872523b61a947ea8de9157a25c40a983f10d460d744bf4be789ee302255ece0b09ee37fa392c52d03a2132c25d81248d4b017c1c080c3044a06b40ef86d303ae020c9dd80730cf615148ed84e709e23f543528de71bfa11fc17086a28d4b017c1c080c3035a077c3698073090a1a8c13e86a518060a34148828917f6304c5fe82030b3e0902352cfd50702030c0d681df0da61dec36a869b007202241708de3088b13dc222897d25ca148a170c27d03ae0a0c14682890d4a36241d68dbd05c2371a352c1d723420ea21b6c3ff018601cc1c08bf51b2601642098d971b3614b46cc81b3090a077c36986a328320c1c6258d9085c30d1c44e422583ae19ec0b7817302f60b843528abd07fe1c941128b471b2e104c6c942258e4a0b8455e822502e605ec33d84c10a5a2f9c6cd83070266359a183c061039e439409282fb060e0c14185836d0052006c0189393240215c41f44d6f836606bc6c04be782de05ec1c6cb8b02660e325a9ce0b09ba37e21c6c1cb1b062d4c284845909160f041c68be71ae2)) (q (ReplayFast.packedGroup 6 0x342a6cfc295057d1b6682a882a83572f5468d81ab1a223f9468e859d1a160c5492a46a1819a2f520efc0b9080906ae3508d050db233f40e78d0d051a06ac0e48cff00ea077c68a81c31a02034402e8bd5082211e483987411b3e45442c590031a39454633e83f904960ed46818d0b1a3645446875003817202dc8014d9f83be1b6467e81c303a2150a36cd0c503be345423c86a11a0a07040e381c517aa33fc68c8d0d019a13743e541df97aa077c9648d0c87070f1c1f741df9b3e33f40e18d010192072467f807503a234643508d05051a127c02e81ab01722e345c78fe51a3a49ec6888485013e1b649208d090706077c0ba925a9b3f367c92a52c9838a073c68092b7826633f2956c5c91a0d4a9e2e48d12a423032c5ea46a18d4202dc9088d0aa54337c4686528f8b460902350c6a11a3a3f945ea46a1a51e1a84849d09319f91a860fd8203014a340468586a128294a3e05b903b04813f967f292559a2e48a409f81c31a013f9692a8fe51a01495605b813319fa342c92a92111a09495605c924f026633f406481ab00b2073c6868291039233fc03a86ab0efe074468c866f24aa501a93dd1471ff649ae1e484cea4ab16142c584051a213f967f28d0aa4230bfc908524f890e120c6888fed1a253f9605b8fe51a1217bc29d8d14a48302948c1523da81a01dc683523185ce08fa909d2231b39484611f802f024d47f606d910ca3b311dc1db8426a39316148a78d150536341c14a8d090546347402d827d24aa1dfc2f391bd8cde34648d6c5350a5a340409a8d16a29f0a5468482a31c11003e0dd805b05d60024839906b0dc6003c11c40098012002c96c514584fa0a5414b8d051a1a07d4175911b84721ad4950510981fa4c0287dc0db218b3404849c13317a941ee68988331a21415e0998e0aa0a71374705504f9be23ec481dc59f1a35405e0e985c9229940167e98d14a00716142f64ff38822104c68a852d1a2d3e5e03b828920e53e2623c847708fa34446898d1d1b3620ca786c3cb1fa53bee1e192109dbf06ec68582ff19f93ade67e8eaf971633fa746c0a7015217b2743c5ef1a11398e9118bd51bf6093c01e8dfc9c370e446854e0b825633f2704c5ef1a3937fe2f78d149bfb03340374dfb88222f526fbc2ff1a1537c617c8d0a970301dc5c04de7849a2f526f1c0d3051e093420886a49b933fb46884dc78002002c82b4d9b8b3a346a6ccc3490351365e0d581289b2b162c1da848707f9364e8fe93e09b23166c9354d69a12247ac8f64cd19ad233442088f889ad310242068cea9a4f3adc62b81371c3529de53b939c983b04dc09e813f1ad12ff65fe8131183909be6c8826f04d6349a6c8cd2304da38ba6c5d2311bdd36266c48dfb088634526c4c449087a344a6c2c55b1c69059608081649b07090418b4d8186aa4e5a56bcad715460d445834d7d931a08744e64d7b896a13826b8c62117d135be32e8661158d359e31792b69aa310442048cd49a7b1ccc8584d37810201fc03e83450c32143a673c5db19cd34d60858c8a99cf0f849e245218a422e22671c3472741115e043845699af3abc0998e58991f0b2c9854be385a64e825f0cbe1191e2f741358be2991f09b41378c6c98d701fc03e834706811f163e290fb17712f865f08c6b04e2323a604c55318111b7e1f086df213d330628a87589967143ca108508885b10b42938508993701fc0409160992f145c8f7423583e6092c11a4c918c5649a475f4c7d8c120b7a626c1611d55312e2b7878d0e1e4a3c7f94c4983d61512623c54d1b4531160fe93f0988318ac8ec4c3f8c7a0c5a61dc55b0b9d30e61338222985708649b44c298c6a4c2260ad09d04a1303e19d88a524253026a0685b086270c3c18981cf27260492603c50f0e9614225fac21d0ab92fce63a84131df52f9e00e9144976b012c04b4b53809600d40878096968f08642ae4abd8aa615f62ed83e10af92a661159092942b129c2fb497f841e427a4b1c3e10991223624e923c901f4c642b747fb88661d823f1c1cd1aa11dee3bd92c918f51dee3bd824d04963bba3bdcedf049e3c323b4c66b03491b7625b94048db7014c26446d786b60b4419546d38c561912250c051200a044c0b1833e88cb1b4c23284a08b07176c2c146d581ea03e428546d382f61282357c61126f11a96243888c8d430e8488240c1818201ba292c48d08091486965927a89cb150406e8544894334f40b88d3488cb05dc7434423940608744cd439b842a085c533438da7b217da075c217042a2852020c67b0082131c07582e1071a0d2c336842306c60e6c1c8827106d90e6e02084c701d60e340eb867b069615142a482e1091e0e6c1d6442383ae19ec2a48053084511161268e44884715ec2319154871b010426380eb071a108c1b142e185c24b821c6c38d01d619ec0eb8041098e15142a4826f091e014c6c7839b068e044c01793a705c232421c6c0eb0082131c1b6838d08470104029919086db0db409f81331ca90db61b68c1e871b09c41b1c363027e398a1b6c135194d0d8e63b813518310b8609f81331cc10ab6017901684bb00b41f4410d8aaa175c086425ba6de044a112c201237908262f582630b9d03ae0eb80eb008104369d4910881d719ec26390c90a89030e1a581a480af0824134404183ae19ec075813b008215242a287251b55) (q (ReplayFast.packedGroup 6 0x346c2cc80310036008c014802f06c234249c390a486c301a467e8d0d1a36167c68e85990efa016c11a8d11090e06d404e80750d560ebc3ca802f10c2341c65e82351a2201a467e8075036a038c04e906b09ae345c26e8d1900b60d82430c2351a2201a467e8075036a038c04e906b09ae345c26e8d1900b60ca41b0c3610f9b14c468047958536453c6838d15237a2eea3bec2351a223474243806919fa06d403a805b013a038c018802f05ce0dec6849211047e503485c80bb1a0e1afc194815509e6218211ac06919fa00c411a81bd22ba346211ac06919fa08d43e68d051a160bac6868bd50f2a1df42c282e7013a06ac5dc8c391a1236461c8837c987300c48d98d1d006217bc8024bb9852e0a746848d07242209345c047cd8efa168c68d4795806211d47fd47819a1a4874683477f80d233f40118029035645c406f8d0d21e20bac682477d8062100a11ac0310806459c24c8d1900d233f423a81bd091a3454350809d0926344c03c805b0d5641542c28bd51a36168c682882b046a12ec6838d030f02133a35ad3ed1a35101e203806e8b4309347128407800608c2200c6b510550dee14a802f2461032e173824281371b141d786c10dc607d41758231055e447a034c09b00d234741518d0501960a7c68382991a12379c82882e7202d032e04d80691a3a0a8c68280fb19fe0a94686829f1a0e0ca40fa809d0f2901a6065809b01f633fc03a80ff01fa02741bd8d09052a10040348bd51a36101c2cb8d10880f341402e84872172032461c406988021b8404d837b1a120a54682805d01f633fc1498d0703ea032c03a809d20f642e42038d11004e01a45ea4407813602ec0188406880303ec67f809b06f6342414b8d0d0526341c19482951a0a07d404e877e86f70dec6828d0b05fe405a1bdcde700620dec23e84871a2a3f4c688437ba422032c07d8cff00ea027404d80bb006206ac7fd8d110b16462c11b40cb813602ec05380fb19fe03fc07e809d0062008c0148099037206b40db8d191a0234347f587cd054234745ea8d091a0a09340658d111fe61a92065c4011a35026e01480230356032c05e809b1a02488c3be8d1d23fa3a1a04dc09b1a221df468e803106f611f480244838b42344a1bdc0fb19fe06b404d8d110906344c1bd85a18b0a20ca1bdc37b1a0a027401480230356032c05e80bf013634442418d131b2203fc07e80311702341c2e5861b1a361684203409b8efa34746c88029004606ac06580bd017e026c686837b1a0a03ec67f809d0b16121c5dc8d01035a3f925dcc0bf244637ec3528bd4890740ec688877d1a3a120c2108d910052008c0d580cb017a02fc04d8d0d06f6341407d8cff01fe02740718031080e16145dc914d1a3140ee3be8d1d06f634142c58d910052008c0d580cb017a02fc04d8d0d06f6341407d8cff013a11fc7f281ad1a02488c6fd867d17a93f9603a823705ce43925dcc05d00ea06e411b809f05ce1b0c1bf83271771364601480230356032c05e809b1a1a0dec6828de71a12342c17d839126b11df60658d1b01fe03f46c885ec81971df45ea80cb0192342461ccfe51a011df604d8d0d0efa342c17d8d968efb11d4054809b1a1a0dec682805d01f633fc03a809d0d5641cc35690550e821d5c1838d1d0efa124c2458d111a2a162c61c8013004e379c6848e1b058530e63db8bd48efb03ec67f8075013a11d41bd8d0500ba1ab43ab83071a26347423a8075013a0174356875720e61d04473877d09ee346424c848f1a2234542c583b907f2129c213477d88ea00c400d842b08520edc21d83e91a1d0c1e23a849b093a125c6888d19060e344a04dc37b1a0a017407d8cff00ea02740db809b0a461df423a849b093a125c3568d111a32344c3ab83068efb026c07f80fd0efa364468d47958dc21dfe37a825e8efb17b404d4523804600a40d580bf0d4202f42488d14813703ec67f81b706f6341404e8023005206ac68e877f017e1a8405e8d15091a123c6888d190b1619bc04d8795280d026e3508d15091e34642458d1309ee026c3be85228eff347481d80fb19fe01d404e81b706f6341402e907b0d561dfc0188c391a3245942c584031a214596337809d280d30e683d803122ca3444685941d06f634142c5805d01f633fc03a809d036e1aac82a80ff01fa006c1738303105608e411b861b1a0e07cc6f38d031a12155461c9234a0f7121c241907aa07706ac81d863d025140ee07f80fd1bef156c30d437b9bee0dea80bc1ab0251027680b8d1d013a40ec04e827d24f700bc1205017813a09f4017823f052234346f8809c86f700bc11f42ad9772344a147c52b1a31027668282871a0e0a3468682ad06720dec1478d1d0356027468c85c7a02e12fc295409d9a0a0a1c683828f1a3a1724689828d1a1a0ab419c8cff064e0274071803109ee2ee4363875708560ee48d98d10855b34141468d0d050e0ab4683437b9a0a0a1c68382811a120a34686828f1a3a09f40d5927b06fe416c1bd82d71a020e442e393930616504467e527b851e347424b8d13093634441dc849d1a320a1c683828d1a1a02740718327067233fc27b8bb90d8e1d5c2154eb7837a06e475b5255824a33f2920c0330805421616a90852199446e14784dd0b16446a8a8cd0d1d5f06ec67e81b71d5d400e0d581249c4b09347124fe5a47e) (ReplayFast.packedGroup 6 0x341c6f385ef0b0e3454374874724a236546898fd51a1d026605d80e5013634140048d19046a34440348cfd01c6026435092111a2a34243bf82990526048468e8d070d6e162c36c410381ca026c682806919fa027407182a5053e343468381bb05d6440a009c0e5013634140048d19002633fc0348cfd013a038c2838d1300f2040c1478d1d054a34340dd90e2851f004c67f80091a32141c68984f301ca026c68282351a22162c87a4103817603940048d1900d233f407180990d42484468a8d090efe048435887510205091e2038bd48137002468c809b0536341c03b809d052a3424908806919fa016c1508d0d03761ab43ab8103017606ac2954103802633fc11a8d1109e6141c3e38d128137039404d82351a2201a467e80e3005e2f54208927b0b0a0fec3a18ff7047e0b9c94c92a081cb002468c82351a2201a467e84d71a2e2f5409987cc8137002468c806919fa008c0148d15220e4312006c023005206ac05f86a1017a123c68a4009805e0024682809b054248c40048d0501360a840348cfd037a08d468884dd002633fc0818101013a038c017913f0d721d1c072906b00ee01e40068d071a260ff42c282470b960c2430d40e5805e039204dc0091a0a00bc686809b051e4844684829501cb03942c28240851f343411a8d1101c601a467e809b037a137404e906b0196347433788f281370024682837b1a124844173806919fa06f40178243239208fa004c06919fa002417583751a19002604d8d09046a34441478d1d0b160d840348cfd037a137404e80e301ca002483543758136342411a8d11051e34742c5836103560b9c6c88d0a86c308d4688806919fa038c14982971a0e34341758401227d0ab60078d0d1a160e447f3428f813634240348cfd037a08d468884dd002633fc04e80e303560a6429180cb20d608e417382eb1a0234341cb80db06ea05740f7423980d2424a04dcbd5242201a467e81bd046a344426e809d049a009c2c58d1d1a36026c065c07700f24a9c683409b80d233f404e81bd1a1608d468884dd01c641ac099922905ce0bac6808d0d07264342013d1c528160ff2009c2351a2201a467e805b013a01d40da80cb1a0a009c68482392422161404d8d1909ba1214356874707fa004c6f38ffc813700a40138d090136008c0d59211055a02f403482351a2233f4147847903ed0a3e1478d0d0052009c684809b004606ac90882ad017a01a467e81b500ea016c04e80e321721afc20f82e706fe0c9c1b08154883f01d40658d0500d233f40da80271a12484411c8585013a379c11b428f804e34240658d0500d233f4175828e804f009c68e806919fa008c01481ab0532148c15690fb01790ab60138d1d00d233f40da8075046a344402d809d08ea125c24e84910d5a344c68c8d150e8e0ab211cc0271a3a01a467e81b500ea08d4688805b013a3424908842b0d5a1d1c11c8497093a12446898d191a2a0ab61dc84dd1bf60fda11ccd0900d233f40658d0504720bac68682e701360524018801b004600a40d5841f00d233f40d58149004e3474684809b04720b9c0658d0505d63434685847f1a3248440da809d00ea016c21590b90d7e038c0d5837f0b920c9c156447f8052008c018801b120e0dfc1c592270b8e0d0a215c06919fa032c682823905d634341738d090136009c68e8149046a3444018801b004600a40d5847f1a26172420fc37f244e107a11ccd09013608d4688806919fa008c01481ab047234241478d0d2422009c68e806919fa06d403a82351a220274071906b09ba0c1e89e8d18851f026c90880271a3a032c682806919fa06d403a82351a22016c04e8023005206ac14790b90f9621843a884dd1a0e346418380bd0b92344c1dc842b06c313cc885428f846a34440348cfd004600a40d5823988ea11e405e81f7a446431204dd211004e34740658d0500d233f40da82351a22027407181ab01760a9414f8d0d1a0e0bac194809b10c2055424284f3051d009e0658d0500d233f40da82351a2202742c58487004e07dc684921104722f541758bb91a1907de01382351a22032c682858b00d233f414982971a0e34340fa914505d6446c26b82391a32345c350852d1a29009e11a8d11019634142c5806919fa038c0118029035607dc01380bf0d42484407280bd1a2a3424175848f091634346858d191a260e4489b87c4804f08d46888487019634142c5806919fa06d403a805b013a1aac35690550e8e08e41b08d091bce009c009811f07f90d860348cfd0196341411c8d0b05d634340fb81ab1b2108e611a8d11090e01a467e81b5013a01d402d86ad0e8e1aac82a80cb1a0a162c11b823900260fe40368bd483ef08d46888487019634142c58069029233f40da807500b602740718b8d171e0b9c16b81050966039435586ad20d608dc82a874709be379c11c801303e607dc1fc86eb2669039611a8d1100d233f40718023005206ac05f86a1017a3454247848b1a322f0c68940cb805e0d84065921101ca3422065c14906c21df4017879505360a8414a8d071a1a342406588608f2b0d8493d477d846a34440348023005200bc0d58475090e121468e8d190546091c05e82d7020a12fc8854361805e0d841508df1047d0d860348149278200bc1b086a12422345468490a5052a465c16b831117aa0e840648d0086c3)))) (q (q (ReplayFast.packedGroup 6 0x26c070cd0901b6367204dc09b00ee341c0078cfd001a2f549098d1b01d2496204dc00f19fa06ec00680bf014e2f5402c86a320e61a4c3a08027013603846848d0f029a093c68d8d032562494c6888585046903860078cfd03762f5402c800d017e1a8c34980a901460284004849f013634240708d0b05ea0c0404e8d030197398c35a8d10813b07ec77d409b801a032c5ea40699fae3442000c2e7001e33f468681bb001a02fc0548bd50266340491180db1a1209340348d0f228e344420881030002002c8cc8e2480d300fc0a684170d4e1a4c00590650461003604d800d1a2a0274688806500d2003c67e81bb036a06f46868cff1a3201f47f58e088137003468a8185013a3444034809b1a0a0a045ea824d242206bc687803f082e1a9c6e38079090506be04e8d11077e02746888ffb001a345404e8d1100d2126c704414d807e105c6fe400d813a344411d81af1a260274688848d0356019411c81f7243a341c04d8d0503ea0614034828117aa093400485870dc21bd43a8825f064e12c421d842909e605340064239835e344c03c809d1a2212340c2806500d2026c682828117aa093490881ab048e2e0411c8780848f0274688823b8b0a149211cc18500d2026c682828117aa0934908800903560fdc11b41f79a1a06fc0d88d190a6a34020d7c09d1b9106169278d1d013a34446cd923a82370b9c00481ab0236382a08ec48b0fc1039600481ab023a495204ec02707d601a404d8d0505022f5412692110356378c0fb841108f2347433e8585013a341c03f829f017a018467e80e50fbe040e02c90730d4e450c3718003023e08c2072c1bb0206343204ec09b1a0a2f54034824d050211e490884110cfa16146f18d1d07d607dc004809d1a1a0a94072810319fa464c03e8cff0372431c68c4103837a0c1a072c09b1a0a07d403b847917aa10440348281049a484402c8009035641cc8a186e30462047c92a409d813634140fa807708f22f540348281049a484402c800903563abc83986e307ee08c204dc06901ca0a8c68e8dff1a36026c87c8d108137039414d809b00d20a9ca0a81fb2429026e08180e50536341c034809b10ea09ac681409b97aa343c206803f020603941518d1d090e0a6c68380770542343413e8069013a34040c2824f1a06342c29d809a830b48445ea8edf0d4d040e07282a31a3a121c14d8d0700ee0a84686827d017601a49088bd50b0a166411d81851a261f84687803f076a10340819100830b10842ea41038b0a121c9088bd500b200240d5824f1a064854687840d07f21d040929073037633f2072c0e5004f009c68a40e59a3601a407280e98b3e3822072c06902060902034cd091a3601a40748d05052a168c07240e9804e3454684806900ca06ac074818508fa11dc68e8d130532020405e4185835e03a411c8d07050e01dc5ea8d0b004e34543508d0900d201941568059035641cc371882b05ce091c68e8299220a02f40c2839118d5091e68482ad0472341c14380271a2a1a845ea8059035e01dc83986e310561aac37b86ad0e5207d415f82970bce097c1ad8d0c835f342c684917722a103a68758d0880d3009c8758d11055a06ac68a828b1a2601a4683807f21e643c468283ef00c233f45ea80e90fa60a341ba40e9835e06ec12340699a220ab45ea8d150516344c86e874520aa0dec0348d05050e20ac1dc87d305ce365c67e406984b20a2c8758d1b035603a403485d486f70a2c6898d111a2a0dec8548d0486f70ab45ea82870fa645d48a8428b9a22345423c8bd50d4243ac02c8009035602048788d0506f60fbc68382c3220a0a5c68e8d0d22a23e5c371828b07ef0b9c1758e0a87df06ac96190f286f743ac0d5808121e2341468882ad06f6347414c80bd00c233f495683b988f22f5435080591a160e44686915105d63e5c371882a86f711e45ea86a100b200240d58d0b07420e446808d0d036248e46838f970dc60a2c173905686eb386c6864361882237f2123c2471a190c2682b8d00855b367c68285851a36460c15f8d1d0526162c68885b910664582147c5dd11cd091e1cb8d00847348e4684423588f2102489541f79a223414140805f0d4211d400481ab0bde347424b849d1a26346403c83b91bf63adc35586a320e64154349874107ee414c1738246820707ec1018dca81cb346c920928e8197036c680809d9a160bfc95b409b9a2e0a149088413013634146f386a4813721d417f9228813315542c0402797aa009c6808009035604cc92a40698546167c94840278a76345c5ea80090356139c092922880270efc1f7400f8012400a006c16d19fd00260348cfd046a3444004848508f234648d68d14801301a467e8023005206ac0048d19001e004c68e849d017a07dc00682391a01003611a8d11013634146fd80290046004c68e80091a322234684802717aa21442c2806919fa027402d80e5001e00340659143037644f468640278026347404d8d05001234640118029047234044468bd5049a3422009c06919fa431400780091a32004c68480e500d233f404d8d05001a027411a8d110b160ab2009c2351a22026c682858b00123464007800d01ca01a467e809d004600a46f38027035e34048838bd51bc63452007c0e50136341411a8d1100d233f404e80130132040c68e858b001e343414b829d1a12) (ReplayFast.packedGroup 6 0x288a6d7c2b71ead367e3158e7a8b1b18742c64d9d9b022b1a6bac6090b1d097600c825c9297042c4a54c03892e10e2246cc03026e35d21bcc669091a0de26cdc387214e42626cbc029022536562a281c31a4936462f591ba9a4f08642f34d2589ca07bc2a24d1d870e1cb439787070f6a478268dcdaf27ae389a68ccf511e6217bc7aa4d17a7160c5a5d8cbb1099d0a2614682891e09345673887c689c312d428d84e09a270d6c3cb4d118c5618945514d0f8696480a686c43d23b1312633d8c488413157c10440c180720302016c29720b500860168020812306640484d0b8bae4612684c3492769341e3148ef69a0b18bc80c4d0382624d6a010c0190041340616a90cc99ff0efc9354cfd868e491266cc61d0c422982668c0512065333e0898053110d332e0288035044e0f7c9fc445f809e0f0422f83e8907f184441f423b84763344209840f0816333a11dc23b1996106420a8cd899973e0420d8cca847708ec7c14cf1a6223d8266bc4f10cee150265ec111021e1292622c32d0292476a61cc5df24b52fbe2ef858697ab225479e90b2978713c481a4bb985a21af25c7c2b3171b18bc1a990b117034b2c815490989e2132a07fc4f1024a03cc07f84ca91af4a6c09184ca90c319ec1a58909048d2146289814b25a5206691686449003041c99647f38aa6427a3f4c5df0f811f8631286450f7a1ccc9aa47df89e2419a11dc23b1f291f3625b8ff122611f2e2d992708f8f139425885408f8b087497a479599ae32b23c0c0870a2a3f0c13d43c585620f123bfc5d30b9a0a7c2f6458790ca17c2118c5df046109be2c3826f1a491df61168757823e0bca3a3c26704191d1627888868e873b3c480473b84323b3c46e47299d4638fc0998c808dd70ddc37546f58aea16e2375c11f1cb11ba628b91da8dc313c480046d98c561fba04cc5d701311b1e10c86b48d77197482143d5808a0f5435cc73b01111ad631087ad0cca1e2c38786b48d6f08743c387070d6b31f42b546b181c21854a02414580b601640a246ad8fe647a2352cb4713691a86295816106fd1a7e27688a88cfb04cc09a8bee8bcf0b2c3f445c7896e10cc60384ce8197176c04c9281009a032a2d0c59f2805161e041826f1c5a09c472343cb87963fea2b6c0a7230114ce06a80948a4719ec8e844df86a20d6c57a449b891610e2240c4812441120e0d2804b034511fe028804d034d11d63d486030ad110ae07a81668123035402580908853042c0a086bb102d109669a8a46883f0acc13d440794e229f2200c4a721f90ff6294815a87f7176499143f7806609a414f8228860f086418382e487df158c07043c58bbe200444a43b98c423f421bdc3e3099d0dd63018fc88623076c0858cf08613076c1e24307903e15b2180c5150f510be60368cba85e34c6c2f942e191ae0cf2156c031003e044a150ce5f1bb204bc65a429b839a05b214ac2d3276d0a2e9e5828b1ae604f4610428b826e04c4600428787e6164a123c67b069647ca11dccd1082e336a11cc63b046b2e2c18842318a9a49d204ec063013907de1708d2683eb0b249e641f3810e145475441b5a22e0b7a0d7c5dd27d106ae7f79158830b0bc426a879682a30d6c168811f09da499a0a6c20f10dd046e2ee81038842239a074d28107b6039601a856304ce038621991888197023c06c900e81370364047406988f606fc351402786960eb2002c47b018e110427b81510d8e1b0c3ab869f084a0014044400f81a24652006c04f1dc1002e2f684970ba5002606b9238800717648dd4001801e33f45ea8d9d0002003406d8d090506343413f8d07050a3474140904f1a090006006800100063e249114003801e431467e400180063414000800f19fa2f540998d0b1a020be48944003801e33f40018d0303e601a4004869320ca08c46858001001a02fc5ea80590266046c68086a30726002a004c0031a062f5401e8069001e33f400680a902663404911814d06c2009c687400380d2003c67e800d01462f5400481331a02488c04d8693029a343c00186e90dc641543a380cb00ee01e46838c451a25032e5ea800d001e33f40998d012446053468780bf00b241cc94f80e51a32457c688841122820d82001c069001a003c67e8bd502663404911809b0d2605346878055000600046858393245208c417390d11a35000e5ea814d1a1e003405180a1001207c4001803506c20efc688409b80022f540078cfd1a1604cc680839300d2003405f805920ca002c351811b036a414467f8d070672452a005c07700ea002c6838cff0a6608c2034c00f19fa00345ea824d01c1009e8a38d108003003c67e800d17aa03840008bd5004e093c12681031a0607ec6824027801a02fc5ea8059001e33f468681bb013641cc37186a30d26000405480e91a1e032c68282eb046e1684013858500ce0d8403440cb8002003c67e8d0d03762f5402c800d017e026c351869301d2343c05380090356415c6808b830196340a04dc0011a1a003c67e800d014e028c004807700f2002c6838d130136340c0fe93f11a1e040c074869320ca06145c18d04830b0bac1184103801a029c5ea824d047e3412074c00d17aa00240d5814d24460c2204dc001001e33f46868bd5049e026c68282eb1031026e91e80019a1a000404d8d048197003405480ca8137003c67e800d17aa)) (q (ReplayFast.packedGroup 6 0x133a032c65d0cbe2cd425b88cb1ade2ce4212843323de50148ce814902c625ac074808300ca219c05a804b06f503a600880e907c64a02454c09724f2012c267442580221974591865f166a12dc0b288cb1ade10942948b2d108e25ac04388a909e2216407f90670992143c5f3927900a6058c5d58b91006a135c1df8ba2915319745918d6f0cbe2cd40b28425108e25ac0438b39096e198c2fe8b3f00ca05242878a4720ce0874273925e80cb197432f8b35096e198c30188a909ce40dc264810707a2062403285689153197459f8663269e4ffa423c4b7069205848ce88470b8a0d02212c65d0cbe2cd425b8d6f0cc614248ee906712d6139c2788425167d21ce04b9279009a0262433d405086646241fd82650676127431c85ec908f00441a4816126be4a9421b8537090649123fdd3a921551b36366833928091b362ec843301c217442ad913c86bb47bc3fd861506b90596423865d0cbe2cd44658d6f0d9a12dc27888590992014c43380e507824674287816506720f0c70586392279219e2eb85550a4622ec7de890706664fa2366c65d0cbe2cd44238677096e13c43664847908e197459f84ed1659211e32e8b3f0cc6219c52388470cba197c59a8d6f0cc6322c083858b8b1640da433c65d167e197c59a8d6f0cc6291c8ee88479a6a25aa412c34902c20d023b0c79f25690d7621980e106ba14323adc0111dee4fd401a46cda3de3452222c761254a17143ad42bb869248120d7c5710c35039600883e9280a058c07240b580224462059cc3d25fe4ad2058c259035d028e278854480c7197c7e64061838206340f740258c8648ac4714023a212049200bc55b0baa227471a4011804a018c0308023002e0aec08981eb088a4bf405a88bf004a005c01180b1016a0aec08988ad03d6004418c88e50166028c030936d104a211c9f1886711660864366811f057e38bc1b1824d18a111160128017004602c405a82bb022607ac4568011063223940308ea51152209443392ed20810aee00888a9115a02d4008802501620c642228873104a0aec4334445816a4b9c22288bf802200940588319257511169738011004a02c418c88e500c24db4412884710ce22cc222811f04323062456c4f1016121e62068f2290e70094030828b074236aa3fec1071cf5191e383881a816302c49c642e98cf60d2c83840b1917e02c419080b591ca4d047b040b18022231c45486470f661c6c38384ed016a02c403180611ad60c3442382e90a561ff408c939510f11ff642387fd021621ca174c02511ca211c0088023002e0ba4456851b1b661ff4089810b1b5a0e8462a4db3804a19ec05980a303d60afc01342e9804a19ec05980a30046005c25b91df23b64f7417484cf057e422c0894d6b804a00441a783670fa221e428b851b115a476c0a493e1108d353e28b8c48994b321c63a8249194903b611680ec8577047c15d4c5580c631546a78bfb04922ffa6a7c24b049e36f262ac0631b622fe41268db28ef736f45ff824b1b650aee03082bb18591b36012806300c2008c00b811f1c8a4b9c366806300c2047c70b8c1a8d9b07ac08940658f061b32012c0650ef642bc012488f9836092460c4445827a04dc1258d6a8577018c03084451ca900969c6888f0166028c03082bb055e0db40128be198aa386409b8eac804b2f840124223849638f2012d38d111e0abc05180b3057600440308017004a088c459821718da38bc09b8eec97c302c405181ef01660aec0308017004a23946e8834921fe09a4137cbe11a9e04dc1374dd180ca0c946cfc5d711751dee0128017271a018c05180b30576087c3bd4d85a02213c441c41198692046245cc4f30871210e04981a0907f1e1c3838c7d11b920f632f927c8f330b246cf43078a9a0c1a34fc4dd1ca9162e29892c680cb211c34f8065117e4174083801100c601840fb8729257e139c4548629107a210c43c82c910ce0c34765834f1172231c2c587988d3f019445f8011111e075c41f8867108e1a7c7db87bd0e6639041c4820f054e3d8241fc06100c60c341a78011267222a2032c06300c2019441f93d51f7a4d82032ce83111e374400880651b861f6434591730be5019603280630bba177c6c288b89f0318e432b48f78a9a0fcc2b488f7170d3d8603193749eaf093c6444f558c323bdc7a8c26706853d2602992d08677186c19d80569aa317342e9829f00ad07e60fc8d5119bd3cf677186511dd91eae2ed83e10f553cc67f688e68ab341bc17945038aae411c1ef8580879b15640fd857e852b141c14a42e18a0612541e64295852a0b840b64efb930e25f428d89769ccf052c9994d118c5234425ddcfb5099d1c8e26b84d51e911afe0db8bbb06521c8c35f81529c9b397c7338e4c9def12fc77b4e678bde399a77bc4bd00693b7e15989d09dab15240e385409d9f155475bcd910efd3abe7dc861a9d5319743308ae69d0f04dc76a42e185c20d12738c163097e0412229c07f08a5398e03a907e82cb072c19b81649c8f0d1c19e4e2da18e0c5a713c65d0ed9389610e82171339386e58e851512c9382e2b084370ba938261bb9227113d37fe9c293c29bfb149c2864dfb80ee09fc839474ba13a095a282c5050e96132a024c46f009211aa6f8c54d2515379e21980029bc7258c30a909e9b9716f44374dc98b7a342a6e3c65f0cc2) (q (ReplayFast.packedGroup 6 0x1244258506d928e144c552506b856642c2832c35b177141860f593bb01ea030a2d3c5dd0b4d41765a785151305416e4c8851113293fde093909b0976132a428c4b50a3621425a4cff70a2a2d2246ac5db11a9415e82b891d0a22248282bc5150a262792829c9230a2a279a828ca950a2a251a827c5132539396607a8cce995b396409b8caca08b0b6c0b34e7185b639c2821c01f011d4106492851513d140ee10a89d685df19041774f839f0640da819ca3b0a2228fa80cd10b0a8d405e1908246a00b14542898a92a0074f6c3ea4ff792f214444b64b498a262d227f9c6250ce53fbe1aa89e09fa3162455745738ae63f422a1cea50a853fae026805103513f9605b80229faf0f7c7eb43958cf63f3a1c5c38b07293f5e2a983e71ccd3f46260861a9f9b0f9c6844fc38c2e3f0a46ac3e111aa258a7e1d3050afd1ab68f487bd0e661ecc38d83530d5a4eb48584fb986a6381a7dbc01b01253ed69ca89f89f2f120c04980c29f2b10e401982689f1307841d5420b841617427c1c4b7180d3d5610e89949d5b12dc30d4e679196345270ac37106e602f25cac6db1729367630a8cbd0995366e72f813319691b6e36d84ca82d703d40b54d4f8a364c825c0cb81070d33ee2898e669927156c9b74c45a11247ac8584c2b8a4e10d42844ac797160c5a2d6c23d0b59252e2ad8d14908f043c01a47978cba4112177c94b1b3a1ec43b5879705de0cb44238c2b23f2145429185d9225e28ea423d12f141a2b1c2738a3d1a0a28fc8ee851719f6211a620c84723b930ae897893097b705fc13d4ac783d619ec3128d4f0a920d3c24f8f61054e0e323cbca8b1b3a1ecc38393071481147640d896485df1e5c177851d21321ecc3838ac712aa206c515451d948e0b245ed42ef85de252c3cb851d158f42643de85218e66360228ed12f14550bbe4a58797065a2bbc1aa8a4105920bbc59791dd0a2e1f4474481350a410bbe3cb894b15de29041aa88b50c563ab484c87c119261a246cd87b10bc6177c28e90230e220bba4a5cf831671162e2c591dc8f2f310454544f5823e0b441ad894b0d790cb61968b37151e2cfc5228ac509ea2ccc35287051ea91a961ad8fbb20f21a943cb494b8e263a2438d86a58a2e311227acac505a20d6c595811f0a363a22196c32d0d4a252c56382d109ea2f6e315896b148e042c73d4ac78d4a2a44506893f021636e24a5cb39151629041ad8bdb192605243748e148d4b29bc50f862b0592252c73d432d865a1a945638c2b1f0613d61ad8d9d19261ecc28b871b0f4a052427a4c2b98562a42563c34b16722a2c520835b17b636e40a488ad820e07ac0d146a595821a9450f432d89be22b46ce87b30e362b1c620832d02923e0c649851709eb476c649832d23f213d48978a3e9f072fd45234c41952244bc5064ac79b3a1ec43888fbb09be21ec5378a1f158e2ad43e0862b0aba0bbc6498c5f18821a242f192b29eb3052c2898f588b5750342d54f618cf607ac0134c2b941a30ac4d14f5b9bce28fa7acc7c320f21e92430c1eb0fd621846244d4f9a9e324a70ace15165d367632290990c562a426c0c2b326a917ae2f485eb0179137e1a88a7906a2137c55a43519b3a0d446c08a90918b23148dd4bb19f72059c2158bb09eab4c5c4ef4f239196132a77bc6d5199d0c4615b83109dc324fc2898a889d97029c8d44ec597e2151a756cb371482324454545958b3e16541894ea5815202e40f74e83842a085c5204c5186c63142729d1b1075539062a6873a9aaf39046ab8441087a354a6abcf590892355a720cd591ed2110c7ad4e3d843a263a70cc16d0185385e3b985489c17419c8ce4e0988664672701cf3d1ddd37fe1b68eac9adf013c1f448ad95822cdc57788ad151522ce05580b70172072c0e288b31ade119c3b44dd18396491a243c487070900460088f54977700445dd44538022114a6dec0111ded33460088cd09b6700446ff4dad8022382265ec011197921860088860999700446654d6f80224a4a252c011094935ae008906c801b00440064d3580224fc268ac0112731342600891e2821b00440864b5380222d4a67ec01124952236008888c991700446844c5580223b821b4c01106d1303e008937c975f00449004bab80224e125d1c011244d2e860089244972b0044701469d80221a725c8c01121e52c8e008921c920f00448e148e58022475a05ec011017900d60088034919700447da48c9843a3b1461e48c783b60e22462cfed0b6122fe0ed810b261d22ce00880b917e24a4a456c3510c56121c34448678ab64f223adc34b27f9172e37f878b1f5e15ac12c854b0b9d121e15b89da884b127c28b8b8485230f6c1f180e482cb172c1a140658cba197c59a8d6f02ca12dc03285d70aaa03a43ad8291068b0f840654291802219746b7865f166a059425b80650bae1554074875b12d6232446588c50cc22c8c2128097010e2e840b18435086e141c9138cfd172a0d1457a81b71ff6099c13285c905662e8c01a8baf1736038c24382910582055405f906082c7004425b85d70aaa03a43ad916111ce143c1338265066a303c24e8163006a17b42d283df079d1d6e008834902c2467421b9244884b1974591865f166a12dc03285d70aaa03a40b288cb1ade394c8ee875b12d60b641338e47012e2bd404382b3057a2e6a074c3e7252e) (ReplayFast.packedGroup 6 0x2642eb82eb1eae43ec2a38549283a131c96d42eb8c921ee434587b30e361ec429085d70c8221bc2de852301320f7c1e88e770642187495e9129178e0bac9f491610bba17a44718439134a27b435289b685d7198c2eb85230cf619b473b8259129a334c6bc82eb0752421c14e91db0a520dfa175c5d70a46326c0f281ed071e4a1c2f58e6d1c9a239c68c82eb0842245475389a4929b45244a086d712992f1e8fc8bed0cc2270a4abc49d11cd148687887f310de39dc15e8641063a4af43209129220602644ab84c70c8214841f383df063a175c2aa8c9b18ae2f1c8a88e70978f0d34336853d25b5255e320809924f20af418e8ef11e6e09c46ad4521a1e21fcc43780991cee190418e82bd07a24af4320861d22522f1c84c91f90f7a25042908956978f0af44f68929178e45c62538be8a2a30b648a8516793da20f44ff5165842a32425e3c65f25c62f1a3bfc43307f61dfc7468491009143c6878886e88ab145422a410584ce0cd40828034a2a321bc73b8746a29f496495c49198a2a24628a4c9290a2627fa26fd3e911ce09a405d92a8880f101c27484de9dbf0ac476f4c85846632141248ca29ce339c401a48c58ab623128a2c273268e424213ac2b104e9450e1ee8582a28311fc94a513fa27e25f4288896ea27f14542898b4a9c87085c721513d8bae239c7f68866a20b175c1218e77079938ee7508c7b9c7604cc63d50b9856220627a0c2b71b89369e7a08da722093d7e7b390b91ebd44de4c2851516a144c68988540a1df187c87743cf879e00d2762d2c525ad35e6334941d0252070c7624361a26e442c6bc8eb0807b00f41b051378f8e02e46924dbd8a964792186c30d067d0f3e6de83cea263442c7584ebba4e63aea896c5ff1c853e9e2a58fa6a1bf12743bf4a7d8bbe4ad2276c4ed14f93aee05a8eac9d67132436d90de841701240538e8d0415227e905889f039e0cfa478c515010e23c22d4c55b243622742d442c181be0b026f4c33d06fa346e19e81cb06853046419912d0b990756296853b03aa2eba33ec67d1d3a09c46ff44539a36114c6084cc999923aec09c8de89d633b540f7854885834ea4160437986f210126f6c3f309d63d8a62bd20b283a476a56bc55b1b22401c2e94883910636f42854a7198ae3acc758456182c212f421b850e87ef15841fb8dec880f2b5c203835b14e22ada895c65d25550f3e21b83ce9f4f17648c48f270b993d4e159926c995b32b47a94f7f8bb211ca7bec6770cad33167bf8cc508223df2759c40d1d65390e30f8e429c2700c47094f918b3e173a73fc7830c1215aa73ac2690015384e21b8cb297df18b45f74ded886246226c5c5c506852ece5d985489af3123c2584d77810e09ea674c4f719d1346e68d81391c2530c673a8c30845f193c6bb822f025a362a6bbc12f1aee35e26d3c41708223cfa6c5d2dd181536266c48d8b1bd935e66d2840d1b4d35de09c81331aee10346bc4bfb97f209245fd4cf599ea39fc20c841519dd39fe66a841b1f1922ce0e988b29a8739fc90f8c2c8cfb34c433e8d4299eb3e447d3841719e9114e9eb8c30841b083422985b0a25327544ef891b18862782740c2170f0139d674084171ce9331e28a93d0861b2e2c18647858f0a331a88fc1ed0bd5441e7f6923b11cd39dea0685a127d139b68838c808c9f39b473b864f184d446e2648ce71195440e27791029f0319e47c04d419e3204dc71f43bd877a350288ccfed23661752884cfed19e1331e7b18cc7196d441e78984111e2d002e00585ce99a73fb42ce88e683bb334c0ee8cdc9eaf036c9e34f27853e09a2785c5cf0ba2020405a4effa14a48641d64edd9dba4bdc63b824d1dd93b767858f571db93bf663b8eff08223bf2641cf351e66103464f487990f2320a790d14721fd321e6398c75081231c2641cc8719061024642487990f2105c2088f2090f321e47935105994210246514e77882e103473b510389d627d2880c48f0a8943ee06f91aa99e333c487d932f19691e163c28cb5081e32c23c2c4130f0943fe65d8f7308223d9a6a0cd411eb943ee9818409195d43e611e83129a8332dc2068f62921b1bb412b429787620eac48682972349318e6338d4118c543ce1f3811123993c0678086449bfb05841a4935f1bfa36f483dc8e50905418e831851520f525364a685150a22253a4a6cac90a2625324abd0f315f2144c4ab4acb959614544a850f5927a144c5314bdba1660abc10a8bda894b483c2528d14a00b083c13c4941a00a2504288894488eb19143d987b50f0e11d2879c5150a22256a6e8cc8b1ba200d2878c6410b79418e49985111269410e821846c8a0f141c0e690628b07176c9a18582a1d7086475f50e5841e041c36f50e38dbe427c868c111021e3422866c6df213e04440878ce71a1137460ae8dd11b59431610b8d7ca173103465d48438252482c84d80a50386210a0abc127025203f40ab50af87921322855c6410659138631784e086eb17f41ba50218cf64082854c4b9269506163178184a14f18848a44239863208e223ac61f08e91a0e02e8682a13b016490b4ea78a2a3a9a32ac6770ca9424e2ed918483eb18ac0fa400f8366003a002c1b900092d4e03d8b528fff19843ff508b8bae4e42086cc9b021933f69198cfca0ff129c7d949478216251a83dc513149141c67f6846aa0df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24aa0d8c5650362011c107855c836306c4507862b008e083c7e383d1008e083c1ba90631fe23ffc8e641b1808e083c2ae8047041e0dd428a893d008e083c84c87b30f0e15bc1e9855d1261011e02381850ac641742b18185008e00940d88afb149625b484c87bd0e661ecc37d8bdb20a506c602381850ac6417423a8185008e158c7fc851512e618a432287bd0e661ee434587b30df620244058425064e0acc7d992b5187a1a2422584a9094617940d8827b23aa1aac10886f704bd158e0c2804723f2158c534810b0b19158e8fc898289b70b642b14475804a0614023895d18862c4a212c7b11f761ecc38d893712e625449d58d4f264205243748978808f011c23a842514a111d6023802508ea136c5fa90990f7a1ccc0ed90b31321136e5fa8a2c88eb2fd449940478b7611d416984db17ea145449e906321321ecc3c385e9008e15a4459854b0c7a3ab22f4c3d31261136e5fa85fe88eb11d448c8b4709b617a449e82170a2a0dd248ccbf508ea136c4ce85e98c4a0d4c94244db925a310c5144475804a11d45a3892f143a145433087ef0c5228ba23ac0251366198448c847517da0f44273898d09b616322ddc5e9168e29ec2dd8a0f0c5619143de873314a20d548484a7b8b7617a40128a7b0c5628b493490ea8b7716ec28a85e917422d1c495893d21320d543de873321212e862f480250b762d1c28a892e8b7716ec2f4c5e917ea26422f4c185174215742f48515033d17a68fc847507a617a44d84ba18bfe145448945ff88ea0f4c8fc8a4688eb187423a85ff0bfa368a5cbd0990f721a2c3c9854d008e471c2048b8696930b4c7564acb843a2e5a54cc2b11d0129362a6913891c7177c68348b3949a145449c458d8b1a17f43028e7a912b08740438d4a8e8f132c36d8e110991158e2b18746906b12dc709479187c2446a3a6c5d70e99058e69b81628f0319847ac46cd8cce22ca1aec6cd06b91d3605d8ece8c033bdc81b45bb842e0dd22d3c2b10f0110965a389ec871f029c89983ac804b0e3c5fa802486eb0dd489687ee804b00941c784250f161ee452384ef19c110964ce8d5b14a100961c7912f071e06143c890990f721bc40128991042e0ac412b806d1475009684c87b30f0e18942128641131e37c41e9928b09de26642a5863d0b7e129c01285a70e99109684c87b30f0e189410b8895269a3f242a58641148616fc31e82b124ca2a6485a438f830a10941c78a04880f1804203879e871f2d3c1c78b38880f1c1c8f64095a4f220d42998bb5012a473420344258f22061421285bb11c642643d987070f6a07ac1a581850c82187456589e7107a27e462689bd2062041c0d18b8b0b7e114a565c5bf1741238e4cb8a4b14820e3e277838e8b7718f484c87b30e0e189432e87ef20a63fe45a491ed058e156c756442591c619040c285bb21321ee434587b30e0e2b2c2128ba183d60d2c10a82e51d42041c0d18b8b18f52b2e84c87b90d16299452087d11495238e0c2879121321ecc38386fb0c4a19743f790531ff208549ca8acb239e096492647d18bbe238a3c8c791030a2f1c32083210fa22e8240fc81f26291e460c286410f22085c1908d798b7e3bca6add34d148d1e463c8818514d2459455747918c821e4419087d190c2091c17484e70fa11e460c286410f22085c1908d871de51f461a787d10a2e43ec5c24d19888e03341ea4cc7856209ea153c2a71ec12f1e5028bf513392e8684c87b30cba1e4435b8991198e244a3c8d0990f661c1c8fc90511ff2206c79244259402368421291c685d70b0c8858790830b43c417581850c820c9431e8553193602647eb82d521f12e4693984b71a292b1e2ee886693730ac410a8ee2934343048638544933f0b4c563833e929b2fc476a44358a4e10d48ef47c7a202152238bc0bb0e2d1b661198c8518e51ab611e83168cc7185486884ce8bd7132c36d8dea8b2b3edc18f44ed83d60d2c7cb44078cf6406218fc1eb20c23862175c09910de06142aa83e719360f7c2eb864105d60f9c64d83df1756175c29185bd0c7a165489e42eb8b7a0e2c5d5863d1cce3454017823d098238b46b2429783d619ec1a58296830b0bac2eb8395129a061418f8d1109da101c942431f830a0bac2eb8395129a19042f589b1133e26843568988830b0bac2eb839517220c7c3318ba10f8e0b2431586450f621c447dd87b30e361ed430e9167271e1b640c289b897430bac2eb839512992e4617585d7072a326c04c8011063e139c331862b0c8a1ecc38390130f8f18ac32287bd0e661f1a4dbca5120fe291a3e3c98d131641ac4ce431f863e175c1758395013218ac32187b30e361ed4331861d07ce253442187c70db2459a4a6c09907ce0f7c64d8349129a37442638c0e929b15548a8431f8c56190c2eb82eb072a326c04c801110de1ec4331864106ee0f9c18f88430f8e1a9415e8e771ea6274a3e3c641063e0ddc4378663057a39dc7a989b28db3201405886d680230e541a481610ac23d245d0801107fa36b22f5c5d7072a17aa331c6630c8217ae4378e77057a17aa331c5d7072a0baa2f5c321257917a603286d88a431c1c8ac438f894e216a1bfc53b1d710bae17584e70a4219ec1bf926321da43ec3e385491daa07b44468b9127d10dfe320832105d621bc73b8641257a13bc89442eb8c820c84290867b0aaa) (ReplayFast.packedGroup 6 0x6fc23d844b018e3f823efc7df165628f44628bf5164d231651e85d727d20964525863d118a275c11582150562493412886ef0df9292e51e8a8714961ecc383915913ad292e3ef8b2b0da62a1a402cfd701311f7e4eb8a3d100a2c9c46e82590fbd237610c924d0dfa40743c191ed0c1223723efc9d7147a2014593855b00ca486c2ea8b1b0d8e14443ef8b24900b3cc4699478d8566292a200c61f0c422902106cefd17e6106c2078c72838b36a4308820d0ada3a9433b84f10cae134420087270a6a2ebc1f18d95038a232c18d86ad8c321844356440189e219dc25b9130841b083427884d0841b0af4260878d1b5636a425c840111960fa4106845908c6078c6c88bae841b36ac3c686190c2a184433b81e303d2335c32b831b044208f4106478d897218643088f0d1ff6126466b44019b56130402a83e307a212dc0eb878d080220145198602900b2014525c2b11399201630f88050ade1e0c15892e3107a271a301cc6d1dce104c7764401987a1cb439787870dde100430f85690ade180c4ae87590a220874851899088030acc2008a4b13ce085499a478d80ca1e345778b1d165e290461e85110c4244923c6c61f1b1615bc3c687830e6630f4574883d15d936ae6d485b31b5613046854dab8972184430a85b3236e12ec30c865309a2199c04e90949b5302bc040807f096e1854888867709e215048c487269b4f066c1a64da3967e2bcc1a98ac49afb0c6c31d83249a6b08cc7a3428199b6135461342018c3608040808d3484930a041248dd2946720146be82151465009e33c80269b17085c71e446f80f602042374d8788fe1d52495c92b1a7136063f1852a9adb0adc6224d5ba2c21d348034d558c4208544364d3d9a7a1e9a6a9c61f0f0e1bec3ac90a3089a09ea6a7c67b2239341e10787fe9a0718844364c858d0e07da22dc47726a2116a5f3cbe72429307e0e88022983b167491d4c13841e1c8e84f818488ef11dc21e87ce89af3d3c119c7231cae134c7284223844608cc6098249190a135c60d4c1398e6135c60c42338466093c1268e2a97ef04f497581371ad9010e6d58c1d17ee340c0214bf7983a304c5fb42239a0e135c7178223183d352e867937299c30f2c7868ce099874be42654cbf997e103c6614c999b9a32640978e4a9a6f0ac415989c898470abc8a2454381764382202d163080a14942a1448d9bca123409e81311845341e6428ee698c336a4630812f1c4133fe31d8f7c97cb35545f2840d1aa533b649e84029803375c600840d1ba917b624885ec8627184418946a9893a1aa2242cf13090a3c6a670c4990a8d32ce1f980871ac1325e28b882098f749649cf833c83bb077467643e587ca02620eec1dd0822105c7c24c478a2e4032621d0711b4d0f268b1883308060f242844c39a11e34e2602c8330a4a4124235496d8c7625b23bfc5db0aaa1dfa5f5d0030ce52f1e2eb83949743083c04c4b978aaa002a589c43319652bee0268f2894a312dc5284a7b87c2160a528cff1231928d62ef8a29a4c24b52512c65d0cbe2db250ecfcd0cc5283e2b88662906b12dc2eb85551d5a20d40748baa846b0b4c11a833e8777156c44e8f90844f089c1dd8fca87bb0f741f28baa901318f4404496d8cee45ba4aec2171ea924f61568cfe84730b4c1b382391d5524e615690a88763199c33583b090432084815493782223d2426740498bb202a421784ad009124ce1a5836f1f110c4e30a861906250f3e8e68111021e02d41e7492fa6ba303c1f1811109a1219643292b4925b197461c409b809a026a495d075267524662198d5092032d141f98b5091672464459861f0f5a1e2c48c8901043a159c527928b1489246630f9157188e29aa459cb3b07a62d42404cec701e6468a402c565218920061b388e088630d242ec90bf095217641ed843108d516363ea87070e36163237bd10908d51b5e26381a88d13437c2e645ff8bb210bc248846a8bd341641d545c788c60e522cacffb1fa612645c242978c8219ec0d8859527de0c8414b408d822202322ddc2292436099c01a45958aca158a2c6d03110024f82254c4a9191515862c581610ac246740888ba31b1513b6276859502d9158e1108024894710cc7c144758bb23f6a12fd0a9096e47341bd80e4836306c412f847517ea18ac32287bd0e6616342b18a390c8a1ee434587b30f0e176495a84a31f661774219849f07f636f423545638c5619143de87330f623eec8fc85131b0228c421984b723be158c28b855b1a7228d22c6c92f1b0224f223acbf50362187c5f58a1b1256191432e87b10f6a1ea47dd85130b1a156c23a44a984ce33f2251c64517ea1ecc87a84a2852312dc148900e89472fd49e8865f14c50dd612c833084bf2fd40d8825f0bb2148c0d88beb1452198432287ef0f6643d43c384b70866171c65983d1005e3e9c2b4425f8cba42643d9861f0eb206c438383750ab6109412f85130b76128c40d84a9144516ee0d88bf50b1b284c254c4b70ac5097e0d8825f094612a22b1c3fb23de17749bd44a9a25e24b2251d0990f661c6c40286d70bba096490d43758cba42643d9861f0eb206c4383842506ea144c251881b21321ec42548a5f0d4a2892254c565172e42aa251d0990f623eec0d88bf508eb284c50b8d39096e325a212c5d90a450dd612f8bf512723014496425fa25e)) (q (ReplayFast.packedGroup 6 0x242c73643e9878217241f48f050af209ac76c4a9984da29ae2e48f04940f1ca409c90c91b7d26160528c8110423a8a485cc8101ba22ce751889d814a208609c87af8e521dfe8178dbe8eeb131c6df43cd879a4a8a374c61f0f851b9e3288f468d630acc7ce45d184420af477743ef842a0abc3cf87a10f4e1c1c3778733062b0b9412b813921650b8e31c865283bb10bc37388e6819707744c282e30a262dbc25b80cb162a0acc535831516ea4d5c99386fd0e5e3b4a18ac1dd130a0b8c2898b6f0efe44da171ca0701962c540ee8985055e231c53586210e5a1c1c8f686050eb10776535831515ca0d240658b1512160fbc1a785d116de2de41aa8ab105a60cfc19e815d05c614445a881dd04ce24bc5b2851b062a2b949f7866706921a1c2978b3b180a16d47d441dd862a2b941a4890b234e176c50e83e1213e2d940fe851b125e1a1c2978b3b180a0772171c31515ca0fbc1a7834901962c545bc835515620b4c19f81490ba22dbc32f86210f861dc486582e309f517461a7831515ca032c58a811915620d545bc43ef96f2032c58a82b3070a1cac7dd831515ca0fbc5b78b650a3620821f7cc9723b90c565bc831514d50cae25b8b12862b0c5406582b316290c560658b1506a60e1439987dd0c42032c58a83530cc20e14622872d0e0e1c6c81893e1020e0524332820f01962c541a9831526ae1b7c5ba431596a214445b786e910410b8e28d8b64844f197430f8a9881970c5433d8347019643dc5a840cb94d60cac4c2810b0656261453580cb15620b241f78b7526ae021c28a843b068e0b8c385870d0dfe1b3c460818904b205241a1861905b222a41138acb116514368ac82150e161bfc66343ef8bae148c18acae514d60cac0658ab116ca261440d87050e220c545dc432b94d62f1c5b28b7501962ac41648ec10e0a1c4435e834f202d0c561ad8b7881970c541958b75019619ec0048ae514d640c4385878b069643dc5038b51269a2cea195cbc701950c560658107069607ac0d18b8b07de0cac5b784b7062a114a195c0cb069607ac0d1814916ca12d419584fb0a222bac5a843ef80122b9453582cb0eea40748f68a068657146c5bc40cb819600245728a6b059644dc4c28661164d032e0048ae514d60b2c0658b75130a4d5c844870520f20fbc12c889d040e0cac0a4814b069e2dbc21994050a1a184430c84bf1c590fbe2ec800915ca2cac5b783ef0d6203842198149236a185c30785d10f5e0d3c68b4b2b80122b944c285130ffd032e0048a07130a2b944858a6b042a4e5438290791656096492c820722b605240a58b6f019610cca0283dd0a1a184425f834f1c592cae5038a6b272a1c143b8855522c203842108b6f0a26052c86584fe965308549264b2782164092575c67b230d1fae32e8fbe862b30ac2de831509e2218218ac5bd062a194481043158fd607ac1a5867b0b7a16e418a9035223a2ecc453838f871e12c2543cfef13450f9666283e5197d275e7958f4d049a33aa44ac59f0546494a240cd2d148d088e1118edc888727ac10a8a4e876f13ac81c4089876e110c240933d011118c6173811f0c62194440085b72226426c66d8ec9027237d2400d0490806149401881271a8518c63189049080614940188127186118c62db911321363b346fc813919bd16de73e86511cf1108e00e918e87cb106c2098f7a875b2d4469c8b5481bf3bd479d82711ab900260048aeb0472372c8e7826715d600242aa85d7075a184406f43ad868e0b4c63d83670c622002004cb2500110e6e1cd842280130024291430d87ca275a06fc0e9043d00261b38aeb068e473c13382d318f60c3431886111d562e2c1328ce30472199c2eb85c50bb2037c11085b7150e2ec42848527017a07b41d68009112a0e6c71d48958442249c501899b112a27aa06fc367189a037a186c367068e0b4c1864b25844210940124aeb8cf62baa58dc11111952bae1a383671d562a1c55f855b0c7a0b4c7578367157e473c13280df9ec207ac15f80df20312afe2ad863d16912a1e86c8ce494970e6c5014a3d8c82450c0c249618c3a25824ebc5db1a12435c64549618cca3cb43f748c58a360d7a455c7050e221af41af474f823e1af474487150a2e1cbc3a748a783d619dc8108c491766123c5f890e9004e0da40b080d9018520662a985b30c7246dc5c180bb05463fec69946738bbe2cea1afc35f147918c61a387608b4f0ac41168c1522b10d7e3398aeb0c622c9c2d3835f0cf21f7e2eb8fce86bf169c5968b2b06be2ca42ef87c1069e359c3398aeb054e20622d3c96106be2ca459685df1ace18c4593862100ca275c85c82151452169c595851316362c943a2c3e10e8919ce596835f1652177c1af8b290ce60d3c96689d68ce740ec8148a870ce62afc169862100ca0acc95a80b30f461e7c37d8faf04f609640bf833d069225823b0c2d3229e267a339c35f1ace0b2c1a987611ac619cc3ea87dd0e361ccc9bb826b21611d861af85df165118c6596835f16520f144eb435f93ae28f41af8b270fbe177435b879f25a917d635b876086bf1f7c2ee8a3d06be16cc4eb8b2b080f42e420392d486bf2cb44eb835f0c7a1f7c2ee926520222caa1afc7df0bba22ac4538065150e275c1588a3d0c4208548ac870b0e0a1c3c37f868b1f7609ec59686310ce619c433285f506be) (ReplayFast.packedGroup 6 0x140ce866d190203340cc8dbf031e3a2c073816f005a3c4c23c805f08c217148a08f05257a2f7c8be8f0e808b0ed406684790d4e1d9c84e827d087a4c344838f15092e178478f402d800a00e4751802d209a36fa016cc81005a3c4401c8ea3025e38fc0e18b8b1d163fb48b48f1509323c6c01ec4f708b500b600280391d4641346df812f1c7e070c02c4005800a38fc01e8f11017e3202002c0451a9a031c24f80391d46001c0e190c1025204945c58dbf05ce00bc01480e31d1605dc0348f1300be3204736813d06be3c64298853d1e3600140dc8f1500b63c7c016830b1e1e054c337829312d609a42e292a4805b4dac1cb802d03de0d240d3406980723a8c8608dbf1a9a2e2c745817703860494071803d1e22457c7f68f1b000a3c5202dc299092e443202ccf1d077e06f420181290626165a022cd4d1e0e09fc6a6803d1e223c1c02a826d21763c1201fcf191a8204f48608dbe807b2b2c6a6844907a2127c01c8ea3007e00f4056917d008a3f9a01ec0391d4645f4787803d190201640638073000e016c0b78bb70d321cd415f90d904fa0a4c3518069037606dc78d8d0d1c7e3a2c78a80fb052a482a02dc0391d4645f4787803d1902016422480c700e6001c3e787650ec61d4415f827d0d4601a40dd81b71e36343471f8e8b07323c52022cf0f00fa01fc0408c6b1d163c14236832910fd00fe6a68f07008a1ce47838d4d007e011622487530bde09b478f8f050b92476478a403f9e0e320422480450d2e03049788f130bde307478f403d88fa11ec78f888d1e3500e664081d702721ca46df80f3007200f409381251012077a01ec03903ae04fc78c805b1e3604e46df872901e60324789803d1d16035403784c723b63c4493b803f076a044c156804b1a9a05cc04483d508923c5421d849b1e2d01be0e793e501e6131c7889277024e0b9c357830f02b6188c78983b5007e05bc0e78f0f017202dc74584851e3606cc064805900de35340e4808907aa054c78a843b1f2901be0b781cf1e1e02dc78981b3019201641af84d902a609a41da803f039e3c3c05c80750366032402c81fd050a0fe4078869500de436495e40f183fa3b640f88033076a3c3c03a81d7177e2f0439b867f25e20f5c078843b0ace10e4162860d1e2a3c1c1d490d4850b1cfc3a0873720e64bc4141843b058a3c1a06ac1d7104100f60eb8b8b0e5100e60eb813f1e32016c78d81391b7e1ca406486130c2e03546a68039050a0b9c18282d305aa131c78882a907063c4c2428fe516563c6c0d980c902e63c3c78d8059007a09a40a9cf050512054a1c1cb8b1d1605cc0448ae48553131c788803924ee105c7f68f171fa62e2c78a82ad1d1605bc044428583ae04e46df909b0e5100f601e81c99e1e01cc02c800722d61d048398283057e3c1a06ac1d7027e3c6402d81391b7e1ca4064805901aa426c0e48e8b00ea073c78780b7009601ec78d81b301e60b9c16982d51756044c1d9816f1106131c1348f0505120ca40a98acf09ee3c541e38f13090a49dc3424153865201d428c832900ea054c35f86c327ed09fe1388ed8837b03f486140db889242b45db40d58e5203f409240bf9a8204bc3ba40079902001c78c80a51a8204f43bf4007800e02fc2988ea2817f075c02dcea3140e3202009cf7f05c1003e2bc85b8800f242c78b8f1b08f62ac40038d4d00b63a8c06d8c811e0e00e40098f150882003c15487668027036c7838a990025016e64081d7113900f62638f1080273c7c0098f0701b62612009c90b0bde3c5a003c0071e263c6c4858f1701ae3c1c009803d0bde3c7a01ecf151902242c78b8f1b00b600f4788405b88ee1d943a88d0c807b3c5406a8ea30366035c7838c8112163c5c01e8f0504fe016c3e9403d809e3c5406b8c8112163c5c05f803d0eaa15e4845403d99024af401e8ed8817f242c78b86930e7a016c86e401381aa3a8c0d980d71e0e017c4858f1708f62ac405f8013095617bc21d8f1d1e3e17247828dfb050a1d040de428581ae3c1c1da8f11009e0fa20dec90b1e2e035c78385ef1e3e32043db805b8b0a3a32009c0d500be242c78b847b017e1d8c0de80d700b5001e78d80070026320202dcf07050a09fc5358f1e8027004c78a805b1e0e036c459401392163c5c23d80a507061d943a8869b00263c1c06b80db1a9a3a8c22089030f5d004e142801281834e0406040139e3a3c7c4858f170026343478843839562242c78b80bf0956110421e8d4d1e22035c78382851629001e4858f171e36001c6a680d701aa320478383830bde016c78f8f1d1e2a004c23b8f108707320402c890b1e2e11ec05f8763037b398c595872880b7242c78b85ef1e3e0e0c78e400792163c5c78d847b156202fc0548073000e38fc02d81bd0d461d8c25584491625001e4858f171e3611ec05f80a9014e02840038ea323fa32047838059084e398c595cb8b1d152c5678f80131e39109e01c8ab112163c5c05f86930ec601bc25585ef2702112478f80131e21003e640803900b23c1c039890b1e2e11ec55880bf014e1104255876704da1d8c95e8f051cc601a48038e8b06723c3a003c07312163c5c78d847b162a1cd400780071fda3c542208426962b2ac44858f17017e1d8c255844115cb3fb478a4ab1956202a45728b13a28e3c42572c90b1e2e2b2e20b8c809563))) (q (q (ReplayFast.packedGroup 6 0x8a44c78025041e002464889a2845308a44c789df17ea06744f085db0a4626d44c78db921ca4da2114c9df0452246c4f090990f721a2c3da89c50c3a01941c792b50f520b8c2ee851313ba379c4ec422993c2277c1c78441033a2714312882721320e348e984490f7a127c2ee89b50e66316411483491cb612a2224c9c521321ef4399838f216111064c789e1225e277a21ed0471031109e1598af285770d2419e414d952206740a68427150a10f449f8441151e061484c87b30f6a1c1c15d44418b662a3431685df134610f449f86210882144454484f1110e09b42bc82bd063626e2220c5b3151a177c4d18065145110f631080650a2a47e43ac8a8f0faa16cc546892d1a7210e624f851719ad109e4d1819d084e10e42d98a8d0bbe18840328a290e8a3b8221cc427151e16f484c85530f6a304c310806507c20e6477087a8884f176c4d18869042a0ac41f08a0f0b024704213875b151e18941c691d326d2127c2ee8a6f18b216ea213c5db1346085453c8d6d06b229bc54783f9869222ea1acc62507a90536548814d151e189432287b30f6a1c1c1ac8185150a083c15d9153127d0aee107908914de18841a4883d05ca0b7c5448107058e058415d90bd06850d660a9893f02160b941078abd21e105360a684f111a90536542862100ca0d6449f810b0a2a1ea480e814d05c90d6654289a310d208541ac90110dc213c42888d7d1512229c16e435986b2041c6c243598c420194436419d86b22a2c5208b3906be18bc0ce8b370c8a1ecc383842715820b2c8f689da833b0d64545819d17862bba1accb3906b20fe421c896506b2145c59c91dd158213d41af443986b2145c17382ef166e05bc21c80db23b510e61ac83f916710d660ce8aef06b20b9c1778b370802019421c8ac1068e10f438793fd1c36199221ec51d148110e6520835912ca2ce468986470fa90d6617382ef166e06745778a4116720d2c0f582eb15820d6c2c68d1285d713c4624902103d60d2c29180f102c20564874419d9482067459c8a8b06aa0b246b489da833b10f42208439069222ec33b863b05a60e0445b835909e24a346ce819d0c363ab42688b2f0a222c7423481c5035106764ed82b7087a110421c83490cee18ec1698381167222dc278810f02224a346ce84a51d5a0d7c4d08b1b165e18bc0ce86ad0a360bac1a7836d1701110621e86770c7610e4169838112ca0d6470d8513165e1f342789011127221647568601251a45741af85992192276c15e8222887b10e42138b3688732b0459c89db1d0635b452044318592370c5c48e27201612240d9819086b32ce417388b1116a0194159840114821e8c3d48759245e17942ef85e30dde1cb41ac90150d56276c82a8e8304a220ac7e244279672019431287ef1672189432287bd0e660b4c2188427069e0d9c2438aee886322dc4b28e1b0a262cbc12fc4b704be0a44a0291ef01ea14b46674427916e0d249f393e502b20cf45978511163a10c41328bae87f3231459743f58a9a177c3ea87d70fb21e1c3c4868b26762e1c20485f087af18d42ef83d687d30fcc27582bd1e8d0f5e1aa886487ab19143d987b90df61a2c1e3cfaf01624ad21d9c0bb087105f631087c882f705f410e82b304f618841d982e502f6060499543b38e1e1c1c332872d02fe30f20bec21d0c421bf438186ff203a1cc417282df187a18140be86648733221c89391cc872f0ac415989d285f7114c17d8cc8871f0acc4e243838a8645fa1b5c2b106d308543a591ec865337643288e008627327c3288caa861f01b4185c219055e1adc4864305a13634aa171c5df23a50b7625b84c90cf63f3c81081eb069630ac2318bb3071d036e42c84f11cb1031e06380da857f1c1c39690b313f90aa610e87fe85330ac402f429585ba412a149cf2709bd0a262689297000d0a1615e8bca84ff08ec443902684fb177c526878f0be109b68108c49093e311a134c5b305c5098694084b7239a0354a0241f180120a5a0efc2f7024d073e1f9863083932ccc4628b3e837b01448c841b9a74a15fa0dbc5570b0106ae4b484eb12ed069e1b592c0833b098481e4199819627d41f989de832738547d240eb81d6262410e89aa831f0da4723417787363bca0b9d09b25f2133a0abd09b25f2055a0adc5df27f5054e2be83e119ce198a07dc25927d103e65088a1b0a36284a078c1a5090623b2073c1d30d41038e257903e81ab012c07a81930225033611680048193189c780859081830fd42a8858e817f106420d880e80d318840d5405f8c42085451480b11f89016615e822100b601a402f8bf500b2022615982b11319017e51982b300bd01be10b899280d31e3402fc2bd064a16fc79c405b857a088476f839b00b30c9477140459c6231bc0998e9a807f19ac3338e53076100f607d90c2807713cc7ea40398c320f2a016c4d306bd001601c8ea3190200fc01c8ea3000a14ec78b4007822603e42644005800e001401c8ea3005a00ec640402d805a3c4c01c8ea3038638fc0e38f1b09ba127c736835e807741347948dbf003604bc0928e3e800f001401c8ea3033236fc640813d1e320674003853d0cda00ec788804f210500ee00280391d46063c74581991b7e320409e8f190a623c6c0dc853d025e38fc0e1803b005a127c73680e700ea3c4c0228059007a3c5202cc0391d46) (ReplayFast.packedGroup 6 0x315c0368280819b40d433c8f810cae184c269817901ea09b41188a5b132603b4066834f06b63ec47238a208463047c118426d948e028c07680cd069e0d6c7d88e47143d08c61f984eb100239e484d8df481eb0e7c33c8f8104da412411882c901ea05e426986570c46205c38587050d161c448e3849f0f0a1df4051439f9f0209b4824817901ea177c1af8785093e0e7c80f870a873f08c42698816846303d413683d102f219e41cf892b1cd208c21cfcf8104da41240bc9035029a0e7c6f68a9c873f40d433c865704da3e040a6886101ea19741e886210cb618442ba857909b20f9c4848963022600bc12181f7074e4af448a9171134903d61cf88610cf23e0413690490a32134c32b8611206a376c029909b022603d40fb8e611d2207b408f835f0f0a14d408e850b1eea3dac27b8b5c873f09b433c86570c1e184c308865b073e15e47f4439f84da19e432b860f0c26184432d8fe910c219e432b86111f02196c81a857509b20f9c48488e9022600bc12181f7073e4af405184eb13ed146681a8aa30a3a15940a684eb02f240d45518565029a0fcc7c085188a3b40d45578179206a134c72089b08a33441c7b144f59d1a41ba182c5af25a909b633c88cc82f30c1433c86570c22132432d890910c2014c089802f242a03d426c84d31f0240d41218179257a13d42a4826d21f513d637a83a682f3282449289f3135a1974164811f03ee4094706904d02f234a226fc2b11aed136681a8ff6860b3e0433c86570c22242481a8a1709b2290c182899889b33e0452b44d38cf2195c0838838895f30b467984dd19b512ae49e8ffa895335f4808424d849a2fdc2548131111d093e72a812f194d09363bd8bfb049e09346d844a997ee4ba2252c2b10145121e6348e871c51121670e8c5b025e369221ec66521de1c3c63e4431844231ba1fec63d10cd0fa631591f6800f001c26843b78aaa1c8a16ed01d0f6a4a2416f4295887a425213fcde3030909b66f185b8841b014c1568113209615c49b7411789e2045c82d905704da20a416e86392022028c4f1829509d627b427886770c7240442d989e313ce028c4f2851b076e503c66b8ed504fe44445f38499043a08321dbc9c717e20e0c87482b31e9d0b7608b826d13da27a44f280a313c612d428d8c39076d09b608b851113fe415c82d84f113de18bc16e89fb04da27e45e3910701464b8c1f4426d89e2177c2fa826d13950b764f7882f09e218e480880a3052a16cc27592e3057a27e4110895d1e79045e27884b7086215943a384310aca49cc33b8117090e13c47fb888705ba0ff418d83771a9632b21fed02103d6434c06142dd89e23fdc42c818d03ee0b7418d411784422164087927309e212dc36d80b507fa19dc31d903512da3ef475d81171d66419c9c48d51057a4a3400b85c104dd10c62188859096e13c42428601199e414c28b80f70aaa186c05186230c7218ec82091ff1a72129c3ea89a51322191c48e4485a4e619dc2428487a54a0d242b0448589e221640838677090e121425289bc890b13c425b86db110e49cc1ef8485181d12964cb89f1139a40c43178353191e1c140eb8fbb25be1512243c4f1206a2f1c4d589bd09ea27c2242c85909e219dc175810f096e1b6c2eb8bc70cda369c0fb831b1afa0b5475d44318cee13c442c84b7133a27b428a892907fa043c2188a05014604944fb84eb0bae2f1c33692a5072e369c15e8dfe886313c444383d110b2041c42642b98cba1d643ea872d0f521c541aa87eb070e0ae421844778c76404222dc4fb0ee21ba222bc5b3202111262aa857c888326344cc831907e618c44c440c18c6603020c7cce3031d07762eb81dc879b18ac85c438f8b420f320efc51508ad03f607e81de871b157c2d64105974604120b1c16323bd0dc620b8d1885d703cc4d0429b8cbe214211ac63d04690a566249021206a50740f5834b0086043c45d82950c3212dc175829b01e10bae6249021091e0d2c6c04295869622ec088810f10c2192c810903503d619ec26485c70aea1bd45d980f1052a1a7419b80268147278417589b506be263c1c680250c5e028c0eb81eb138a0d4c647939b020e1cac7dd88592056146c4ec40a3804a19dc1c684410a8a503c24780a3131e0bac4da8371096243ec06c81a5035205240838d93069e0d4c68789c486e3009433b90f70147009433b83710a2e028a1b8c2eb136a0e341a589c506be0e3c5c642eb93c200941c68677131e0dc44d182c906be13c417589c5150e1d3a1b8c025047211244f0837106e60d3c4c7838d06920d7c310867711764fbc4ea936313b205848bc85c52339112601282d30c760e341a482350ec204644cf93e513b208f40a489e106be146c25a898f071a1884012882700ca13c449789d50a224b4a1c6c9e1071a271448d844913461c244c74449804a13c41c6891b138a076c33b89e1104e18ec329898f0216323c4da82d30892216444384b71d5a0ab4029857101c9112648d898f13b2144c1c689c51236042c0ed8065221e429c0c5438d871a11062788024871b009481a89a3131e246c40d901d131e246c310802500ca1ea4180851313aa276425b80db280908a612c8fae804b08a44ef8025041e061471e819c804b263c4ef8025138a15740ce835913c1009611489df004a083c1c689b5131e4da44f0438d93be)) (q (ReplayFast.packedGroup 6 0x207411082151e79065e1a4887b110201d4039825506f20fcc6b081971d29081e03a807300ee13f4103871f042a1bfc8ea882283b30764109c4f1001d07b60f684fe83b32174109881100e601dc1118fdb068e222c27e871f0dfe1d74460890503b2401404c422385da176428a88d8842720dc5e3890500ee237442e421189fa21720f6c4b511dd07661e8807900e601dc460890508aa0f8446c41678aca04ee320805881cb159402c40198032365a056c053209603942198c0680ff01fc04080ad015e1fda098c3bf209503ae3398b3e81cf3b1463040db8b9e300c2e940cd8cca409438782cb05ca08544e0406f8c4e19143d987b90e0e1e4c6ba82de804f15347214017914a17aa007c0e7001e036c00b8131114a10ac265401781ce033400780db01d6009c0378679206a479c27285451aca0e840f2813b1761003e07380cd00de40d407580270cf2003c8f391db09ca15146b2839307420e7409d87470c22186425c86531e1a0cfc24d85b90962124400b413b9fee09a429284b1017609140b3400f819a003c1ce88e90bae04ea0b3c223238241a41218d84827740d407580cd001e0e8409880e700de3fdc01387470c2a12e425b82e122ba08848738223281a1752007c6790a921f1c07584b1014e01bc81a8ff701ce12ac5d98027027609a41228223238241a46c2800f09a104ee33c85490f8e03ac25880e70e8e12dc885413181d619e44a640f180da13ac60640eb81e203ac81a8679019a01bc0898027026204ec05d80a90f8e0e84111940d047e0074047826e827704c407590350cf203340378113004e04ec0b3854507420e7488a8223281a09ba0b3c13b026203c407590350cf201bc089802702ce221c26884230a5602dc86c823f0445059e03790350cf2033408980f101d6009c23184591d7a0e8c7c18223281a14ac05b87f6827719e4066824f0a9104c607886791fda04c48f38549093245740f69147208504c607884ad095503c633c81eb189240841a585c70f8e03c41ca4113a22650742a240eb844247042ed8395019a41a481a812701d6353a07acfed1fa611b2075c39d0085009e037813102ce01bc33c903501d6330c0138989021603d413489ad014604ec6544027a06a0334037802702ce03ac6618679023e35fc085804307420e7472a81131a62466c7944113810e09c44c891351c6d03ae33c8381206a033403781672136009c21182ad0f3608c4075811f1c6e041c0518113185a01ac2c28637049a084c4cb88310592205c10881d90ab1084e051806b206a0874109881503b23914a0690a51c9609ac72a424d8742413412641d9819a028c0b3806f0cf2388c3e381d91ff616dc1f88ffd20460a3472a83911cd5093669882711ca903ae0669035004e19e403781672136108c156879b046203ac74e839d209a352404390f7134908c608382691bc6028c2018b530462269465989ac8463047c118941b1a61059e013806f0cf240d448a811f02ce041c84d84230f3638dc0cf8269124a08c40514167819a009c4899035206e3fdc48484d11b0a186425d83d100860e4c1ce81e511d2059c2ba833f1246245c0cf85e6804f01bc013813189d6028a013c6790fbe009a089c231088208745004027a06a3fdc08980cd004e0e4472a8221204238dc09880d9111104c60138113019a088471b81eb0722395433c8c490f8e074c591826b1c95009e0f5802720421d6c87d4113844240d4037811f022a07ac0758e9c81eb08846bf8dbb023e03aa037c0f50eb601bc05180f50cf23f3c08985d713e1044e03789e3206a269c4c983d3103e3b0207ac0f50226258c1f085db0c2a0a22089c06f0cf203d413489f3132640d44d3891f0216205c38580a30d16278c3e889f681eb01bc4c9891f021627c4426806f132640d44d3810b07a2221c4f7865f209d01be1af806d00de093408980f50cf218e432985b3206a088410c8c7717f2330c0988c18849b01bc07a86790c72194c1af85b3206a09b454e411381ea09340738053022618e4649424d81ce03d433c86390ca616cc3df82ad06be0a04036824c85030854037424d98ee31c4205841518e63f4c63a406f81ea19e431c865306be16cc07380cd206a2954036824d21361efc0378c5105620e84636424d849a0d7c066806d206a330c02183a105622ffa126d035019a03d433c86390ca616cc0838cc305020884126428181ce041c81a940d1986041c0669037206a28440218393073a123452d835b1442391c1a08e492089093e1ce90f6849b010c1d0824c80bb01745be42438aee16e209dc4032092133207ac35f0502039c81a806d01ea0e9c1168107206a04ec7d8824310ea2244017812709a6093c64c826b18ed134e083813117fa4ba41358c188277322409d813118a6444c60d43a79422042c4a140f581ea03341af806d206a0a04508822d10fa295415891050bae0e8c63f40f586be01b407a428186be295c81a8280849b093476e439f8ab63fb42e485b0839b43640d340e78eb6039a078c0f1039a21aa073c34b0cf240d40f58c4920421f1c45d8bb301e212c401380a701cd0a0654f826d80da05e6164836a81f303bc8248cf481eb0854172870b0de24cfa076c65d1469033607a8179206a033450d85df131203b469c87d90d164b52076c0f5206a28440bc8a0d07e626247c080f90792) (q (ReplayFast.packedGroup 6 0x16142ce859f037e11ec051809d10f101be9f485dd0aaa083c0708ff117224104051806f094e0fcc4f14037841e08fc2eb80710c8242ec85e805100aa0c341cc85550bae06e464d905701d213440ee847108e616f425586110b921a1c43385b106660cd4132803705fe0752186c39505760d2433681a90a7a1342178c5550bae036c176c64105c31554162c5bd0af90aee4e99369136508fe20382dd0bba1bf411f407192c217f4302907680bb01c402e42b980e20ae211bc0710d050646038819081f701c45ec409f80e2027a062c0710d5500560388014813b01c411b404d8146085452240378c7a002416985a301f616fc15e80e5009a00dc15d404d8b7e03ec2cc8722806f15942d1823d0c7a0b4c8e0926f2102027410f83bd180200dc02684e717ca031467882c5077903160628b7f195e32c41da8bed089a060435c83d8858b04e429d8a70857749bc15d40fb8b7e03ec0048edf057a16fc2d1863d05a608f464d88050577470404e8c8281cb039407dc0fb14890a361c28af281f718f400480a3057a129410a8ee3051a16cc57982bb0bba03ec10a8faf18461bf41a786ef05890aee1788f3b069e225447040e580120b4c072819d241a0b8452382bb126247e428a851314760d1451f42e181ca0674004806501460a3415e84a505c22bd4203821512c23b8c16e85790dfa1cbc3d08f33083e2f6c7d9847d018d0b8684c87b30f721bec37882e1069e1f042ee823f847e4fa2170c63d058b2384115825085770d245f18a471456426431282b30f7a474c39985dd07120e149f483d503ae0d3c133820f1f820c340c240e58c8200240724291a7d216fa146c2bd094a3ce2144c3e311950a066668240823b3a342f68491023a3ada13cc36d17c109de13b8b610aaa0acc31087ad0dfe0d7c3d193650bba2d149f4825912fe3eba13bc6210cca1ccc61e81d70f5a1bfc159817b043a25dc3ff8d0304f62b5408380831b3109d661d80ca84d7085426f425585621f6a129c6e71e95090e66d865119bd06d60da8fae847f09645944179966a08fc0bc8b730c921ecc1218b6d0d6e298a121c24313fe05e45b9823f0c921ecc383915914c5090e0bc8b7304a643c45318aa902f22dcc11f86490f661c1c107908915ba00244ff817916e608fc32487b90de2083c036824304ad094e5548a6313fe01b431e817916e608fc32487b90de21ecc3838255041e095c844825315ba08ac15b8b0f06ce0d1c4cf42558aa605e43918b7282f309d44ff806d04d609543e5817914c509d64ff806d16da09d45b689ff00da298c10c843114c627fc036831902f305e45544275961e0c2c531426b93fe01b412a8a6304d608e456e826d85960daa135cb7113fe169c5544255961e27fc15b806d047e0af4127c313194d090e15b8b0e847f13ac5ae40bf856e086405f830a834f0d2c0ac81a7034606949f782c4842300241904207858e0aea0ecc55b01c1065e5278087127504d62438135027e30ca0b1c4dd06bd01d627884c307c2424c02885bd208e46440288ce7021e42ec668859b27d101ce33584690dad01c603880730f6601d203cc20f076d01de2ec842f0bfe1732039c6fb23f601c403980758c8a01c4312862911e501ce03a816300f201c414b87b30e361bec039807709fa09dc13c82b1041e065c0ec82070bb2148c40e42078df601dc0398279041e1c6c27e8071052e1c1c0238185069621c4442881702c222b20ecc071076e23d20cbc0710f6a187441e8197030a234a0cbc1d90aaa065a0ecc4251109065e391807080f301c414b87b310ae20542aa86fb00e2304c03c416380ea1ecc37d807300ee058c11f881482c71ecc004871b09fa1bec40e821500f301cc03b827480eb2114039807700ea1ecc37d820704f101d603886450c52225a038c1d900f20844038810b108901c610881d900f2058c0cb807100ea01cc27882430e021b3c0c485130a2a226c4498887096e40dc126c96326ba02b2121c1d90422208c0398077047f0ac413b421180f201cc03b82b323aa1bfc39888c683db1c648584079832e1fb40cb8813032e07b4403807303b21fe403b91d50df21dc403c41ed832e01cc0ec87f900ee475437c907909fa1fd437e901d02c612dc42c8107102e1fc47de8d2f0aaa202a03cc07500f21404401416383da065c408823f096e145446c81d9114201c403980770566475437c870320f21e9c108888b06ba10cc0b19353052108fe0ec88a1032e204403a807300ee475438086cf11fd07b60cb881103b2228403a807311f6144c47f81971022144c03a80790d921dc40f64197832e01e403a82430df21dc4126823f11f5093612186ff0e621be483c81d9032e228403a8077121e0cbc44582b31cb63102121c19703b247ec450423f91de140448742318c761d82103c2151045065e0ec81968123024470b419780ea01cc03b8197108a212445d83491082475437c9079065e218a0cbc4f1032e22ec17682071176175c118823f0876144470588f4847f19dc87b88d2846319dc03a807900e601dc2b288c127de1be470587710462233c468850111bd08c6039807711821bf43c18511115e4d34416420789e2081c43b91fb0e061bfc3d387310cee0acc61e822383ae4d4c2a441978692081c0cb888109d621ea0cbc3490cee081c43b81970c7209a432982b3057a) (ReplayFast.packedGroup 6 0x9cc0e48025029a3af410885df02c629e416980a3094a4b5410a879f0f3a0c1437d8fbb165209ec62f825903020d3c19e834912a905361088163051a028c2ef8025078a4b541588215029a1e7c3d0879d0e0e1bbc7dd939505be094462f8ab5058e08ac1a78f08851b08442ef827381460fbc96a42118422177c0b1862d004a283450f823f178628aa11fc2b323e908460e480251d7a28ac2ef81c9004a02cc45d81db069224c20f8c30b02722f520b1c0a30c5a08b42ef92d50f421e7438a87891f7630a42c98d390c12058c17941c9839217640f841c98392291a0f8c1c9009a28ac0f882b7014507c60e48a3b009a28ac42581f10cd601942eb8401042208fc1a7922f061240cc2b08930847f175c200819d039228ec0f8823f05a6009431d866b00ca0cf419f825904ca170c0a4833b096623c44988119147e40cc22d4211847e175c20081f105a601340e48a2b109619ac032851704220d3c337833d01661e8c2e2826504ce076c8198dfd126108462eb8401039228ec0268a2b03e2199c032922f06120844819423f809a072451581f10cce019450685d70bb210045238a3b0566120491792cf2066145428b8211888a24c20f8c5d703e2028c0ce84a50392019410b8a1f148e3cbc2ec872d1aa628ea0f8c04d145607260e4804d03e208442ec8ae884230acc10e8565009a009435b80a304420af42e8872d061642cc09f8f3c83e3019405186c71b16159411080a3009a0af4252883f0f3e17dc225843f088e3514774845f1dc907262eb819c809b084c012c04d004a0bbc03887b90d1606740e481f1014616fc5a38a470192290c31e8563040f4b542ee85a883930164012c04d004a01c43dc868b0f661bec1db820f014603ae96a80b12499039610a823e804b00940268565029a15541e686d30bba1ecc9f486fb04b2304c926404d809a291202dc6210d760ae2026c05b164203ac4b4821115e6188403281c9020e03940eb8c3d0e5a1c1c3ac85111666162c562804d211103960e481070422109c07280eb12d20844579862100ca09cc33287ff245e3f143878ac5069e096410382de84e7016c59080eb12d20844579851116664b1c5628c45167d0726108842700b62c84075896900ca49fc68182e50a221c2c3838b330dfe1cb4139828d1b4609641a7882481cb0854012405b81ca084402d40e581d625a41548ac51c120844075896905522b142ed8b3f15e6230c0a983e1141e16040e4820f263e2a3c2de832501c90aa61548b3e865b16f40a942a984222bcc1a9833481d703ac1088af3064e368c45f40eb958a0aa454782d304222bcc032817b033a028c196851307de2ccc95a84b7241a03aa196c21115e60acc032805e855308445798709167d08465228341158a0cb410882a9033908462aa832d06822b1452282111a0e427a108c341158a08444b48a451642028c9ca911704d50cb610889690a2614545998b21068a08444b48513166612dc28a8b21148a0d0456282cb033a0cb43e280cb0c7a156c2ec8918868308444b483470682145423a8b2086832914032880d0dfe0d641a08a8e86b329148e782591652028a108c16f148a08445628bc7033a2cfc0518d270432422438586ff0d16031e15892d504f617dc2f180c684232914108834f00122a3c1648bc7033a22ac76042118422091a1a0c06900490cd67a2802486673d1405141d58bae155432090f10b7a0752197c2d91ea105de110817686273e8c7d584f71d310c3632f93f285e3175c29141e7855a4eba045c34b03ce022c80d42e389221c9a16eca751036254215dc09d0b790ad67398cdc849326bc4cd89d12052282a0a6c14d141906ce4cc9089137d064625486e0819f370c5c4848906aa0b24399870f0d1e0e141c38ebf2016033c0d98190806f295c1248b5f17ea032c33b824916be087401b8b0305662d9c6228ad30cba05ec4ba834911d64fbc1558b430a2219b42b08b58849327cc52b821506be00dc58180fb855e01b412b86ed0de61bec3d383c6806f27cc1af806d006e0dac52b403794ae00dc16482cb153e08e4569403794ae00dc5af80fb019600dc5af829700e21ecc3838248806f032c01b8a56849342240048ad281f708644f9403781a600dc54f40d3859218ac648820f030a1ff436f4037806e43c2064c5df0a9a0b9c03880c91b420b8c76d87c10f7209243c9868b0dc62e1c8e3847901a603ea155c21d0d6909fe2d986390ca9077610a87fe836f0f7c0db41d5837242ea070ccf10d0e0ef204ec0890aa600dc39140898aa61c8c03887b90d16027407085db07c20af40448a4714720e5c0ea8fb281130f8410785db01120d6415e85f71456075624f8c4281c302742a98723041e01c43dc868b01c20d645178a2b145a13a4253885b131903864db8a38813b154c39180710f6a187404e80e10012371c3d440e18aa61c8c04e867b0c7a01c43d88fbb0f721a2c2eb80091ab62f1c7f6906321ea219c2ee85f1264a127c28b806f15f6151a04ec63d14a101c684c86450c52296c84c86450c5219242738bf516c600dc13f406f8bb64eca01bc20f05ba1bf43d083c7208e083c11f85d705ba1f5c3d08071006e4fa42ee85f30be20aac15a806f072a274c15d8ff305a60d24761406f893e4fa42ee85550bae083c16e87d705ce01bc06d914905e20f842be8ff3192a))))) (q (q (q (ReplayFast.packedGroup 6 0x56405e40b1802a022456d834900d6353c5b5408980d62dac00a80890696353a044c06b16d6176c2aa80a30b02083c0448178814701ac1f08b6a8113028c530406b80d60222051cb0d05663112044c79f02f2005404485d900f24ad404fc3951619022612c8a6111ba27f203cc5dd0bbe09d2035ca61030227f2033c4a7001d012627883e112c6378c26884bb0846332a00ac00f011200540338b6b0146012458681db0162042c4644067814602240248015161a076c058810b00ce083c15f82e480cf0124044801501462c340ed80b1021629ec89f8b4b221e021c0c54015814602c408590a109de02fc03c81db1c1e34746e2864303ea4f3c9e682830f661ec43dd82cd059e1b2c3b5868d028a051c0a0827100ce01ac0dd818302aa1b0436286c30d6600541d7809f02420fb41b2851f0c1501e68508049161201e470740bf816206c403886b70f6502c60448a6109de028c0248a3103b642840248a311e822652051c921016202244be90a109de190c3d98935014602740c0897881630224024897b19da25c41f985bd2761028e49a80c701450226058808912f60124278897109d610141f98f63124201b41214089809202c44ad84f1011219dc1348979061e2482058c4f10cee012405889091b0a134425d80f10392010c0e280be8393431c6ca40f18af2072205fc0b10b723612058c4f10cee0bac05f80490162076c04481f10f7e03c40368c6318ee3a9410c84ab222212bc5ab40f189e207c43df80bf13f203c44ae8c7683e3108c33b804903920d84028879081e302fc02482ad0112042c27889f90f7e03c4025805303e20f4c4f280f525c60af48dc41f192ba3be2078c9f9000e0f4442640bf8162022427580bf15361c240bc40bf89d601240c884f10162022408589ef00da02fc01b8ced01e2001c02881c916ae0864183840b18e5072633b80491bc60d82078c10b07a213141838b570ae20c447de8ace817f27bc33b8269017e2d5a058c049016203c40cec4eb15fd03c602484f1011206444e5806d196e35f4078800700a2085463b40f188460124106933707c231dc10c8b088163022408584f100922bfc07889ca811326540368a5309d60124518893503b6318c2b68fe7056e093a024c089042601240bc865d016201c43da8cd9033a011c107936900122b24180894e833b084c02480b1033a155415d857c833b02c400480890162084c02480710f661c1c0ce8fb515b106760448213009225742ae40898162084c024807102f2189432e87b519b224d41808a49033a265485c85dd0bbe297c04485bf0c7a16a20cec0090161060610c883e82c702746e5414f80da09b2024c17914c2053c89f89fd042a012406585bd078a177c5b5830502a3041c3d54049829e44fc4fe82b114c202c431e800915b64e5438585d900920fdc3458ffb158e17ca0a7c9fd19b2481c80e8a6101624e540048ada8163084c058814d94c22a9c16489fd01db003c069c06d06d502c6051800f016224d4063c0d3128902c60518179042633640638a130162176c2918a9b14e60b2c0a789a881631974023894101622a4a063c0a302f219741098cd901a6031c0238a4920c602c610784a703e602c492d40c782f2176c2918a5302a2288a051c1b1154a29744bc810b0f3101964d78a0b13a2003c03289eb094e0d5498e406580ca003c1f08cd3057a3b7c1908c8280cb21bc10782490bba4fa42d588e6805b503461d4027882a003a012c0990bae326c0db83e70982252a007c0250426072401280ed001e009c4aa83f91569009e013802d004a19dc27880a304d2019415b81630339003e01380250c724044013802d01460194844870b0d161bfc076800f004a16cc0ce80c70bcd03b6051802d004e01948a980ed005a009401386770e1640743c5814d0a262bb4278888704d20f4498a819c829b003c0168621240d03b601680270146042c0ed806525f60b92032c1c9004a083c10c90950339009e0138af1004a009c0e4806507f22b0c0078353066600b2032c02509e2009c45e896700ca144c28a8b31163e216425b824d110d0196016806501da0aac0ce40ed805a0604051400f804e2cf407681c9004a0a54012802d01da028c0e48065033a2a44278800f15ea36bc1a883f902f625aa076c0ed12da0092076c027167a009418c80a3005a19dc076819d15ea08640a68651056e058e41f872d0f3e088c859414d88ee0092076c025016718ec22b402d948e00b40128027148618e433b84f1001e4892016c35f004a19dc2788bc31456028c15b81c9005a075c0ed85451262145c9528b8d143d00b65158025004e290c27882b70cee09a40ce802d143e2e3421c90fc805b28ac0138a43004a072403283f9126200b405982270a2617747ad8a3a80bf31e474f81331c7100b601690b2809b1c4c35e402da7a21cb2013c14d0b0a0094032804d07020acc013862d0bbe028c15e80ed02c64b545e28bcf24761e743288bc91f762f340168670804f009c02682b3029a0194051805f148d058e51482bd17a1009e0a68065033a009c05140c5a0aa0312026c04d02c50606032829882c728ac57a814d0c4203b4051414d809a053457a814d148e0724051821507de4b542ee81630e161bfc2e583c70339058e1f78215055e0b940f8819d078e1bf437f86ef0e620c520a6c5df0422) (ReplayFast.packedGroup 6 0x15e400781fd11963c8c30d80f102520414343863f017e43fa078c00f01722fc479040ef977647340fe80da81cb00440de807281c73f5487f40e189de003a067c07300d61904063c3e11a1616f41f08d0b0642003c66983bd19e201d429d817325b502fe7fd85a50926239a03bc06b0c82003c18e8076802301ac5e3801080ef342c03b8cf0802301ac05f8073018e0f7c1f3821f00d601cc2bc86410646175c2aa8c9b03fa07ec15e93e901b64e0c79c85dd0022352c3e08396818f01ac2eb8555017e01cc3208d0b018e0074017803303fa07fc2de829101b6166c75d40c780d6342c03b86410646175c2aa8c9b017e003c1e780c70c2212e406d81d5181203841a48f26818f031c03940bf8c8201ac03983e102a6176c0078bc7064a05cc37b8077077a01d4042c53b25b501de669910680e70edc035c13b001e13bc14b80bf144a0054035800f00e62abc03b866b010a3f4472781eb020e14440d193bb169e482c5b190a908d2119c08f85950c9d01de0358297072a0212039c0bf052e47a43d987b5019e1ec43b580150c3a0c340398d0512e501ce03580bf052e47a43d987b5019e162408380150f621dac30e883d01c642a438d800f069607ac0ab81a302921e942ca80731a0a2b42039c589020e07ac9dd852300ee01cc233822e81c734145a040cf8cf60a5c51280150c3a1d6441e906d230e2a5205fc29700d62c9406787b30e0e38cc083829700d62c942b180cf0f661c1c25b84cb239a01cc16e80bf128e0d6c0858982817f158c25b84cb239a01cc59280cf0f660a5c03580bf02921b72039c39503d601ca067c00f09de344432140bf8e0e1c6c9f082dc810b2abc0fa898280d70a5c4cb86410b7e003c320832105f100b600a802d0bae01ac6db93e90aaa342c608800f023a43fa035c5d7096e01ac2aa81b91a1631548e5406b8bae12dc68585551822003c03590fe805b00b400a406b8cd23f7429c86d5099500b6334886f0aaa175c0dc8c9b277e2e448e0802d006a42ec7e182090cf637a201fd0ff001d00b643785d715ae15549df81b9172200b4007803f1fda01ac90580850a7243fa042d037235e19ec00782bd24924e0c881406b801e19a48ed8fdd0a5e03ba016c5d7071e00b201fc6691b3d005603584f1019e01ac33b8085017e005401f8a7f001e15041348b0b15fe458c07240cf81c602fc04280cf161601ac33b803f14fe003c57f852501cb044c99840e389e201aa067c06b017e005401f827e802b033c24f806b017e02140bc803f14fe003c00a84a715f219dc2788cd727de4d7455c837722ba0d6c1f240cf817e021458480e307a2033c51840e3807e021405f8a7f15fe047c0b989cb001e01b418d8c20819f021405f89cb04324b8c40740bf842601aa058ccf1001d022e1fa8d38807f00fc058806b0632005433c893304720ba418f80d709d900fe03580b1063208e400a867912660d2c04588e903d600fa059c403209242ba058c0851396003c03680b1161601ac2788aff09d60fcc66d91630a4a335a058c08500d602c40598b0881630214007806b139601b4278819d010a28c44e582190aca088463b408580d602140588a5d0cee003c52984eb017e284c08f84f11fee09a473081cf14bd03161ef83e7175502fe058808514ba02fc30c82d5018a0264063cfe3043d031604280bf05a6288c00780b114ba215403583dd149203142d9899514be0adc50a879d1f764d9c0bc40c590aa175c2aa81b907be2eaa05fc085001e02c452e80bf0132083c07d8994817f02140588a5d0aaa01ac31d861b001e175c42a8381078602fc2d98579132a297c60884bb07c20f9c529803501b60fcc10182bd0db102fe23b806a816302144ca82b70aca0e0400782bd044225740368c6c810b021403584f1043a15941c0822125c60af435b8eed0e5a0e2409f8c6c810b01ac33b801502f219743108085001e02c42d980bf13f618b42ef87a3047e26ec8d38116817f0acc10a80bd80da095c37686f30df61e9c07540b180d60e040c8408585660e0415e800f00d62d5c27589f904420854701406b810a01ac05880bd1352272c315899507d21f5c0bc8b7b019e497205ec06b0162021405e8a7f0da61ecc383808522b228c205ec17900d602f405890990f661ee437d868b017e0f1c10a8a12817f0adc3f0806a817b021402c40b180d60214058808500b201ac51880e5139502c602c80710f721a2c3d986fb078e083c0b1408580d602142b2801501472bac2b14085810a2f1c00a409f8aaa175c06d90070766356a044c0db0526098c8034085810a2b640048aa513f201ac0bc86250c8a1ecc383915914b9021652e89f900d605e410a936880ef19ec0f58c492042069c874406b829a01ac004807700b101ae56d8a6100d62d2c03b8b6b001e0f4c69389fc80ef01ac5a58067002a2f1c58682b302f201dc56d8d3d1f6501de0bc8015069201ac5a588f90bae003c2538a6100ee032c2ef862d0fa247fc5f7879f0f4206fc1a786fb0f120e5458690db07ae0d5c169833d16b6096428f82871f5e2ca48ea87e7010a031203bc5d7002a0d2403b834f072a0c9411a90da80ef003c2eb806b1696129c00a931d013d01ae0358b6b0aaa00542ed817911fa028c2c08077041e022456d80b1161a038c05e8aa70d62298205ec34905a6385419e93e504ca)) (q (ReplayFast.packedGroup 6 0x1c8c85d93e90bba01c43dc868b25aa02fa035c0c900d6002409d40c9808e0d2404e86410bae155407281d50b7a2e5c9f481b9054a33f2023c09d017e032408e80eb008e4bcc53240eb823a050c02380eb042a02fa075c0bf013a03249b48c9125e62aac0048ade808f011c04e82ec808f011c10780bf0242027473787b90d161ecc37d80ea823b050c05f809d1cde1ee434587b30e0e1bec0a08047023a04820a0c09d017e032432080110b7a0024224814114d20b2c5714143817e027473787b90d161ecc37d864100b243c408ec20f01d501ce05d8072813b047404e806a828303248f68a68823b027408e81218c82158c02c411d80e21ee4345863d013a02fc32080590b7e0024103409d813a0042072d047147902fe090811d017e004403887b30e0e19040a0810701ca050c1728145041e29ea0a1c11d0242004403887b30e0e050408380bf01ca02743da86410c3a262c330830105c226420a0c11d0022027409080bf00e21ed4320861d0b7a1eac0a089131316264433083008283047400880710f661c1c090809d21e2083c32085bd0f5602fc8448145122d039607289128243004408e81410242176c32083e1001e027460285bd064a3d7a090c1410286047400880710f6a18740a2898d13220c042fe8120828b02fc023820f002201c43d9870722a5050e08e80bf002201c43d987071226050c023820f05be1824494809d123e003c4718924828702fc489811d002219042ed83e1001e373c04e891f09d2083c2de81511a4105060048010823b02fc00880c9132e248c09d811d001226f208ec0710f661c1c0859030817f190405f8059014602fe5e38011013a02fc0c28141030a083c00880710f661c1c0d9811d26e1050600880710f721a2c3da861d028605840a04143869211fc8044141802a459c41e89c714fa27a205fc0110c8202fa090c5550e46083c1ea411d8c4e0f5208cd20f1295044e8e68014820b0b4c81e8d1b175d0396818891681c7142400a40c981c617740b3829700e21ecc35b86fb0f0e159430e8563019215ac2ec854b072a486c1fd8259002a49341868912819315940b382970ac6177403887b30d6e187410b8e25019226646f385d9002a0e5407240e381c6059c14b80710f721a2c96a87b30d6e2672071c167052e01c43d88fbb0f721a2c32e93250a2e032496a85f1093e059c5c2867b052e01c43d986b70f0e1594489856313324f44289863d0a8e00540f291db01c62afc30340f1a3b60052071c4b724e64734854837b07a22eac071856881cb0c340cf40d387a6003a062c4c11a2a0c82034c0c50ae5015602a915480bf299c02f8ae10596003c0698a0280bf01a402f801480d303c44c0851316ee03945888009155a19740348a6681c340b435e405f81ca2c4453380e1068e19ec07889810226052408291df02322d34921805f2399046628a910f010e0622082cb7701e203945888a6701c2260432e8105169a145494e8009155904160728b1101e20d1c7ed81050a62044c5c585bf00be114a089c0f101ca2c441a38fdb020a2d842738b7714ce03844c084b70cba3aac2878aad18ae4a7408f851508522d340bf817508c2347a082c4b7110e18043a3801708ba143a070c0e101e303c40728b1081e30e04588834b14ce03c433d81eb155a0b24501832122b20eac382834f0e221af45b0405f94ce003c0838a0300da292c11082e518de1c3419083250d1a0e040788105002a12dc21684ab16c231cc2758c77028e050c26381d7022a1374643852d00bd041600484f313022b840b5814b186d03c6588867b069603c487b8c4d15c22d3450182b114ce292c9ca81dd0e161bfc34594090bed03c6588867b069643dc5338015169a144400480f115c103ee6c9903102921c14348850a81e3292c3ff40ef8c421f0a034c069140503961c0805881c7152c75640e18216260206dc1ed2755033e11d800e81130f0c8254049803208345d78548806f00dc5808a2f0112272410c81810dda34dc11082bd04ae1744771800f1e7a194420d84190c063bac1ff8ee4806f033c01b808911320122067c0890bae0fe451780cf042a2722067cab721121c2c37f868b01d6272201bc08915ee033c3cf8b070cee13c40078269006d033e51787070bae0224067895907f2036a067c0cf0c42330457b40db956e4e544e440bf813a0cb201bc7d1006d022658280bf00220224320809d065a2bdc00880710f661c1c5178089013a43c41079089156e00dc3da861d160e1fa441e834f02320052067c65d160d022604480bf96022fd4517408992b2038404485150a262bdc1a28014811319243da9209160d021618d865880ef18dc3ab407384ca063a028ca59021625da016d02f024a12ec2674011802201cc0de864100d601cc067801103ce00b42eb85231ab601442aa8c9b01de15e403b84b718ae42ec9f48085040218fc22981c1223d021681b91db0a62114a03bc5d70aaa0222028c5d70aaa3fc47f181b90b7a39dc06d8611073d00b6035801103ce01cc3208323005a006c1f38051024e13440428076805b1904191806b0bae155464d80cf002201cc00780e501de15e405f834d0cda356c0168fed09e6038a05fc06b00e6033c64d85550bae039407785790c820c8c00780bf01b6446481b8c5721fe14ec9bf40bf99362e8c2aa85d701de) (q (ReplayFast.packedGroup 6 0x3f3a020c213020e114c33d824d00a2019c020804f025e31740f680cb0b7e13042a991f107ce06ec062404f982e086470f40418426041c02884530cf6093409c812d0082309c5eb81ed00f6013c06582510aa60312128c2130b7d03169d780c4849b15242a287250085061e0f58213073a19ec125865d049a039407d866d030a175c03380111bc2061a126c21303d6092c32e804d0cf619b42eb82ab002102f610983b10752148c1a780111bc2014402681d5049618bc703867500d6145c9a480bc84970514085812084933dc427b8e8e8203038c0f081012841090e6818196847f2fa407241df809a1eb40ef875d089e08420efc04d0c3e1eb411f875d030a077c072423f8c3e10f20bfc11d019235c40bf419180d6132a09ac135090e3a140998cf6807f084c0c8403d807a32ec01f8f77042e0ffc7b3403f9976090c1bf403d9ee608fc7b382231eee00f4296915f007d00f665d803d04863fb475c8f670a7608647b9423f9fda457c11f8cbb007b00f475c8243898e04e46ef403d9ef23db426084c701c6377c27b812f1d2600f4732423f9ee63ddc0fc8cba846b06140ab865d0555061e0698be881f701342128173028a03942ec80fb07c202640c78d5b084207640a5829b09f2425c2fd877900f21c841ba40fb884a05cc0a280e51bc203ec11a829b031d03ee117804d1452032205ec04d017a063c0a2862f1c0e08d43cb40bd832e051405e822f009a039433286d1030e052407d80f0847701ac07140bd847605d40eb867b045e01342a3849f0f5a1a2c05e85f68477013407281450cba08e6332873303b7076c61e4235828a17742ef80cb03b2000a117c65d0289003e20e800e845710240074223881e003a10fc40d001d0866208800e842f104c0074215882e003a105c419001d01b6036800e8403102c00741f98836003a0f8c4eb001d07b61f9800e82d313cc0b4416d89e605b200ac50b00290786287801483b310cc00a41b5886e00520d8c527002906ae294801482c3058400a41a7897a00520adc4bf0029053e0f081a680e7029c03941418dee003a07dce07031d03b628d818e81c3154c31e8046817b0ac406440ad8c420332045c621032e2e9a03bc26b017d0136056804d0a2a06140f684b7011601dc05e810b05a64834008863d008e152c39d811c817b02b40268515030a07e416580ed023901de056804d0a2a061410b81ed031201dc0fc86a50e0a206a03bc0ad009a145408e80ad009a14540c281890592060c10b81ed18ae0c8440d87090216047c38281811ae61c441a386bd00ee0d3c2508e3104963082026c0ad02f2085c072817f009a038404e80bd06b6050c0a0867b23a2175c00890eb0e16034c3c590a281c302b40f69273011618f407081f901f620d400840fb82fe0394056817901a6349a026c17f01ca02b410b809f0c5e07b425b92730116013404e8d0101c207e407d8107239a0f447eb8d2700210136072809f05920134072852102fd038605681ed096e022c31e855b008d02f616480ad013e085c1aa82b301c102b6045815b029e005428985d9017a004407281ab028619ec87b80ad073a06c20a7c32b1bce07640178f26815b24e40ad800f011602b40da80150a2603940bf814f028106d62ad826107c62e42056c5d91272022c8b683210362144c00a84b704c2315c1f080ad25b506c6007817f017a01b42df8cba824f00bc211812725b506ae10e85f50bba30ec12c8faf036a39fc37e415b8bb2148c05e80588117022c0ad81ed001e07c41e480cb042e177c21a811d0b7a0ac47d08fdf1e95056e045815b001e032c10b8515013e1f443d087491b920f440d58fac82b7022c0ad82168117003c06580bd0022022c00a851304020482045c08b096e176425191ef086614b4105408b817a004406581b1042a0054289809f002a003c28d808a836306c4090851304be005210bc1210a2a055a0fcc1470a2a05020adc00f03da032c00885b50a9a0f240ad800f0196060c47b827d07a207e2100c2010115031e8dd80ca817b02f41f085830b7a06f43d540bd818e18f43f9800f041e294400a851302fe0ac405e40c7818e1fca10ad27304bd03e607c800e842308740c2415f82be005202fd1dd00290046008805e80cb00440324079802201e2028c01100a105de0088176832f00440cb4207802209da066c011019906ae00881aa833300440cc420180223bea065c011019507fe008839a83eb00441d641f38022110a0f8c011120107b6008913e83ab004475441cf80223b7a0dfc01114ed06ee00888da8373004442f41b38022228a0d8c0111221067e0088aa0833b004456a418f802229620c5c011157506260088a96830b0044527418380222d120c0c01115f905fe008892682f300444b74175802228da0b9c011144d05ae0088a1882cf004454041638022282a0acc0111631055e0088b5482ab0044573415180222da20a6c0111565051e0088acc828b004453641438022257a0a0c01112a504ee00889c0824300444c3411d802227aa075c01113e90396008893a819300444cd40bf80222742051c011135d027e0088976813b00444a44071a11a0052035c4b70029011e169861a803f0adc5414011802201ac023809d0c8201c400f80a30aaa1c8c87982c5013d028e32080a280e3190403880a380b2028c02340718aaa) (ReplayFast.packedGroup 6 0x6dc03f85550b020f9c871805f069201cc94a810f008d01ce016801b041e01fc2aa858107ce438c0db80e700bd006e1ca802d00be0d24039801b0a2206040c281570d62062416980c701ae05243bc87dd0306140428d862f08420a3c3384073805a0f840398075011a037e1928140811b00b403f8153141e0f842c083490a7e1a1c082808d03fa1e4203ac3490646227c0a0853f190901ce016807f02a6283c1f085810c3247c403a89628037017c32f8349003605140ac86210eda19940a682d301ad006e952802d00fe017c1a4807301be006a073c15d008d037e3108175005a01fc2fc811101be140c5d140df80be0d24063814901ae1de407684fa81af0acc399870301cd01ce02f865f0692199438180d7020e340c0ba922f1f5e0d3c8df807281af4a9402f802d00fe0d2400dd3af00364a540ae8555008d006e00d83e7143a13442c0853d1fd5020604081e081230c840bb402d805a0162039c16b06aa05d2016c0910bb2035c1a4866703d6053c004809701fa156c016861305b23bfc0398b850d52467a039c1eb069214b480b83370906037a016c0910bb2040c00480970ab6199c06b814f03d600b4039810b170a468419083b08217467c283849d21da175419c8f6081fb03f42a24103828a004410e80910bb2055c06b865f0a221ad2073cf8b1f5d02461ca8058808f00d41338f0b0ba6125c45c402d805a0e5406b8047002100b606b8011005a024402380df83d6030c3b98b84808f0d2419f834f0c3e011c06f80c70301037e32e851126c6034401b40918692040a023c61f043a08449b1818e805b0d241a1833f053a4e8406b87e3005a14c447285350932011c7a480ce808f0d249d0833f06860a7406b832f0cce1f8c01681eb06fa3f9c2988d87252a024458d85c30b820d249d08119008e032c17e85df01bd00b6016928281af0d2406b93a101cd035e1a48161065e035c30c82db03c2020401a8103890607ac02c40fd8f8e467a073c34902c201ac49b834902c2035c19788472529031e1598343067e09641a7917a812717742ef8421018d017e0b0805f072a008202fc3490cda0e5402f832f01ae024c30c815b067e0d0c01a829d20f5024e1a480e701ae0cbc00a81e10a5e14dc0ec81a50346120c0498c8b006a4d640798db303ed039e30a861702ca078202fc1b100bd035e0d381b503c10346103818e817b09247b44001800202760268242812f032c0088013012e08743a140978022032c06483c50289023e2ef8162808b025ca0e808f00f619ec19085e90cd60d2c19081f7024e4b6c3cd84c7008a373c0ff4097811e01ec33d83210bd20d2c04b91b525f2005204bd2db0c0e03c2047d0d903ca06ac19083a9039603c203dc009011e01ec009832105e208840ff8db5024638c404b81eb0089025e04e811f013d01ee2918347002619ec00490f70bae01ea047c67b03ca073203dc16f009a0c8411081ff1b6a2ed46a3819700a301ec3108817203a021c028407b810e062202ec14502ae034c4264051a40e055a027c13317b900f6026822f01ca065c6af403180ce0612016c0a9233d004e016803d0426004c0838031009e01440f8804d0496197431780fb25b604545c580f102fa12d4068876f09c500b633d8013007a151c0838031009e084c5f8824b0cba127c026810725b62e2c01680f107a203440bf8bd304a900f610981070062013c0f2803d09a200b429d805d00f6019c150405d820e00f4267861509a214ec02e8d4f213e4484037405d8426041c018804f007a133c035865f009a004415580fa807b004c0f28213020e00c4027805103e20174265853b007a034407880e317160a8403381d900f702f40c2403d8426377465c8f710252049410c82d7007a3d942cb85bc80bb01ac26080d11ee9004e08380310026079429884cb0c221854011828a802719ec083821300f600c40278051049618bc02e8517049a004c26783d1011e025a05ec10b02f1025e125865d009a025c05e8621021605f489581790ebe17740338103089d02f60c2819700ce356204bc04d0022378411a915700ce08fa047c107042600c4027805d0cf601ec1268013099e47c42df803c802722942608465002611b46ab817880f714b429a824c80bb041c018805d25b614c4145405d8062041c027807b218e00bc00d84bb1e4614c4047809701ae47c405e404f83d60d2c0d18b8b25b500c60c3867b0062041c109824d0642013c02e84530b7e16f42bc802480bb19ec2a38213020e133c308861900d63c3402e80d127760d2c7e7800908ce068c5f893b881a3014428d824a80bb0ad402e8c2f025a319202ec107043e04e4242404f8062084c19080fd20fa0c0c17f8107171603c432f867b0a8e084c12684e7009e00b45f890d91ec20134028824b25de03bc07d404f81e2130401d861b009e0104036813901d6058c28d8ed6808333e46748c4e806319ec0838213049a0e042968041218e2e2ca0e81d1005e00a40188303005a4574073813901a2017466f40d18b7e3f5c2de405d82720bfc0838cef189e0bec64680d108f205c40d6805d2275039e60f804f1da23b3410c8c66809f15c42df40418cf6041c126852d0082133c308861919c2039c0278485042a08ac62e404f827204b4612822b184d0106083915f0cf6093429680e708a60104109867b0fca)))) (q (q (ReplayFast.packedGroup 6 0x19c007804d007a000c008865d001a01ac00980310c421eb434581790012016c0a3818901c229f406540138022197401e8003001e0134006806b0036004c0c280090c4203bc02d81471a7e48bc7dd818901c219bc0fa40138036021c009401b80221974007804d01ca0acc31087da80270acc008865d007a0034035800f115201340008239174e0e0c5cc4011807a0034035800f115201340a28157024218840438067056608e400180011752039c2eb85550581003e001801101320f44006806b0aaa175c07481b7007a00b40278045006a003c1a9801b0025003e0008147001e067201ac00300d615542eb80e9036e21bc04c802d009e0004017810f02be01c4607853103421fec92b80a71cea0eec03980c5257a019200dc00d00d600f40278003005a155400885d7036e03a404c83d110de00040228353006a006c0a480f1218e06c42de807304120c741bb88e50f290116000815702a2003e0f880671f664c743d081bf0e92345400780ca803700040e780da8023411c001800d008e044c2bd801b041e00040e782bd002200041928044808f00340358003009e175c023404f80fa0202023c01b041e0004087800d00d633446be81cf057a0044022c06d193d00460b1813b0022032201ec00d0006176c1f0809a804b000c82390cc801b00340818025001a197c0008003007a063c0a2851b056600b4018819710e61f6c5cc8bad01161b94086403d804a197c068865f0c421eb4345803d0a36055c0338fb2807b12d432f86210f5a1a2c03192b508420a3c0014025801a009400183e117420112012c73101ae013432f87ad0c42076c072400d801a009401e8154808b0acc00186ff0d1609ec7d98083093e01ba01ec04d0a22000c0a28157219a083c844870b0dfe1a2c1e38002804b00340768144801b000c0068025033a05cc31784b50a361884895811b00c5009632f800106a6011c7dc862100490036026851100060004006819d028e146c2ed83e1219a083c01e849f01bd00f60ce862f1f6640343cf80790df608a2006c511009a000c0128011041e43340068182804b063c28d8b8e802700c498e400d85660032008d0890e0a3eec1658353186a35a40a480eb0c5e40ac28b851b01e100365c680db0a2e146c0a480f080130b2c593400380b2000603d81d50002023c004818f028a05cc317800d02d60b441ad8003030a0094064804d01ca02540cb82b1044e00442eb80670fb62e741c58b9e8013004c012804d00110096047855b000201ac0f58bc7008a08840ff863d0c36017c2df82f71c75002631081d501990006004802d001219ec8c3800902de000404884b50cbe004c0c2815703e6051c08e86210c5e0ac46aa82e505962f1c385870500221bfc34586811a4e09ec2a7836906e217da004c0010cbe004c0268025001200f40568184807b0094004804d0cbe004c05680fa804b009407d804d0cbe004c01e4025809a000432f8013030a05e40c480a300a21432000c43b0002009433d81eb0642091c1748fcf0d9a43b487d919f0a8d009600085110122004c0128523009e051407280c9044e0402027c0130a22000432f803d9aaa028a012c65f015a05140b9816b01ca0d6c67d40018876144432f8013001200040eb81eb03ca14cc0b480ad007a05cc072819702962e4a000c43b0122197c009800106de43647b08095004a013c0e8805c804b19ec21d800121b20dbc7b08095017202ac047863d0026079c5f888b91daa009403481bd1b11013e11081ff013a34ec0278d228003023c31e8001013e126406185bf255d030e000809f092a255a04fc43b012219ec009854700ba122c24888e6800319ec21d80fd0012024432f8013233e151c25880d900ba009410791c102da030c0de8000804b0094047405d802216fc11081ff1e06146c02e409182a2063c33d8013012200240ce8dc1009a14441a590f7030502460c78621033e0b24082819d0f02027c5e385bf012104160c7865f00264094081c02d0099038e0ec823a812f07b46bd408f812e16f443780cb0b7a025c82384030892023c08181ed01c6063a081c06d19bd038e8238403012e16f4224808f0026083c081408f819616f4047819901c63e8427a8f9882070ac4172870b0de201b412b41018bae0042076c16303ba055205fc0bf0315035e2ec801a800717640ec855b0006174c2ee825917d5026e0ec88e70aaa174c14f858101ae11c4803801b0135003e0f6800e817f077405f40e790e62e6a071c0670239035e0ec846a81474a7405140c7a0961322046ce5f1ede04dc65a407f83f232c203ac3db17561a7202fc1ff1af10036193806b0ab618f430d807f030a00340f0810100ea1c7c345814500be0d3c1a9806702ea0a9c2fb400d864e01ac31e807f001a061203fc55b0bb207646a8407580d6156c31e861b058e051400680e303c2145c0a4818f0662019c317825910a64032006c1b9064e01cc6f08011028a10ec035855b0c7a186c16b8d010cc210840da894b00ce034c0ef8111099e00349dd817506a64c72039c06b1a0218f42ad85d701d235440da8e6680bf1c843ee806b028a017c0718517193a40aa02fc06b1a021c7c345875d0e3a1e0c0dc8421036a2e544a58fe300ce009400880d30ade17dc1388450808f063c01b82b3077100b600d85d70059006e016801b041e) (ReplayFast.packedGroup 6 0x23432f8ba5004a019c0609025132100be002800100ca00c426480cf097200140188001010201948ae8540805b0014018800100ca4d74009802f209a00d4016818d021e044401b80f5019d00de00280810cda01949ae807708ba131468081e100ea3fd4055919f013500b60028001010200d43368065006201dc04d802d0072005c035845d03c100d6002800100ca00bc0188013209a4d74335805108de42dc262894a8063001402d80050002019401a935d1fa614d401b84d1218248fc05d80bf018e07c401884af1f36087c7c74037800a000401a80dd010201dc23183e30056016433690c11b1a066c06493d304b500d6002800100ca037429a8081246e1c9c1718bf1015e016c04f90851b3a02346c68b1b017900ce69a84d704661a7a017c0bd099500ae05e8096804f09e42f781348027016c0024011800a033c0328010801f3e4c7cf84f71d2d001601e8027000a14d4058941d03ed0016036800f000a004c06381ed002b0ac415980688027004c79b4005804e01b40078525000a031c79a4005804e003c2928f651ec601f403186110162001426a851b1cba482c00a4027801e009a002c06d000a003e03b807d00c5001601a800500be0adc79b8013001e3cd2009c217193d0016042800500260a8c92c93e90b71004e00280b10489001601a8005045a02c4551801303da02cc79a400f80563f640074027808e009c017904900fe3d8a013c033004e07e465740339eba085465b402f8446086465b402b808e07e464f400b812200cc00585d70bb2000c026400b80ba099c00e802b005e02d401b800a8177035c06d80c501a1023e03e84e480bb0074019802b01762eac03c803701220294017807d0132023c07e831700d60172005c0a70015031610f80c48177029404888d700b607da01bc0bb047a0074019802b175602940178037024a30fa01bc0bb047a00dc037808f0442136a011c0230085036e100820b1945035e6508f3f042e3d0a05dc037005e01dc04880a5025602ec02d8062817702040fb4037815200cc01b8ffb0719024606e80a9014a026c0f4809080b3131405e402580b2009476e4091a33e108c0c8405993ae1b6410b8ca4801300f402380590012016c03e80bb0136024476a8039098a340406b8df68013011c03e80b30012024406780bb0b72014c37a85710116066c12d40d780a601dc30b80f705a60bd43548c55235e453201cc0cf0992126401c40d38af2089200fc5db0b71004e009801e807f004c0e44001807e0002068c24f0001033611880008197004c38b40c98026448a063c0131a6d03161298000818709a400040c1822e000205fc013072d02f60008013038902ee0098d7c816333fc00040ad80263ac2051c0131d4901860098060813f004c692409d8026365204dccd70001026607f8000812f24240004095802615b2049d01100010246a0780008043004c010408f8026452a046ce350001022e45d8000810f4a340004085a0020002041c01306990206326800080fb19dc000407b8c96000203cc63b000101de31c800080e7004c1614071802607ba037c5b3000101b600982bc80d3004c4e740658ca20002031c6570001017e0098b1680bb0814140405b80260c6a02cc0011c0a0ca402c8df3042e302a02cc0011c0a0164023864d0ca2457c2a04059800238141948def0416302a028c66b08e5013603580c70321011e000804709e20232023c001008e3ad465a90c11bb204f42788f6e808f32d409f81391b363dbc6ec84c701e602c48638fed171602f4078403780260214000401b817202a405d848f003500d60238a05006a00dc4ce40478002004c01a89ed0cee00f41348a0900ce02cc4fb81ed008e0144026839705090146310899c809b004c1cb87da808f000401a8116808b00042aa85d70cee09a4473874d0d1217b466b403d89e2000201ac00109e2004c00086770bb200d41348555072e0af401e81d706da15140e8868901fa076201ec013000200d41cb867704d2274c2ec90fd093e0f842358833019d00d64ce8a05000220ec33b84f1007a24bc01a802f01fe431c0f18544807b24a400989d30aca08847128397057a2ef40bd40358026000427889f703e219dc4e9856527de270c1108e2506c631dc2f38215006900de00089ed01a6045c7128c4a806b004c1cb90fc8063145c28d80e2805b004c75281c7233d009611186d8803735ac11d401384260002008c01100263e32008c01119aa08ac66f40139f32087c6774011842a08647c3400f993e082c799400d83da3e6a004c0010ca618e407c4003800219dca078bf101f90006004800102b20004004800d0302000c1f085db02ea188401b865d001e01340be87c30eee3eec04d884f012613e2007c001001205d40068181000600dc31785db01ae43340c5820f211207c43828fbb0e221dac8328167001e146c427809709c2177406583eb07f9003e00080090366000c006818107c2198c866806b004a3f8c68a832c801b0024000800f001a050c288806b0006019c21d802d031600dc0ac862f02ea06cc2eb855501d2004417380730196177c0f685870be21e7c3d087070f124e5481890890436164c0608109046d0046000803702ce210c19181bf0dd5003e0048001001a050c0ba8001005a02fa006c00102b219740ba8515101a1bfc03b40098026)) (q (ReplayFast.packedGroup 5 0x349528005001e043c08880150022132401a806a802b0064001801305a600b426285750d3a007c044400f80060d2403e92a500260b4c015802d09a206a41e1857508d235ba002c00300fa0034952802b004a001437a84d0800b000c1a48013004a00bc8be834f0056003c0208005093e02fc5f78014801b000c00982d3005a00342118017004a032403880950386360a00bc00d005601f4175801b002600ac03e80ad013e03f400b806b007a078200dc00d08460064001801305a600b4015807d016e0dcc18b8241018600c403987bf098a232c002804b018e07c433e400d8056003400d81c11716010a00dc02b09a2003426584bb00fa00fc0018019002602e40c9837305a600ac016807d062e080c056828917e1003601584cb097604940064019800600ac01480a1015600840928019001b01c40214007805600b4001807d014e0294054808f233e01ac264800f0072012406c92a502c21da2001c01300f2024c0158007099200dc265801b002601f4006810f005613241ff84cb001e000c01584c90db601e403e8963010e01d405580fc801b01e4106808308c619b2003c02b002600dc03e8047004a14d406e800d0192025404e83a50482007404180070dea14fa006c01300f200dc30c8f0d008e078c04c801b0a6a0094015806d007600cc05f80150a3607c4006403b8056011c012807d0026021c01b806d00f21864786801b018e001401d8044808f011c015801b00fa000c04190f6808f004c01b802b003600d603e8545097601f4247919f03a6431c00180ab074a24bc11e81fb1bc6021a00dc013006e01e403e806b0036000401580350322132486480d3007a0784282819501aa022c6c784631d96015c137403d80d600ac36d84c9009e01e41e08459175606bc0264037806e00e201ac06b00561b6c264819100fa03c411d8deb032a0f0401a866d08ba013201bc037000200ac0208190806f004c01c802500fa00f42a08ed5008202648cf84cb0196127424a8615006e0e92020c0250166003c008403980fa00f42a44037a4b21752002c0bb000900c66c68004805f0334002402d80f60012015c0650009003e029802d00560f84017819b004a00c401a80f90a6a00ec0074035800a02049944031800a009407885d70a6a19b404080f8805f001401280a30e4e03e403d820c805b06346f5402b804a00ac01684c5004a037422c853500c200bc0f0402d898a009482f8747031a07840168535005f16e4007c3130082085c007402d804a00ae2dc80f8804b001403b800100ca01bc018802d005e097402a802b020e0834044905f098a04c465e800900b6063416382f503c2) (q (ReplayFast.packedGroup 2 0xac03e80130032000c002800b000e009406e801100823c8c1f38086800f000c00280070056000c00280a5005a132c30a80228007000c00982d3005600b405985970796009425d80b9024a010c001802b0166004c1698597097600b41e580b9024a43b40128f0d183a041c0138008800b004c015800300fa) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33614 : (runProg 6 (evenMask 217) (s33614,get4 s33614 0) p33614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h68 h76 h84 h86 h90 h100 h106 h107 h110 h112 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33614 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4086 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5178 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),(R (R Z6738 u28 28) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2941 57),Z7163,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5441,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R Z7285 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z4675,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5619 u107 107),Z1376,Z1376⟩,⟨Z2321,Z6886,Z2321,Z2321⟩,⟨Z3533,Z7561,Z3533,Z3533⟩⟩,⟨⟨Z670,Z5045,Z670,Z670⟩,⟨Z1606,(R Z6001 u68 68),Z1606,Z1606⟩,⟨(R Z2611 u122 122),Z7050,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3757,Z7798,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4138 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1871,(R (R Z6754 u28 28) u68 68),Z1871,Z1871⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7197,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4463,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5479 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2031,(R Z6831 u68 68),Z2031,Z2031⟩,⟨Z3380,(R Z7409 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z519,(R Z4913 u84 84),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5661 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),Z6902,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3596,Z7605,Z3596,Z3596⟩⟩,⟨⟨(R Z700 u110 110),(R Z5089 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1649,Z6067,Z1649,Z1649⟩,⟨Z2647,(R Z7072 u28 28),Z2647,Z2647⟩,⟨Z3828,(R Z7832 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4259 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z5357 u90 90) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z6770 u68 68),Z1928,Z1928⟩,⟨Z3071,Z7219,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R Z4507 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5526 u100 100),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R u106 Z2164 106),(R Z6850 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3445,Z7464,Z3445,Z3445⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4955,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1497 u125 125),(R Z5719 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6939,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3645,Z7707,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R Z5113 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z6411 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2749 117),Z7100,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4310 u90 90) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,(R Z5395 u90 90),Z1060,Z1060⟩,⟨Z1960,(R Z6788 u68 68),Z1960,Z1960⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4590 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5575,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2210,(R Z6868 u68 68),Z2210,Z2210⟩,⟨Z3500,Z7508,Z3500,Z3500⟩⟩,⟨⟨Z635,(R (R Z4993 u100 100) u107 107),Z635,Z635⟩,⟨Z1574,(R Z5805 u107 107),Z1574,Z1574⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7018,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3679,(R Z7749 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z787,(R (R (R Z5137 u84 84) u100 100) u127 127),Z787,Z787⟩,⟨(R u106 Z1755 106),(R Z6719 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u56 Z2832 56),Z7138,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4097,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5186 u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z6742 u68 68),Z1819,Z1819⟩,⟨(R u57 Z2946 57),(R Z7168 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,Z4414,Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5446 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z6814 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,Z7298,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z443 12),Z4703,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1385,Z5626,Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),Z6890,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z5073 u84 84) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6021 u52 52) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7055,Z2629,Z2629⟩,⟨Z3778,Z7808,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4148 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5339 u90 90) u127 127),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R Z1895 u53 53),(R Z6758 u68 68),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3021 57),Z7201,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4478 u100 100) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u22 Z1183 22),(R Z5487 u127 127),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u56 Z2046 56),(R Z6836 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3386,Z7436,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4920 u84 84) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1461,(R (R Z5675 u100 100) u107 107),Z1461,Z1461⟩,⟨(R u112 Z2431 112),(R Z6907 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩,⟨⟨(R Z704 u110 110),(R Z5094 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1653,Z6083,Z1653,Z1653⟩,⟨Z2661,Z7077,Z2661,Z2661⟩,⟨Z3833,(R Z7846 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4267 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z5365 u90 90),Z971,Z971⟩,⟨Z1937,(R Z6774 u68 68),Z1937,Z1937⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7231,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4511 u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5534,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6854 u52 52) u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3451,Z7470,Z3451,Z3451⟩⟩,⟨⟨Z599,Z4964,Z599,Z599⟩,⟨(R u126 Z1536 126),Z5726,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6955,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3654,Z7715,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5118 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z6505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2761 117),Z7112,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4324 u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1070 u86 86),(R (R Z5407 u90 90) u127 127),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,(R Z6792 u68 68),Z1969,Z1969⟩,⟨(R u126 Z3203 126),Z7258,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4603 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1355,(R Z5587 u100 100),Z1355,Z1355⟩,⟨Z2250,(R (R Z6872 u52 52) u68 68),Z2250,Z2250⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨Z649,(R Z5000 u100 100),Z649,Z649⟩,⟨Z1581,(R (R Z5816 u107 107) u127 127),Z1581,Z1581⟩,⟨(R (R Z2581 u52 52) u54 54),Z7038,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3696,(R Z7754 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u112 Z799 112),(R Z5143 u84 84),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1761 u100 100),(R Z6724 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2863 117),(R Z7143 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 Z869 22),(R (R Z5318 u90 90) u107 107),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1825,(R (R Z6746 u52 52) u68 68),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z7181,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,Z4426,Z295,Z295⟩,⟨(R u7 Z1149 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R Z6819 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7358 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z484 106),(R Z4732 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨(R u62 Z2356 62),Z6894,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3572,(R Z7589 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z681,(R (R Z5077 u84 84) u90 90),Z681,Z681⟩,⟨Z1637,Z6035,Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7059,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3787,(R Z7813 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4167 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z5344 u90 90),Z938,Z938⟩,⟨(R u117 Z1903 117),(R (R Z6762 u52 52) u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3031 57),(R Z7205 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4489 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u22 Z1195 22) 56),Z5501,(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6841 u28 28) u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3424,(R Z7445 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4940 u90 90) u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1472 u30 30),(R Z5682 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2487 112),Z6913,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,(R Z7688 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5101 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z6103,Z1658,Z1658⟩,⟨Z2665,Z7082,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4278 u90 90) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5372 u90 90) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1947 u54 54),(R Z6779 u68 68),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3117,Z7241,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z343 7),Z4523,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z5553 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6859 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3458,(R Z7481 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z621,Z4973,Z621,Z621⟩,⟨Z1554,Z5745,Z1554,Z1554⟩,⟨(R u57 Z2521 57),Z6988,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3663,(R Z7736 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R Z5125 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6529,Z1712,Z1712⟩,⟨(R (R u117 Z2769 117) u125 125),Z7123,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R u22 Z1088 22),(R Z5422 u107 107),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1975 u110 110),(R Z6798 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3232 u64 64),Z7268,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4618 u107 107) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R Z5593 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6877 u68 68),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3512,(R Z7527 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z653,(R Z5021 u107 107),Z653,Z653⟩,⟨Z1590,(R Z5831 u127 127),Z1590,Z1590⟩,⟨Z2589,Z7042,Z2589,Z2589⟩,⟨Z3733,(R Z7760 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R Z5159 u84 84) u107 107),Z811,Z811⟩,⟨Z1770,(R (R Z6729 u52 52) u68 68),Z1770,Z1770⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7152,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4131 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,(R Z5325 u90 90),Z879,Z879⟩,⟨Z1833,(R Z6750 u68 68),Z1833,Z1833⟩,⟨(R u121 Z2963 121),Z7191,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4436 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5463 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z6825 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,(R Z7393 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z497 12),(R Z4908 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1427,(R Z5652 u127 127),Z1427,Z1427⟩,⟨Z2412,Z6898,Z2412,Z2412⟩,⟨Z3589,(R Z7593 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z5083 u84 84) u90 90),Z689,Z689⟩,⟨Z1642,Z6057,Z1642,Z1642⟩,⟨Z2643,Z7065,Z2643,Z2643⟩,⟨Z3824,(R Z7825 u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4186 u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5351 u90 90) u127 127),Z943,Z943⟩,⟨Z1919,(R Z6766 u68 68),Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z7212,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4494 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1202 56),Z5513,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6845 u28 28) u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3430,(R (R Z7451 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z557 12),(R Z4947 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1487,(R (R Z5697 u100 100) u127 127),Z1487,Z1487⟩,⟨(R u112 Z2497 112),Z6926,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3635,(R (R Z7695 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5106 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6247,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7090,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5388 u90 90) u107 107),Z1023,Z1023⟩,⟨Z1951,(R Z6784 u68 68),Z1951,Z1951⟩,⟨(R Z3121 u122 122),(R Z7248 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4547,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z5560,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,(R Z6864 u68 68),Z2200,Z2200⟩,⟨Z3472,(R Z7491 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z628,(R Z4982 u107 107),Z628,Z628⟩,⟨Z1563,(R Z5791 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z6996 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,(R Z7742 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5130 u84 84) u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1737 u42 42),(R Z6715 u68 68),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7132 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4374 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z5431 u100 100),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6803 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),Z7274,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4641,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5600,Z1372,Z1372⟩,⟨Z2316,(R (R Z6881 u52 52) u68 68),Z2316,Z2316⟩,⟨Z3527,Z7542,Z3527,Z3527⟩⟩,⟨⟨Z661,Z5030,Z661,Z661⟩,⟨(R Z1602 u127 127),(R Z5868 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2602,Z7046,Z2602,Z2602⟩,⟨Z3741,(R (R Z7766 u28 28) u52 52),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z827 1),(R Z5166 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,(R Z6734 u68 68),Z1788,Z1788⟩,⟨(R u57 Z2936 57),(R Z7156 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4087 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6739 u68 68),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2942 57),Z7164,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,(R Z4388 u107 107),Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5442 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z6810 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R Z7288 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5620 u107 107),Z1377,Z1377⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨Z3534,(R Z7564 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z673 u30 30),(R Z5046 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1614,(R Z6003 u68 68),Z1614,Z1614⟩,⟨(R Z2612 u122 122),(R Z7051 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3763,Z7799,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4139 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5332 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1873,(R Z6755 u68 68),Z1873,Z1873⟩,⟨Z3018,Z7198,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5480 u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2033 56),(R Z6832 u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3382,(R Z7413 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z540 u76 76),(R Z4915 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5662 u100 100) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2425 u48 48),Z6903,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3608,Z7607,Z3608,Z3608⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5090 u84 84) u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1650,Z6075,Z1650,Z1650⟩,⟨Z2649,Z7073,Z2649,Z2649⟩,⟨Z3829,(R Z7838 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5358 u90 90) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z6771 u68 68),Z1931,Z1931⟩,⟨(R (R Z3092 u52 52) u64 64),Z7220,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4508 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5527 u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u106 Z2166 106),(R Z6851 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3446,Z7465,Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4957 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1498 u125 125),(R Z5720 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6942,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3647,Z7708,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5114 u84 84) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6471,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2752 117),Z7102,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4311 u90 90) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z5396 u90 90) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1962,(R Z6789 u68 68),Z1962,Z1962⟩,⟨(R u62 Z3182 62),(R Z7254 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z387,(R Z4592 u107 107),Z387,Z387⟩,⟨(R Z1312 u28 28),(R Z5576 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2212,(R Z6869 u68 68),Z2212,Z2212⟩,⟨Z3501,(R Z7512 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z644,(R Z4994 u100 100),Z644,Z644⟩,⟨Z1578,(R (R Z5806 u107 107) u127 127),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7027,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3689,(R Z7750 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z5139 u84 84) u107 107),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u106 Z1756 106),(R Z6720 u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u56 Z2833 56),Z7139,(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4099,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5192 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z6743 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2947 57),(R Z7170 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,Z4415,Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5448 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z6815 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3335,(R Z7322 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z452 12),Z4704,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1386,Z5627,Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6891 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3568,Z7584,Z3568,Z3568⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5074 u84 84) u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1633,(R (R Z6023 u52 52) u68 68),Z1633,Z1633⟩,⟨Z2632,Z7056,Z2632,Z2632⟩,⟨Z3780,Z7809,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5340 u90 90) u100 100),Z917,Z917⟩,⟨(R Z1897 u53 53),(R Z6759 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3022 57),Z7202,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4479 u100 100) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u22 Z1186 22) 56),Z5494,(R u56 (R u22 Z1186 22) 56),(R u56 (R u22 Z1186 22) 56)⟩,⟨(R Z2052 u48 48),(R (R Z6837 u52 52) u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3388,Z7437,Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),(R Z4937 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5678 u100 100) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6909,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3614,Z7623,Z3614,Z3614⟩⟩,⟨⟨Z705,(R Z5096 u84 84),Z705,Z705⟩,⟨Z1655,Z6087,Z1655,Z1655⟩,⟨Z2662,Z7078,Z2662,Z2662⟩,⟨Z3835,(R Z7849 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4268 u90 90) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z5367 u90 90),Z973,Z973⟩,⟨Z1939,(R Z6775 u68 68),Z1939,Z1939⟩,⟨Z3106,Z7234,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4512 u100 100) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5536,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6856 u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3452,Z7471,Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4967 u100 100),Z609,Z609⟩,⟨(R u126 Z1542 126),Z5730,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z6957 u52 52),Z2507,Z2507⟩,⟨Z3656,(R Z7716 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),(R Z5119 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6507,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2764 117),Z7113,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4326,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u22 Z1077 22),(R Z5410 u90 90),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z1971 u110 110),(R Z6794 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3208 126),Z7261,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4604 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5589 u100 100) u107 107),Z1358,Z1358⟩,⟨(R u12 Z2251 12),(R Z6874 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3508,Z7517,Z3508,Z3508⟩⟩,⟨⟨Z650,(R (R Z5001 u100 100) u127 127),Z650,Z650⟩,⟨Z1582,Z5826,Z1582,Z1582⟩,⟨(R (R Z2582 u52 52) u54 54),Z7039,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3716,(R Z7755 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u112 Z800 112),(R Z5146 u84 84),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1765,(R Z6725 u68 68),Z1765,Z1765⟩,⟨(R u117 Z2864 117),Z7145,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4119 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u22 Z871 22),(R Z5319 u90 90),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1827,(R Z6747 u68 68),Z1827,Z1827⟩,⟨(R u121 Z2957 121),Z7184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u86 86),Z4427,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1158 71),Z5456,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z6821 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R (R Z7360 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R Z5642 u127 127),Z1391,Z1391⟩,⟨(R u62 Z2358 62),Z6895,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3574,(R Z7590 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z683,(R (R (R Z5079 u84 84) u90 90) u107 107),Z683,Z683⟩,⟨Z1638,Z6037,Z1638,Z1638⟩,⟨(R Z2638 u52 52),Z7061,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3789,(R Z7821 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4171 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z5346 u90 90),Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z6763 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3032 57),Z7208,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4490 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z5508 u127 127),(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,⟨Z2083,(R (R Z6842 u28 28) u68 68),Z2083,Z2083⟩,⟨Z3425,(R Z7446 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z551 12),(R Z4941 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1475,(R Z5685 u100 100),Z1475,Z1475⟩,⟨(R u112 Z2488 112),Z6920,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3619,(R Z7689 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R Z5102 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6107,Z1659,Z1659⟩,⟨Z2694,Z7084,Z2694,Z2694⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4280 u90 90) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5382 u90 90) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1948 u54 54),(R Z6780 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z3118 u122 122),Z7243,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4531,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R Z5554 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,(R Z6860 u68 68),Z2194,Z2194⟩,⟨Z3469,(R Z7484 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z623,Z4977,Z623,Z623⟩,⟨Z1557,(R Z5746 u127 127),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z6993 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7737 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5126 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z6557 u28 28),Z1724,Z1724⟩,⟨(R (R u117 Z2770 117) u125 125),Z7124,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4351,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z5423,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R Z6799 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3233 u64 64),Z7269,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4619 u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z5596 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z6878 u68 68),Z2295,Z2295⟩,⟨Z3515,(R (R Z7529 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨Z654,(R Z5023 u107 107),Z654,Z654⟩,⟨Z1591,(R Z5837 u127 127),Z1591,Z1591⟩,⟨Z2596,(R Z7043 u28 28),Z2596,Z2596⟩,⟨Z3735,(R (R Z7761 u28 28) u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5160 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z6731 u68 68),Z1773,Z1773⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7153,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4132 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z881 22),(R (R Z5326 u90 90) u127 127),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1836,(R Z6751 u68 68),Z1836,Z1836⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7192 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4439,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5473 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z6826 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,(R Z7401 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4909 u84 84) u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5654 u100 100) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2413,(R Z6899 u52 52),Z2413,Z2413⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z690,(R (R Z5086 u84 84) u90 90),Z690,Z690⟩,⟨Z1643,Z6059,Z1643,Z1643⟩,⟨Z2644,(R Z7066 u52 52),Z2644,Z2644⟩,⟨Z3825,Z7827,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4188 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z956,(R (R Z5352 u90 90) u100 100),Z956,Z956⟩,⟨Z1924,(R Z6767 u68 68),Z1924,Z1924⟩,⟨(R u121 Z3048 121),(R Z7213 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4495 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5519,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3433,(R Z7459 u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z559 12),(R Z4950 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1490,(R Z5700 u100 100),Z1490,Z1490⟩,⟨(R u112 Z2498 112),Z6932,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3641,(R Z7696 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),(R Z5107 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6271,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7091,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1024 22),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨Z1954,(R Z6785 u68 68),Z1954,Z1954⟩,⟨(R Z3123 u122 122),(R Z7249 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z6865 u68 68),Z2204,Z2204⟩,⟨Z3473,Z7494,Z3473,Z3473⟩⟩,⟨⟨Z629,Z4983,Z629,Z629⟩,⟨Z1566,(R Z5794 u107 107),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6997 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3674,(R Z7743 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5132 u84 84) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u106 Z1743 106),(R Z6716 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u126 Z2815 126),(R Z7133 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4375 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),Z5432,(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z6804 u52 52) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7275,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5602,Z1373,Z1373⟩,⟨Z2318,(R (R Z6883 u52 52) u68 68),Z2318,Z2318⟩,⟨Z3528,Z7547,Z3528,Z3528⟩⟩,⟨⟨Z663,Z5031,Z663,Z663⟩,⟨(R Z1603 u127 127),(R Z5957 u68 68),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2605,Z7047,Z2605,Z2605⟩,⟨Z3750,Z7777,Z3750,Z3750⟩⟩,⟨⟨(R u65 Z840 65),(R Z5167 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z6735 u68 68),Z1790,Z1790⟩,⟨(R u57 Z2937 57),Z7158,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4073 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4088 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5182 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6740 u68 68),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2944 57),(R Z7165 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u22 Z263 22),Z4399,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u7 Z1139 7),(R Z5443 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),(R Z6811 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,Z7289,Z3326,Z3326⟩⟩,⟨⟨Z436,Z4687,Z436,Z436⟩,⟨Z1379,(R Z5623 u107 107),Z1379,Z1379⟩,⟨Z2334,Z6888,Z2334,Z2334⟩,⟨Z3563,(R Z7568 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z675 u30 30),Z5049,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6013 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7052,Z2613,Z2613⟩,⟨Z3775,Z7800,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5335 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,(R Z6756 u68 68),Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z7199,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4467 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5482,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),(R Z6834 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4916 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5672 u100 100) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2426 u48 48),Z6905,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3610,Z7608,Z3610,Z3610⟩⟩,⟨⟨(R Z702 u110 110),(R Z5091 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1651,Z6079,Z1651,Z1651⟩,⟨Z2656,Z7074,Z2656,Z2656⟩,⟨Z3830,Z7843,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4263 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R (R Z5361 u90 90) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1933,(R Z6772 u68 68),Z1933,Z1933⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7223,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4509 u100 100) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5530 u100 100),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R u106 Z2171 106),(R Z6852 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3447,(R Z7466 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4958,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1499 u125 125),(R Z5723 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6948,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5115 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6493 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2755 117),Z7103,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4316,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5403 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,(R Z6790 u68 68),Z1963,Z1963⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z7255 u28 28) u52 52),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4598 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5579,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2214,(R Z6870 u68 68),Z2214,Z2214⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩,⟨⟨Z646,(R Z4996 u100 100),Z646,Z646⟩,⟨Z1579,(R Z5809 u107 107),Z1579,Z1579⟩,⟨Z2560,Z7031,Z2560,Z2560⟩,⟨Z3690,(R Z7751 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u112 Z794 112),(R Z5140 u84 84),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1757,(R (R Z6721 u28 28) u68 68),Z1757,Z1757⟩,⟨(R u56 Z2834 56),Z7141,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4103,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R Z5315 u90 90) u100 100),Z859,Z859⟩,⟨Z1822,(R Z6744 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2948 57),(R Z7178 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z291,(R Z4419 u127 127),Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5449 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R (R Z6816 u52 52) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3337,(R Z7355 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z465 u42 42),(R Z4707 u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1388,Z5630,Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z6892,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3569,(R Z7586 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z679,(R (R Z5075 u84 84) u90 90),Z679,Z679⟩,⟨Z1634,Z6029,Z1634,Z1634⟩,⟨Z2633,Z7057,Z2633,Z2633⟩,⟨Z3783,(R Z7810 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4159 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5341 u90 90),Z926,Z926⟩,⟨Z1899,(R Z6760 u68 68),Z1899,Z1899⟩,⟨(R u57 Z3029 57),Z7203,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4482 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1189 56),Z5497,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u112 Z2058 112),(R (R Z6839 u28 28) u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3390,Z7440,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z547 12),(R Z4938 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1470 u30 30),(R (R (R Z5679 u100 100) u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2485 112),Z6910,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,(R Z7628 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z707 7),(R Z5097 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z6089,Z1656,Z1656⟩,⟨Z2663,Z7079,Z2663,Z2663⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4270 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z976,(R Z5368 u90 90),Z976,Z976⟩,⟨Z1942,(R Z6776 u68 68),Z1942,Z1942⟩,⟨Z3115,(R Z7238 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z341 7),(R Z4518 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),Z5540,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6857 u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3454,(R Z7472 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z615,Z4968,Z615,Z615⟩,⟨(R (R Z1547 u86 86) u90 90),Z5741,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,Z7723,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z746 71),(R Z5121 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z6517,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7114,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4334 u107 107),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u22 Z1079 22),(R (R Z5417 u90 90) u127 127),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z1972 u110 110),(R Z6795 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7265,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4614 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1361,(R Z5590 u100 100),Z1361,Z1361⟩,⟨(R u12 Z2252 12),(R Z6875 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3509,Z7518,Z3509,Z3509⟩⟩,⟨⟨Z651,Z5006,Z651,Z651⟩,⟨Z1584,(R Z5827 u127 127),Z1584,Z1584⟩,⟨(R Z2585 u54 54),Z7040,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3719,(R (R Z7757 u28 28) u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z5147 u84 84) u127 127),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1767,(R Z6726 u68 68),Z1767,Z1767⟩,⟨(R (R Z2876 u120 120) u127 127),Z7146,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z875 22),(R Z5321 u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1829,(R Z6748 u68 68),Z1829,Z1829⟩,⟨(R u121 Z2961 121),Z7188,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4434 u107 107),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1161 71),Z5458,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z6822 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z7379,Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4906 u84 84),Z493,Z493⟩,⟨Z1392,Z5645,Z1392,Z1392⟩,⟨(R u62 Z2368 62),Z6896,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3575,(R Z7591 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z684,(R (R Z5080 u84 84) u90 90),Z684,Z684⟩,⟨Z1639,Z6039,Z1639,Z1639⟩,⟨Z2640,Z7063,Z2640,Z2640⟩,⟨Z3822,Z7823,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z5347 u90 90),Z941,Z941⟩,⟨(R u117 Z1911 117),(R Z6764 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3033 57),Z7210,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4491 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 (R u22 Z1198 22) 56),(R Z5509 u100 100),(R u56 (R u22 Z1198 22) 56),(R u56 (R u22 Z1198 22) 56)⟩,⟨(R u57 Z2095 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z7448 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z553 12),(R Z4944 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1481,(R (R Z5686 u100 100) u127 127),Z1481,Z1481⟩,⟨(R u112 Z2489 112),(R Z6922 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3620,(R Z7690 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5103 u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z6149,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7085 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4284 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5384 u90 90) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1949 u54 54),(R Z6782 u68 68),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z3119 u122 122),Z7244,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4535,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5557 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R (R Z6861 u52 52) u68 68),Z2196,Z2196⟩,⟨Z3470,Z7485,Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z4979 u100 100),Z625,Z625⟩,⟨Z1560,(R Z5752 u127 127),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6994 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3666,(R Z7740 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z754,(R (R Z5127 u84 84) u100 100),Z754,Z754⟩,⟨(R Z1734 u42 42),(R Z6713 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7129 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4362,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u22 Z1099 22) u54 54),Z5425,(R (R u22 Z1099 22) u54 54),(R (R u22 Z1099 22) u54 54)⟩,⟨Z1977,(R Z6801 u68 68),Z1977,Z1977⟩,⟨(R Z3234 u64 64),(R Z7270 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4627,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5597 u100 100) u127 127),Z1369,Z1369⟩,⟨Z2299,(R (R Z6879 u52 52) u68 68),Z2299,Z2299⟩,⟨Z3519,(R Z7530 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z656,(R Z5024 u107 107),Z656,Z656⟩,⟨Z1600,Z5855,Z1600,Z1600⟩,⟨Z2598,Z7044,Z2598,Z2598⟩,⟨Z3737,(R Z7763 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5163 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R Z6732 u68 68),Z1779,Z1779⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7154,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z882 22),(R Z5327 u90 90),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1839 u52 52),(R Z6752 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7194,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4447,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R (R Z6827 u52 52) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,Z7407,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z500 12),(R Z4910 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5657 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2417,Z6900,Z2417,Z2417⟩,⟨Z3593,(R (R Z7595 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨Z692,(R (R (R Z5087 u84 84) u90 90) u127 127),Z692,Z692⟩,⟨Z1644,(R Z6061 u28 28),Z1644,Z1644⟩,⟨Z2645,Z7068,Z2645,Z2645⟩,⟨Z3826,(R Z7828 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4256 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R (R Z5354 u90 90) u100 100) u107 107),Z958,Z958⟩,⟨Z1925,(R Z6768 u68 68),Z1925,Z1925⟩,⟨(R u121 Z3059 121),Z7216,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4496 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5521 u100 100),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,Z7461,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4951 u90 90) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1495 u125 125),(R (R Z5701 u100 100) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2499 112),(R Z6936 u28 28),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3642,Z7698,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),(R Z5109 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z6359,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7096,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1025 22),(R Z5391 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1956,(R Z6786 u68 68),Z1956,Z1956⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4550 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R Z5565 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2207,(R Z6866 u68 68),Z2207,Z2207⟩,⟨Z3475,Z7497,Z3475,Z3475⟩⟩,⟨⟨Z631,Z4985,Z631,Z631⟩,⟨Z1568,(R (R Z5795 u107 107) u127 127),Z1568,Z1568⟩,⟨(R u121 Z2547 121),(R Z7000 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7744 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5133 u84 84) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1744,(R Z6717 u68 68),Z1744,Z1744⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4378,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5434 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z6806 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,(R Z7276 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,Z5606,Z1374,Z1374⟩,⟨Z2319,Z6884,Z2319,Z2319⟩,⟨Z3530,Z7548,Z3530,Z3530⟩⟩,⟨⟨Z665,Z5034,Z665,Z665⟩,⟨(R Z1604 u127 127),(R Z5959 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2607 u122 122),Z7048,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3754,Z7778,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),(R Z5170 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6736 u68 68),Z1791,Z1791⟩,⟨(R u57 Z2938 57),Z7160,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z5185 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z6741 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),Z7167,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u22 Z267 22),Z4403,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1141 7),(R (R Z5445 u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z6813 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R Z7297 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z440,(R Z4691 u127 127),Z440,Z440⟩,⟨Z1384,(R (R Z5624 u107 107) u127 127),Z1384,Z1384⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,⟨Z3564,(R Z7578 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z676 u30 30),(R Z5056 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6015 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2626,Z7054,Z2626,Z2626⟩,⟨Z3776,(R Z7801 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4144 u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5338 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1894 u53 53),(R Z6757 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),(R Z7200 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4477 u100 100) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5486,Z1182,Z1182⟩,⟨(R u56 Z2042 56),(R Z6835 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3385,Z7427,Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4919 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1447,(R (R Z5674 u100 100) u107 107),Z1447,Z1447⟩,⟨(R u112 Z2429 112),Z6906,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3611,Z7613,Z3611,Z3611⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5093 u84 84) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1652,Z6081,Z1652,Z1652⟩,⟨Z2660,Z7075,Z2660,Z2660⟩,⟨Z3832,(R Z7844 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4266 u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R (R Z5362 u90 90) u100 100) u127 127),Z969,Z969⟩,⟨Z1935,(R Z6773 u68 68),Z1935,Z1935⟩,⟨(R (R Z3094 u28 28) u64 64),Z7227,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4510 u100 100) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5531 u100 100) u127 127),Z1235,Z1235⟩,⟨(R u106 Z2177 106),(R Z6853 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3449,Z7469,Z3449,Z3449⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4960,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u126 Z1530 126),(R (R Z5724 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6949 u28 28),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3651,Z7714,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z5116 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z6495 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2758 117),Z7107,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4322 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u117 Z1067 117),(R Z5406 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R (R Z6791 u52 52) u68 68),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R Z7256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4599 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5586 u127 127),Z1341,Z1341⟩,⟨Z2242,(R Z6871 u68 68),Z2242,Z2242⟩,⟨Z3505,Z7515,Z3505,Z3505⟩⟩,⟨⟨Z647,(R Z4997 u100 100),Z647,Z647⟩,⟨Z1580,(R (R Z5810 u107 107) u127 127),Z1580,Z1580⟩,⟨Z2570,Z7037,Z2570,Z2570⟩,⟨Z3691,(R (R Z7752 u28 28) u52 52),Z3691,Z3691⟩⟩,⟨⟨Z798,(R Z5142 u84 84),Z798,Z798⟩,⟨(R u106 Z1758 106),(R Z6723 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2851 u53 53),Z7142,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5316 u90 90),Z864,Z864⟩,⟨Z1823,(R Z6745 u68 68),Z1823,Z1823⟩,⟨(R u121 Z2955 121),Z7180,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4422 u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1148 7),(R Z5452 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z6818 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3339,(R Z7357 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z473 106),(R Z4731 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1389,(R Z5631 u127 127),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z6893,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3570,(R Z7588 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z680,(R (R (R Z5076 u84 84) u90 90) u100 100),Z680,Z680⟩,⟨Z1635,Z6031,Z1635,Z1635⟩,⟨(R Z2634 u52 52),(R Z7058 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3784,Z7812,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4160 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z5343 u90 90) u107 107),Z932,Z932⟩,⟨(R u117 Z1900 117),(R Z6761 u68 68),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3030 57),Z7204,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4483 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u22 Z1193 22),(R Z5498 u127 127),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u112 Z2071 112),(R (R Z6840 u28 28) u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3415,(R Z7444 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u12 Z548 12),(R Z4939 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1471 u30 30),(R Z5681 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2486 112),Z6912,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3616,Z7639,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z710 7),(R Z5100 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,Z6099,Z1657,Z1657⟩,⟨Z2664,(R Z7080 u52 52),Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4271 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R Z5371 u90 90),Z982,Z982⟩,⟨(R Z1945 u54 54),(R (R Z6777 u52 52) u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3116,Z7240,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z342 7),(R Z4519 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5551 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6858 u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3456,Z7479,Z3456,Z3456⟩⟩,⟨⟨Z620,Z4971,Z620,Z620⟩,⟨Z1553,(R Z5742 u127 127),Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z6978,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7727,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R Z5122 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z6525 u52 52),Z1706,Z1706⟩,⟨(R (R u117 Z2767 117) u125 125),Z7121,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨Z164,Z4340,Z164,Z164⟩,⟨(R u22 Z1082 22),(R Z5419 u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1974 u110 110),(R (R Z6796 u28 28) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3231,Z7267,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),(R Z4615 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z5592 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2262 12),(R (R Z6876 u52 52) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3510,(R Z7520 u52 52),Z3510,Z3510⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨Z1585,Z5830,Z1585,Z1585⟩,⟨(R (R Z2586 u52 52) u54 54),Z7041,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3722,(R Z7759 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5157 u84 84) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1768,(R Z6727 u68 68),Z1768,Z1768⟩,⟨(R u56 Z2888 56),Z7147,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4128 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z877 22),(R Z5322 u90 90),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1831,(R Z6749 u68 68),Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z7189,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4435 u107 107),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6823 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7381 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z496 12),(R Z4907 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1393,(R Z5646 u127 127),Z1393,Z1393⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,⟨Z3579,(R Z7592 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z686,(R (R Z5082 u84 84) u90 90),Z686,Z686⟩,⟨Z1640,Z6047,Z1640,Z1640⟩,⟨Z2642,Z7064,Z2642,Z2642⟩,⟨Z3823,Z7824,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4183 u84 84),Z35,Z35⟩,⟨Z942,(R Z5350 u90 90),Z942,Z942⟩,⟨(R u117 Z1914 117),(R Z6765 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),Z7211,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4492 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1200 56),(R Z5512 u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6844 u28 28) u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3428,(R Z7449 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z555 12),(R Z4946 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,(R Z5696 u100 100),Z1485,Z1485⟩,⟨(R u112 Z2490 112),Z6923,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3633,(R Z7693 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),(R Z5104 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6151,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7088,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4291 u90 90),Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5385 u90 90) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1950 u54 54),(R (R Z6783 u28 28) u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z3120 u122 122),Z7245,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4546,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5558 u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6863 u68 68),Z2198,Z2198⟩,⟨Z3471,(R Z7486 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z626,Z4980,Z626,Z626⟩,⟨Z1562,(R Z5790 u107 107),Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z6995 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z758,(R (R (R Z5129 u84 84) u100 100) u107 107),Z758,Z758⟩,⟨(R Z1736 u42 42),(R Z6714 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7130 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z5429,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z6802 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7273,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5599 u107 107),Z1370,Z1370⟩,⟨Z2310,(R Z6880 u68 68),Z2310,Z2310⟩,⟨Z3524,Z7539,Z3524,Z3524⟩⟩,⟨⟨Z657,(R Z5027 u107 107),Z657,Z657⟩,⟨(R Z1601 u127 127),(R Z5862 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2599,Z7045,Z2599,Z2599⟩,⟨Z3739,(R (R Z7764 u28 28) u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z6733 u68 68),Z1787,Z1787⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7155,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5328 u90 90) u100 100),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1844 u52 52),(R Z6753 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7195,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5476 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R (R Z6829 u28 28) u68 68),Z2030,Z2030⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4912 u84 84) u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5658 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2418,Z6901,Z2418,Z2418⟩,⟨Z3594,(R Z7596 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z695,(R Z5088 u84 84),Z695,Z695⟩,⟨Z1646,Z6065,Z1646,Z1646⟩,⟨Z2646,Z7071,Z2646,Z2646⟩,⟨Z3827,(R Z7830 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4258 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z5355 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1926,(R (R Z6769 u28 28) u68 68),Z1926,Z1926⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7217 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z334,(R Z4506 u100 100),Z334,Z334⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z5523 u100 100) u107 107),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R u121 Z2128 121),(R Z6849 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z7463,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z564 12),(R Z4954 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1496 u125 125),(R (R Z5707 u100 100) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2500 112),Z6937,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3644,Z7705,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),(R Z5110 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z6409 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7097 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5392 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1957,(R Z6787 u68 68),Z1957,Z1957⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4551 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5572,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2209,(R (R Z6867 u52 52) u68 68),Z2209,Z2209⟩,⟨Z3498,(R Z7499 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z632,Z4989,Z632,Z632⟩,⟨Z1571,(R Z5802 u107 107),Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z7009,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R (R Z7746 u28 28) u52 52),Z3677,Z3677⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5136 u84 84) u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u106 Z1746 106),(R Z6718 u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2830 56),(R (R Z7135 u28 28) u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z6807 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7283,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4647 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5617 u107 107),Z1375,Z1375⟩,⟨Z2320,Z6885,Z2320,Z2320⟩,⟨Z3531,Z7557,Z3531,Z3531⟩⟩,⟨⟨Z667,(R Z5035 u127 127),Z667,Z667⟩,⟨(R Z1605 u127 127),(R (R Z5991 u28 28) u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2608 u122 122),Z7049,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3756,Z7787,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5171 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6737 u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),(R Z7161 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4076 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33614 ok33614)
